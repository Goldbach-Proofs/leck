import Lean.Replay
import Leck.KernelStream
import Lean.Util.FoldConsts

namespace Leck
open Lean

abbrev Constants := Std.HashMap Name ConstantInfo

/-- Only checked kernel output, or a digest-verified certificate from a trusted writer,
    may enter the unchecked insertion below. -/
@[extern "lean_environment_add"]
private unsafe opaque addCertified (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment

def sameTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y => x.levelParams == y.levelParams && x.type == y.type && x.all == y.all
  | _, _ => false

/-- Compose checked declarations in import order, preserving Lean's selection of duplicate proofs. -/
unsafe def restore (base : Kernel.Environment) (delta : Array ConstantInfo) : IO Kernel.Environment := do
  let mut env := base
  for c in delta do
    if let some prev := env.find? c.name then
      if prev == c then continue
      -- finalizeImport prefers the later proof of a compatible theorem. Both bodies
      -- here came from kernel output. Preserve the selected proof's axiom provenance.
      if sameTheorem prev c then env := addCertified env c
      else
        throw <| IO.userError s!"incompatible declarations named {c.name}"
    else
      env := addCertified env c
  return env

structure Span where
  startNs : Nat
  stopNs : Nat
  count : Nat
  deriving ToJson, Inhabited

structure Checked where
  env : Kernel.Environment
  delta : Array ConstantInfo
  spans : Array Span

/-- Extras synthesized by the kernel (including nested recursors) are part of the certificate. -/
private def checkedStep (base : Kernel.Environment) (cs : Constants) : IO Checked := do
  let startNs ← IO.monoNanosNow
  let env ← base.replay cs
  unless env.quotInit == base.quotInit do
    throw <| IO.userError "quotient initialization must come from the trusted Lean foundation"
  let delta := env.constants.foldStage2 (fun a n c =>
    if (base.find? n).isSome then a else a.push c) #[]
  return ⟨env, delta, #[⟨startNs, ← IO.monoNanosNow, cs.size⟩]⟩

private def structural (c : ConstantInfo) : Bool :=
  match c with
  | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
  | .thmInfo i => i.all.length > 1
  | .defnInfo i => i.all.length > 1
  | .opaqueInfo i => i.all.length > 1
  | _ => false

private def subset (cs : Constants) (ns : Array Name) : Constants := Id.run do
  let mut out := {}
  for n in ns do out := out.insert n cs[n]!
  return out

/-- Keep structural declarations and their local prerequisites in a single kernel replay.
    The remaining definitions and theorems form a declaration dependency graph. -/
private def structuralClosure (cs : Constants) : NameSet := Id.run do
  let mut stack := cs.fold (fun a n c => if structural c then a.push n else a) (#[] : Array Name)
  let mut seen : NameSet := {}
  while let some n := stack.back? do
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    for d in cs[n]!.getUsedConstantsAsSet do
      if cs.contains d && !seen.contains d then stack := stack.push d
  return seen

/-- Every task sees precisely the same immutable prerequisites. The selected
    checker must finish before the resulting delta becomes visible. -/
unsafe def replay (base : Kernel.Environment) (values : Array ConstantInfo) (threads : Nat)
    (independent : Bool := false) (literalPull : Bool := false) :
    IO Checked := do
  let mut cs : Constants := {}
  for c in values do
    if c.isUnsafe || c.isPartial then continue
    if let some prev := base.find? c.name then
      if prev == c || sameTheorem prev c then continue
      throw <| IO.userError s!"declaration {c.name} collides with an import"
    if cs.contains c.name then throw <| IO.userError s!"duplicate declaration {c.name}"
    cs := cs.insert c.name c
  if independent then
    let startNs ← IO.monoNanosNow
    let delta := cs.toArray.map (·.2)
    KernelStream.check base delta literalPull
    let env ← restore base delta
    return ⟨env, delta, #[⟨startNs, ← IO.monoNanosNow, cs.size⟩]⟩
  if threads ≤ 1 || cs.size < 2 then return ← checkedStep base cs
  let structuralNames := structuralClosure cs
  let mut env := base
  let mut delta := #[]
  let mut spans := #[]
  unless structuralNames.isEmpty do
    let r ← checkedStep env (subset cs structuralNames.toList.toArray)
    env := r.env
    delta := r.delta
    spans := r.spans
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut degree : Std.HashMap Name Nat := {}
  let mut ready := #[]
  for (n,c) in cs.toList do
    if structuralNames.contains n then continue
    let mut count := 0
    for dep in c.getUsedConstantsAsSet do
      if cs.contains dep && !structuralNames.contains dep then
        users := users.insert dep ((users.getD dep #[]).push n)
        count := count + 1
    degree := degree.insert n count
    if count == 0 then ready := ready.push n
  while !ready.isEmpty do
    let workers := min threads ready.size
    if workers == 1 then
      let r ← checkedStep env (subset cs ready)
      env := r.env
      delta := delta ++ r.delta
      spans := spans ++ r.spans
    else
      let width := (ready.size + workers - 1) / workers
      let mut tasks := #[]
      for i in [0:workers] do
        let names := ready.extract (i*width) ((i+1)*width)
        unless names.isEmpty do
          tasks := tasks.push (← IO.asTask (checkedStep env (subset cs names)) .dedicated)
      -- Collect all worker outcomes before admitting any declarations to the next level.
      let results := tasks.map (·.get)
      for result in results do
        let r ← IO.ofExcept result
        env ← restore env r.delta
        delta := delta ++ r.delta
        spans := spans ++ r.spans
    let mut next := #[]
    for n in ready do
      degree := degree.erase n
      for user in users.getD n #[] do
        let k := degree[user]! - 1
        degree := degree.insert user k
        if k == 0 then next := next.push user
    ready := next
  unless degree.isEmpty do
    let r ← checkedStep env (subset cs degree.keys.toArray)
    env := r.env
    delta := delta ++ r.delta
    spans := spans ++ r.spans
  return ⟨env, delta, spans⟩

end Leck
