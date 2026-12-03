import Leck
import GoldRef

open Lean ResearchChecker

private def refusal (kind message : String) : String :=
  (formatReject kind message).2[0]!

private def namespaceError (foundation : Kernel.Environment) (data : ModuleData) : Option String :=
  data.constants.findSome? fun c =>
    if reserved.isPrefixOf c.name then some (refusal "reserved-name" s!"reserved declaration {c.name}")
    else if let some original := foundation.find? c.name then
      if ResearchChecker.sameTheorem c original then none else some (refusal "redeclares" s!"already declared: {c.name}")
    else none

private def inspectNamespace (foundation : Kernel.Environment) (files : Array System.FilePath) :
    IO (Option String × Array CompactedRegion) := do
  let parts ← readModuleDataParts files
  return (parts.back?.bind (fun p => namespaceError foundation p.1), parts.map (·.2))

/-- The controller admits this immutable foundation once, before issuing any goals against it. -/
private unsafe def validateFoundation : IO UInt32 := do
  match ← loadStmtContext with
  | .ok _ => return 0
  | .error r => emitResult r

private unsafe def reduction (v : Leck.VerifiedModule) (thm : TheoremVal) (original : Leck.Goal)
    (stmtEnv : Environment) : IO (Except String (Array (Expr × String))) := do
  unless original.levels.length == thm.levelParams.length do
    return .error (refusal "statement" "universe arity differs")
  let recorded := original.type.instantiateLevelParams original.levels (thm.levelParams.map mkLevelParam)
  let others := v.input.constants.filter (·.name != v.name)
  let extras ← if others.any (fun c => v.name.isPrefixOf c.name) then do
    let imported ← importModules #[{module := v.name}] {} (loadExts := false)
    try pure (others.filterMap fun c => if generatedFor imported v.name c then none else some c.name)
    finally imported.freeRegions
  else pure (others.map (·.name))
  let checked := fun n => (v.env.find? n).filter fun c => !c.isUnsafe && !c.isPartial
  let result ← reduceShape stmtEnv (some extras) v.foundation.toKernelEnv checked v.name thm recorded
  return result.mapError fun (cls, msg) => refusal cls msg

private unsafe def statementContext (slot : IO.Ref (Option StmtContext)) : IO StmtContext := do
  if let some ctx ← slot.get then return ctx
  match ← loadStmtContext with
  | .error (_, lines) => throw <| IO.userError ("\n".intercalate lines.toList)
  | .ok ctx =>
    slot.set (some ctx)
    return ctx

private unsafe def premises (context : IO StmtContext) (v : Leck.VerifiedModule) (thm : TheoremVal)
    (parent : Leck.Goal) (_ : Json) : IO (Except String Json) := do
  return (← reduction v thm parent (← context).stmtEnv).map (fun cs => toJson (cs.map (·.2)))

/-- Goldbach owns namespace restrictions, its axiom allowlist, reduction rules and receipts.
    Leck supplies the actual theorem, exact axiom set, frozen proposition and kernel witness. -/
unsafe def judge (context : IO StmtContext) (v : Leck.VerifiedModule) (thm : TheoremVal) (goal : Leck.Goal) (axs : Array Name) (request : Json) :
    IO (Except String Json) := do
  -- A plain match is a proof. Task metadata belongs only to this offline caller.
  let kind ← if request == Json.null then pure "check" else IO.ofExcept (request.getObjValAs? String "kind")
  unless ["check", "refute", "reduce"].contains kind do throw <| IO.userError "invalid fixture kind"
  if thm.name != v.name then return .error (refusal "no-theorem" s!"expected {v.name}")
  let libEnv := v.foundation.toKernelEnv
  let names := (v.dependencies.map (·.name.toName)).push v.name
  for m in names do
    unless isProject m && !isDefs m && !v.foundation.header.moduleNames.contains m do
      return .error (refusal "not-a-project-module" s!"unexpected proof module {m}")
  for dep in v.dependencies do
    let (problem, regions) ← inspectNamespace libEnv dep.parts
    for region in regions.reverse do region.free
    if let some why := problem then return .error why
  if let some why := namespaceError libEnv v.input then return .error why
  if axs.contains ``sorryAx then return .error (refusal "sorry" s!"{v.name} uses sorry")
  let extra := axs.filter (!allowedAxioms.contains ·)
  unless extra.isEmpty do return .error (refusal "axiom" s!"unapproved axioms {extra.toList}")
  if goal.levels.length != thm.levelParams.length then return .error (refusal "statement" "universe arity differs")
  let mut children : Array (Expr × String) := #[]
  if kind != "check" then
    let ctx ← context
    let source ← IO.ofExcept (request.getObjValAs? String "statement")
    let original ← Leck.prepareGoal ctx.stmtEnv source
    unless original.levels.length == thm.levelParams.length do return .error (refusal "statement" "universe arity differs")
    let recorded := original.type.instantiateLevelParams original.levels (thm.levelParams.map mkLevelParam)
    let mut expected := mkApp (mkConst ``Not) recorded
    if kind == "reduce" then
      match ← reduction v thm original ctx.stmtEnv with
      | .error why => return .error why
      | .ok cs =>
        children := cs
        expected := cs.foldr (fun (t, _) b => mkForall `h .default t b) recorded
    match Leck.matchesGoal v.env thm { original with levels := thm.levelParams, type := expected } with
    | .ok true => pure ()
    | .ok false => return .error (refusal "statement" "theorem differs from catalogue judgment")
    | .error e => throw <| IO.userError (← (e.toMessageData {}).toString)
  let mut lines := #[]
  if kind == "reduce" then lines := lines.push s!"CHILDREN {children.size}"
  for h : i in [0:children.size] do lines := lines.push s!"CHILD {i+1} {children[i].2}"
  lines := lines.push s!"MODULES {" ".intercalate (names.toList.map toString)}"
  let defs := v.foundation.header.moduleNames.filter isDefs
  lines := lines.push s!"DEFS {" ".intercalate (defs.toList.map toString)}"
  lines := lines.push s!"ACCEPTED ({kind}): {v.name}; axioms {axs.toList}"
  return .ok (toJson lines)

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["validate-foundation"] then return ← validateFoundation
  let context := statementContext (← IO.mkRef none)
  Leck.workerMain args none (some ⟨"goldbach.fixture/v1", judge context⟩)
    (inspector := some ⟨"goldbach.premises/v1", premises context⟩)
