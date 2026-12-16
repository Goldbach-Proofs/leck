import Lean
import Lean.Util.FoldConsts

namespace Leck
open Lean

/-- Complete summaries only. An active vertex belongs to an unfinished strongly connected component. -/
abbrev AxiomTable := Std.HashMap Name (Array Name)

structure AuditState where
  facts : AxiomTable := {}
  active : Std.HashMap Name Nat := {}
  stack : Array Name := #[]
  partials : AxiomTable := {}
  visited : Nat := 0
  hits : Nat := 0
  seed : AxiomTable := {}
  used : NameSet := {}

private inductive Visit where
  | done (axioms : Array Name)
  | active (index : Nat)

private def includeAxioms (xs ys : Array Name) : Array Name := Id.run do
  let mut result := xs
  for y in ys do
    unless result.contains y do result := result.push y
  return result

-- Lean's foldConsts already visits each constant once per expression.
-- Only names shared by the type and body need deduplication. Axiom
-- summaries, unlike edges of the dependency graph, are sorted below.
private def auditDependencies (c : ConstantInfo) : Array Name :=
  match c.value? (allowOpaque := true) with
  | none => c.getUsedConstantsAsSet.toArray
  | some body =>
    let names := c.type.getUsedConstants
    let inType := Std.HashSet.ofArray names
    body.foldConsts names fun n deps =>
      if inType.contains n then deps else deps.push n

private partial def visit (env : Kernel.Environment) (name : Name) :
    StateT AuditState (Except String) Visit := do
  let s ← get
  if let some axs := s.facts[name]? then
    modify fun s => { s with hits := s.hits + 1 }
    return .done axs
  unless s.seed.isEmpty do
    if let some axs := s.seed[name]? then
      modify fun s => { s with hits := s.hits + 1, used := s.used.insert name }
      return .done axs
  if let some idx := s.active[name]? then return .active idx
  let some c := env.find? name | throw s!"missing checked declaration {name}"
  if c.isUnsafe || c.isPartial then throw s!"unverified dependency {name}"
  let index := s.stack.size
  modify fun s => { s with
    stack := s.stack.push name
    active := s.active.insert name index
    visited := s.visited + 1 }
  let mut low := index
  let mut axs := if c matches .axiomInfo _ then #[name] else #[]
  for dep in auditDependencies c do
    match ← visit env dep with
    | .active pos => low := min low pos
    | .done ds => axs := includeAxioms axs ds
  if low < index then
    modify fun s => { s with partials := s.partials.insert name axs }
    return .active low
  let members := (← get).stack.extract index (← get).stack.size
  for member in members do
    if let some more := (← get).partials[member]? then axs := includeAxioms axs more
  axs := axs.qsort Name.lt
  modify fun s => Id.run do
    let mut facts := s.facts
    let mut active := s.active
    let mut partials := s.partials
    for member in members do
      facts := facts.insert member axs
      active := active.erase member
      partials := partials.erase member
    return { s with facts, active, partials, stack := s.stack.shrink index }
  return .done axs

/-- Keep completed declarations separate from the immutable seed. Queries can publish
    new summaries without copying or walking all the previously checked declarations. -/
def auditNewDeclarations (env : Kernel.Environment) (name : Name) (known : AxiomTable) :
    Except String (Array Name × AuditState) := do
  let (result, state) ← (visit env name).run {seed := known}
  match result with
  | .done axs => return (axs, state)
  | .active _ => throw "unfinished axiom component"

/-- Return the complete table, including the caller's previously checked declarations. -/
def auditDeclaration (env : Kernel.Environment) (name : Name) (known : AxiomTable := {}) :
    Except String (Array Name × AuditState) := do
  let (axs, state) ← auditNewDeclarations env name known
  if known.isEmpty then return (axs, state)
  let mut facts := known
  for (key, summary) in state.facts do
    facts := facts.insert key summary
  return (axs, { state with facts })

end Leck
