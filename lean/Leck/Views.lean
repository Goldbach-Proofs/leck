import Leck.Inputs

namespace Leck
open Lean System

structure Dependency where
  name : String
  object : FilePath
  parts : Array FilePath
  key : String := ""
  deriving FromJson, Inhabited

/-- An exported declaration may hide a verified implementation behind an axiom of the same type. -/
def exposes (certified visible : ConstantInfo) : Bool :=
  certified == visible ||
    (visible matches .axiomInfo _) && !certified.isUnsafe && !certified.isPartial &&
      !visible.isUnsafe && certified.toConstantVal == visible.toConstantVal

def validateExports (exports : Option ModuleData) (checked : Kernel.Environment) : IO Unit := do
  let some pub := exports | return
  unless pub.constNames == pub.constants.map (·.name) do
    throw <| IO.userError "exported declaration names disagree with their entries"
  for c in pub.constants do
    if c.isUnsafe || c.isPartial then continue
    unless (checked.find? c.name).any (exposes · c) do
      throw <| IO.userError s!"exported declaration {c.name} differs from its checked private view"

/-- Let the pinned importer compute the precise visibility at this root. Every safe
    project declaration selected by the importer must be backed by a checked certificate.
    In particular a private implementation cannot leak into an ordinary public import. -/
unsafe def importView (imports : Array Import) (deps : Array Dependency) (split : Bool)
    (foundation : Kernel.Environment) (artifacts : Std.HashMap FilePath (Array ConstantInfo × CompactedRegion))
    (recheck : Bool) (onReplay : IO Unit) (own : Array CompactedRegion → IO Unit)
    (independent : Bool := false)
    (literalPull : Bool := false) : IO Kernel.Environment := do
  let arts := deps.foldl (fun m d => m.insert d.name.toName (.ofArrays #[d.parts])) ({} : NameMap ImportArtifacts)
  let names := deps.foldl (fun s d => s.insert d.name.toName) ({} : NameSet)
  let view ← importModules imports {} (loadExts := false)
    (level := if split then .exported else .private) (arts := arts)
  -- The returned kernel environment borrows these mappings. Register them
  -- before validation so even a rejected import is cleaned up by its owner.
  own view.header.regions
  let mut witnesses : Std.HashMap Name (Array ConstantInfo) := {}
  for d in deps do
    let some (cs, _) := artifacts[d.object]? | throw <| IO.userError s!"missing checked object for {d.name}"
    for c in cs do witnesses := witnesses.insert c.name ((witnesses.getD c.name #[]).push c)
  let mut selected : Constants := {}
  for m in view.header.moduleNames, data in view.header.moduleData do
    if !names.contains m then continue
    unless data.constNames == data.constants.map (·.name) do
      throw <| IO.userError s!"imported declaration names disagree with their entries in {m}"
    for c in data.constants do
      let some actual := view.toKernelEnv.find? c.name | throw <| IO.userError s!"missing imported declaration {c.name}"
      if actual.isUnsafe || actual.isPartial then continue
      unless (foundation.find? c.name).any (exposes · actual) ||
          (witnesses.getD c.name #[]).any (exposes · actual) do
        throw <| IO.userError s!"imported declaration {c.name} has no matching checked implementation"
      if (foundation.find? c.name).isNone then selected := selected.insert c.name actual
  if recheck then
    -- Recheck non-composable deltas in the importer's chosen view using the same backend.
    onReplay
    if independent then KernelStream.check foundation (selected.toArray.map (·.2)) literalPull
    else discard <| foundation.replay selected
  return view.toKernelEnv

end Leck
