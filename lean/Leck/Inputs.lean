import Lean
import Leck.Replay

namespace Leck
open Lean System

structure Binding where
  name : String
  path : FilePath
  deriving FromJson, ToJson, Inhabited

structure ScanRequest where
  targets : Array String
  searchPath : Array FilePath
  basePath : Array FilePath
  foundation : Array String
  sysroot : FilePath
  bindings : Array Binding := #[]
  strict : Bool := false
  deriving FromJson

structure ModuleInfo where
  name : String
  parts : Array FilePath
  imports : Array Import
  deriving ToJson, FromJson, Inhabited

def libDir (sysroot : FilePath) : FilePath := sysroot / "lib" / "lean"

def trustedEnvironment (sysroot : FilePath) (path : Array FilePath) (roots : Array String) :
    IO Environment := do
  searchPathRef.set (libDir sysroot :: path.toList)
  if roots.isEmpty then return ← mkEmptyEnvironment
  importModules (roots.map fun n => {module := n.toName}) {} (loadExts := false)

/-- Read the private view used by Lean's independent checker. Split modules store a complete
    view in the last part, with references into the preceding compacted regions. -/
def readInput (parts : Array FilePath) : IO ModuleData := do
  if parts.isEmpty then throw <| IO.userError "missing compiled module"
  let data ← readModuleDataParts parts
  let some (first, _) := data[0]? | throw <| IO.userError "missing module header"
  let split := first.isModule
  unless parts.size == (if split then 3 else 1) do
    throw <| IO.userError s!"incomplete compiled module {parts[0]!}"
  let some (last, _) := data.back? | throw <| IO.userError "missing module data"
  unless last.constNames == last.constants.map (·.name) do
    throw <| IO.userError "compiled declaration names disagree with their entries"
  return last

private structure ScanState where
  done : NameSet := {}
  active : NameSet := {}
  graph : Array ModuleInfo := #[]

/-- Check the selected file for a trusted import against the authority's resolution order. -/
def validateTrustedPath (sysroot : FilePath) (basePath : Array FilePath) (name : Name) : IO Unit := do
  let pinned := modToFilePath (libDir sysroot) name "olean"
  let expected ← if ← pinned.pathExists then pure pinned else do
    let some p ← basePath.findSomeM? fun d => do
      let p := modToFilePath d name "olean"
      return if ← p.pathExists then some p else none
      | throw <| IO.userError s!"missing foundation file {name}"
    pure p
  unless (← IO.FS.realPath (← findOLean name)) == (← IO.FS.realPath expected) do
    throw <| IO.userError s!"shadowed trusted import {name}"

partial def inspect (request : ScanRequest) : IO (Array ModuleInfo) := do
  let foundation ← trustedEnvironment request.sysroot request.basePath request.foundation
  let trusted := foundation.header.moduleNames.foldl (fun s n => s.insert n) ({} : NameSet)
  let overrides := request.bindings.foldl (fun m b => m.insert b.name.toName b.path) ({} : NameMap FilePath)
  searchPathRef.set ((request.searchPath ++ request.basePath).push (libDir request.sysroot)).toList
  let (_, state) ← (request.targets.forM (fun n => visit trusted overrides n.toName true)).run {}
  return state.graph
where
  visit (trusted : NameSet) (overrides : NameMap FilePath) (name : Name) (root : Bool) :
      StateRefT ScanState IO Unit := do
    if (← get).done.contains name then return
    if (← get).active.contains name then throw <| IO.userError s!"cyclic import {name}"
    let pinned := modToFilePath (libDir request.sysroot) name "olean"
    let isSystem ← pinned.pathExists
    if trusted.contains name || isSystem then
      if root || (overrides.find? name).isSome then
        throw <| IO.userError s!"target or binding shadows trusted module {name}"
      -- Trusted imports must resolve to the same files as the isolated foundation.
      validateTrustedPath request.sysroot request.basePath name
      modify fun st => {st with done := st.done.insert name}
      return
    let path ← match overrides.find? name with
      | some p => pure p
      | none => if request.strict then throw <| IO.userError s!"missing prepared binding {name}"
                else findOLean name
    let path ← IO.FS.realPath path
    let (header, _) ← readModuleData path
    let parts := if header.isModule then
      #[path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path]
      else #[path]
    let data ← if header.isModule then readInput parts else pure header
    modify fun st => {st with active := st.active.insert name}
    for dep in data.imports do visit trusted overrides dep.module false
    modify fun st => {
      done := st.done.insert name
      active := st.active.erase name
      graph := st.graph.push ⟨name.toString, parts, data.imports⟩}

structure GoalScanRequest where
  sysroot : FilePath
  searchPath : Array FilePath := #[]
  basePath : Array FilePath := #[]
  hasBaselineIdentity : Bool := false
  imports : Array String := #[]
  deriving FromJson

private def isWithinDir (path dir : FilePath) : Bool :=
  let pc := path.normalize.components
  let dc := dir.normalize.components
  dc.length ≤ pc.length && pc.take dc.length == dc

private def realPathOrNormalize (p : FilePath) : IO FilePath := do
  try IO.FS.realPath p catch _ => pure p.normalize

/-- Resolve non-foundation imports in topological order using the same search precedence
    as goal elaboration (`sysroot` -> `searchPath` -> `basePath`). -/
partial def scanGoalImports (request : GoalScanRequest) : IO (Array ModuleInfo) := do
  if request.imports.isEmpty then return #[]
  let sysLib ← realPathOrNormalize (libDir request.sysroot)
  let dynDirs ← request.searchPath.mapM realPathOrNormalize
  let baseDirs ← request.basePath.mapM realPathOrNormalize
  let oldPath ← searchPathRef.get
  try
    searchPathRef.set (libDir request.sysroot :: (request.searchPath ++ request.basePath).toList)
    let (_, state) ← (request.imports.forM (fun n => visit sysLib dynDirs baseDirs n.toName)).run {}
    return state.graph
  finally
    searchPathRef.set oldPath
where
  visit (sysLib : FilePath) (dynDirs baseDirs : Array FilePath) (name : Name) :
      StateRefT ScanState IO Unit := do
    if name.isAnonymous then
      throw <| IO.userError "import failed, trying to import module with anonymous name"
    if (← get).done.contains name then return
    if (← get).active.contains name then throw <| IO.userError s!"cyclic import {name}"
    let actual ← IO.FS.realPath (← findOLean name)
    if isWithinDir actual sysLib then
      modify fun st => {st with done := st.done.insert name}
      return
    let inDyn := dynDirs.any (isWithinDir actual ·)
    if request.hasBaselineIdentity && !inDyn && baseDirs.any (isWithinDir actual ·) then
      modify fun st => {st with done := st.done.insert name}
      return
    let (header, _) ← readModuleData actual
    let parts := if header.isModule then
      #[actual, OLeanLevel.server.adjustFileName actual, OLeanLevel.private.adjustFileName actual]
      else #[actual]
    let data ← if header.isModule then readInput parts else pure header
    modify fun st => {st with active := st.active.insert name}
    for dep in data.imports do visit sysLib dynDirs baseDirs dep.module
    modify fun st => {
      done := st.done.insert name
      active := st.active.erase name
      graph := st.graph.push ⟨name.toString, parts, data.imports⟩}

end Leck
