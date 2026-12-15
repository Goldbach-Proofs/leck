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

/-- Lean 4.36's `findOLean` caches package names, including names backed by
    transitive imports' compacted regions. A successful lookup on a different
    search path replaces that cache. Merely setting `searchPathRef` does not. -/
private def clearImportPathCache : IO Unit := do
  let path ← searchPathRef.get
  try
    -- Repeat the first directory to change the key without changing resolution.
    if let first :: _ := path then
      searchPathRef.set (first :: path)
      discard <| findOLean `Init
  finally
    searchPathRef.set path

@[noinline]
unsafe def freeImportedEnvironment (env : Environment) : IO Unit := do
  if env.header.regions.isEmpty then return
  clearImportPathCache
  env.freeRegions

/-- A request owns the mappings of its input, certificate and any exact import
    view. Drop all derived environments and serialize the reply before release.
    Private module parts can reference earlier parts of the same mapping. -/
@[noinline]
unsafe def freeRequestRegions (regions : Array CompactedRegion) : IO Unit := do
  if regions.isEmpty then return
  clearImportPathCache
  for region in regions.reverse do region.free

/-- Read the private view used by Lean's independent checker. Split modules store a complete
    view in the last part, with references into the preceding compacted regions. -/
def readInputViews (parts : Array FilePath) (own : Array CompactedRegion → IO Unit) :
    IO (ModuleData × Option ModuleData) := do
  if parts.isEmpty then throw <| IO.userError "missing compiled module"
  let data ← readModuleDataParts parts
  own (data.map (·.2))
  let some (first, _) := data[0]? | throw <| IO.userError "missing module header"
  let split := first.isModule
  unless parts.size == (if split then 3 else 1) do
    throw <| IO.userError s!"incomplete compiled module {parts[0]!}"
  let some (last, _) := data.back? | throw <| IO.userError "missing module data"
  unless last.constNames == last.constants.map (·.name) do
    throw <| IO.userError "compiled declaration names disagree with their entries"
  return (last, if split then some first else none)

def readInput (parts : Array FilePath) : IO ModuleData := do
  return (← readInputViews parts (fun _ => pure ())).1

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

private def copyName : Name → Name
  | .anonymous => .anonymous
  | .str p s => Name.mkStr (copyName p) (String.ofList s.toList)
  | .num p n => Name.mkNum (copyName p) (if n == 0 then 0 else (n - 1) + 1)

@[noinline]
private def extractImports (data : ModuleData) : Array Name := Id.run do
  let mut out : Array Name := Array.emptyWithCapacity data.imports.size
  for imp in data.imports do
    out := out.push (copyName imp.module)
  return out

@[noinline]
private def readHeaderInfo (data : ModuleData) : Bool × Array Name :=
  if data.isModule then (true, #[]) else (false, extractImports data)

/-- Return owned names only. A split file's first part does not describe its private imports. -/
unsafe def plainImportNames? (file : FilePath) : IO (Option (Array Name)) := do
  let (data, region) ← readModuleData file
  try
    let (isMod, names) := readHeaderInfo data
    return if isMod then none else some names
  finally region.free

private unsafe def readModuleImportNames (mod : Name) : IO (Array Name) := do
  let mFile ← findOLean mod
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {mod} does not exist"
  let regions ← IO.mkRef (#[] : Array CompactedRegion)
  try
    let (main, mainRegion) ← CompactedRegion.read (α := ModuleData) mFile #[]
    regions.modify (·.push mainRegion)
    let (isMod, mainImps) := readHeaderInfo main
    if !isMod then
      return mainImps
    let sFile := OLeanLevel.server.adjustFileName mFile
    let (_, serverRegion) ← CompactedRegion.read (α := ModuleData) sFile #[mainRegion]
    regions.modify (·.push serverRegion)
    let pFile := OLeanLevel.private.adjustFileName mFile
    let (priv, privRegion) ← CompactedRegion.read (α := ModuleData) pFile #[mainRegion, serverRegion]
    regions.modify (·.push privRegion)
    return extractImports priv
  finally
    for region in (← regions.get).reverse do
      region.free

/-- Compute the transitive module-name closure of `foundation` without finalizing an Environment.
    Each `.olean` region is released immediately after extracting its import names. -/
unsafe def foundationModuleNames (sysroot : FilePath) (basePath : Array FilePath)
    (foundation : Array String) : IO NameSet := do
  if foundation.isEmpty then return {}
  let roots := foundation.map String.toName
  if roots.any Name.isAnonymous then
    throw <| IO.userError "import failed, trying to import module with anonymous name"
  let oldPath ← searchPathRef.get
  try
    searchPathRef.set (libDir sysroot :: basePath.toList)
    let mut visited : NameSet := {}
    let mut stack : Array Name := roots.reverse
    while h : stack.size > 0 do
      let mod := stack.back
      stack := stack.pop
      if visited.contains mod then continue
      visited := visited.insert mod
      let imps ← readModuleImportNames mod
      for imp in imps do
        unless visited.contains imp do
          stack := stack.push imp
    return visited
  finally
    searchPathRef.set oldPath

unsafe def inspect (request : ScanRequest) : IO (Array ModuleInfo) := do
  let trusted ← foundationModuleNames request.sysroot request.basePath request.foundation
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
