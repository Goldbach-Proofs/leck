import Leck.Query

namespace Leck
open Lean System

structure WorkerConfig where
  sysroot : FilePath
  basePath : Array FilePath
  foundation : Array String
  independent : Option Bool := none
  literalPull : Option Bool := none
  lazyFoundation : Option Bool := none
  deriving FromJson

private def WorkerConfig.isLazy (c : WorkerConfig) : Bool :=
  c.lazyFoundation.getD false

structure CheckRequest extends ModuleInfo where
  external : Array String
  deps : Array Dependency
  threads : Nat
  output : FilePath
  target : Bool
  retain : Bool := false
  cached : Option FilePath := none
  deriving FromJson

abbrev Policy := VerifiedModule → IO (Except String Json)

structure CheckedPrefix where
  dep : Dependency
  env : Kernel.Environment
  owners : NameMap Name
  uniform : Bool
  shadowed : Bool

structure RetainedMeta where
  external : Array String
  imports : Array Import
  parts : Array FilePath
  delta : Array ConstantInfo
  hadConflict : Bool

structure WorkerState where
  basisRoots : Array String := #[]
  basisModules : NameSet := {}
  extraRoots : Array String := #[]
  basis : Environment
  /-- Same mappings as basis, before any checked project declarations are restored. -/
  rawBasis : Option ImportState := none
  foundation : IO Environment
  goalEnvironment : IO Environment
  getPinned : IO NameSet
  prefixEnvs : Array CheckedPrefix := #[]
  loaded : Std.HashMap FilePath (Array ConstantInfo × CompactedRegion) := {}
  /-- Owned only until this target and its last query finish. Prefixes use
      the resident basis and `loaded` certificates, never these mappings. -/
  targetRegions : Array CompactedRegion := #[]
  last : Option VerifiedModule := none
  lastMeta : Option RetainedMeta := none

private def response (state : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("state", toJson state) :: fields)

private def err (state message : String) : Json :=
  response state [("reason", toJson message)]

private def workerError (e : IO.Error) (semantic : String := "rejected") : Json :=
  match e with
  | .userError message =>
    if resourceDiagnostic message then
      err "incomplete" message
    else err semantic message
  | _ => err "incomplete" e.toString

private structure ImportEnvironment where
  env : Kernel.Environment
  owners : NameMap Name
  uniform : Bool
  shadowed : Bool
  conflict : Option String

private structure ImportBatch where
  external : Array String
  deps : Array Dependency
  deriving FromJson

private def dedupSorted (xs : Array String) : Array String := Id.run do
  let sorted := xs.qsort (· < ·)
  let mut out : Array String := #[]
  for x in sorted do
    if out.back? != some x then
      out := out.push x
  return out

@[noinline]
private unsafe def releaseTarget (state : IO.Ref WorkerState) : IO Unit := do
  let regions ← state.modifyGet fun s =>
    (s.targetRegions, {s with last := none, lastMeta := none, targetRegions := #[]})
  freeRequestRegions regions

@[noinline]
private unsafe def releaseBasis (state : IO.Ref WorkerState) : IO Unit := do
  let emptyBasis ← mkEmptyEnvironment
  let oldBasis ← state.modifyGet fun s =>
    (s.basis, {s with
      basis := emptyBasis, rawBasis := none, basisRoots := #[]
      basisModules := {}, extraRoots := #[], prefixEnvs := #[]})
  freeImportedEnvironment oldBasis

/-- Lean's private import in two stages, retaining the import state for a second
    view of the same files. Only the original basis owns these regions. -/
private def loadBasis (config : WorkerConfig) (roots : Array String) :
    IO (Environment × ImportState) := do
  searchPathRef.set (libDir config.sysroot :: config.basePath.toList)
  if roots.isEmpty then return (← mkEmptyEnvironment, default)
  let imports : Array Import := roots.map fun n => {module := n.toName}
  if imports.any (·.module.isAnonymous) then
    throw <| IO.userError "import failed, trying to import module with anonymous name"
  withImporting do
    let (_, raw) ← (importModulesCore imports).run
    let env ← finalizeImport raw imports {} 0 (leakEnv := false) (loadExts := false)
    return (env, raw)

/-- A resident root outside the requested imports can hide a local declaration,
    even if both proofs happen to be identical. -/
private def overlapsBasis (st : WorkerState) (roots : Array String) (decls : Array ConstantInfo) : Bool :=
  st.basisRoots != roots && decls.any fun c =>
    !c.isUnsafe && !c.isPartial && (st.basis.toKernelEnv.find? c.name).isSome

/-- Both warmup and replay use exactly the same prefix identity and conflict rules. -/
private unsafe def restoreImports (config : WorkerConfig) (state : IO.Ref WorkerState)
    (req : ImportBatch) (trackExtra : Bool := false) (decls : Array ConstantInfo := #[]) :
    IO ImportEnvironment := do
  let (extraRoots, targetRoots, covered) ← do
    let st ← state.get
    if !config.isLazy then
      let pinned ← st.getPinned
      let extraRoots := dedupSorted (req.external.filter (fun s => !pinned.contains s.toName))
      let covered := extraRoots == st.extraRoots && !st.basisRoots.isEmpty
      let covered := if config.foundation.isEmpty then extraRoots == st.extraRoots else covered
      pure (extraRoots, dedupSorted (config.foundation ++ extraRoots), covered)
    else
      let extraRoots ← if trackExtra then do
        let pinned ← st.getPinned
        pure <| dedupSorted (req.external.filter (fun s => !pinned.contains s.toName))
      else
        pure st.extraRoots
      let needed := dedupSorted req.external
      -- Rebase before restoring the prefix. Loading a second copy of the
      -- same .olean files while the first is mapped forces private copies
      -- in each lane. A lazy worker can give up the wider basis instead.
      if extraRoots != st.extraRoots || overlapsBasis st needed decls then
        pure (extraRoots, needed, false)
      else
        let covered := needed.all (fun s => st.basisModules.contains s.toName)
        pure (extraRoots, dedupSorted (st.basisRoots ++ needed), covered)
  if !covered then
    if config.isLazy then
      releaseBasis state
    else
      state.modify fun s => {s with prefixEnvs := #[]}
    let (basis, raw) ← loadBasis config targetRoots
    let rawBasis := if config.isLazy && trackExtra then some raw else none
    let basisModules := basis.header.moduleNames.foldl (fun s n => s.insert n) ({} : NameSet)
    state.modify fun s => {s with
      basis, rawBasis, basisRoots := targetRoots
      basisModules, extraRoots, prefixEnvs := #[]}
  let st ← state.get
  let mut common := 0
  while common < min st.prefixEnvs.size req.deps.size do
    let some prefixEnv := st.prefixEnvs[common]? | break
    let prev := prefixEnv.dep
    let next := req.deps[common]!
    if prev.object != next.object || prev.name != next.name || prev.key != next.key then break
    common := common + 1
  let mut history := st.prefixEnvs.extract 0 common
  let mut conflict : Option String := none
  let mut env := history.back?.map (·.env) |>.getD st.basis.toKernelEnv
  let mut owners := history.back?.map (·.owners) |>.getD {}
  let mut uniform := history.back?.map (·.uniform) |>.getD true
  let mut shadowed := history.back?.map (·.shadowed) |>.getD false
  for dep in req.deps.extract common req.deps.size do
    let cached ← match (← state.get).loaded[dep.object]? with
      | some a => pure a
      | none => do
        let a ← CompactedRegion.read (α := Array ConstantInfo) dep.object #[]
        state.modify fun s => {s with loaded := s.loaded.insert dep.object a}
        pure a
    uniform := uniform && dep.parts.size == 1
    for c in cached.1 do
      if !shadowed then
        if let some previous := env.find? c.name then
          if previous != c then
            uniform := false
            -- Kernel.Environment.find? prefers the imported map over local
            -- additions. Restoring a different proof cannot override that map.
            shadowed := (st.basis.toKernelEnv.find? c.name).isSome
      if !owners.contains c.name then owners := owners.insert c.name dep.name.toName
    if conflict.isNone then
      try env ← restore env cached.1
      catch e => conflict := some e.toString
    if conflict.isNone then history := history.push ⟨dep, env, owners, uniform, shadowed⟩
  state.modify fun s => {s with prefixEnvs := history}
  return ⟨env, owners, uniform, shadowed, conflict⟩

private def nanosToMs (startNs stopNs : Nat) : Nat :=
  (stopNs - startNs) / 1000000

unsafe def verifyModule (config : WorkerConfig) (state : IO.Ref WorkerState)
    (req : CheckRequest) (policy : Policy := fun _ => pure (.ok Json.null))
    (onReplay : IO Unit := pure ()) (needsFoundation : Bool := true) : IO Json := do
  releaseTarget state
  let own := fun regions => state.modify fun s => {s with targetRegions := s.targetRegions ++ regions}
  let tRead0 ← IO.monoNanosNow
  let (data, exports) ← readInputViews req.parts own
  let tRead1 ← IO.monoNanosNow
  let readNs := tRead1 - tRead0
  unless data.imports == req.imports do
    throw <| IO.userError s!"compiled imports changed for {req.name} during resolution"
  let tRestore0 ← IO.monoNanosNow
  let prepared ← restoreImports config state ⟨req.external, req.deps⟩ req.retain
    (if exports.isSome then #[] else data.constants)
  let tRestore1 ← IO.monoNanosNow
  let mut restoreNs := tRestore1 - tRestore0
  let st ← state.get
  let mut env := prepared.env
  let mut owners := prepared.owners
  let conflict := prepared.conflict
  -- Eager workers share their basis with the goal issuer. Keep their exact
  -- import fallback, as well as Lean's visibility and proof selection rules.
  let exactView := exports.isSome || conflict.isSome || prepared.shadowed ||
    overlapsBasis st req.external data.constants
  if exactView then
    let tView0 ← IO.monoNanosNow
    try
      env ← importView req.imports req.deps (req.parts.size > 1) st.basis.toKernelEnv
        st.loaded conflict.isSome onReplay own (config.independent.getD false) (config.literalPull.getD false)
    catch e => return workerError e
    let imported := req.deps.foldl (fun s d => s.insert d.name.toName) ({} : NameSet)
    owners := owners.foldl (init := {}) fun table n original =>
      if (env.find? n).isNone then table else
        let owner := (env.const2ModIdx[n]?.bind (fun i => env.header.moduleNames[i.toNat]?)).getD original
        if imported.contains owner then table.insert n owner else table
    let tView1 ← IO.monoNanosNow
    restoreNs := restoreNs + (tView1 - tView0)
  let tReplay0 ← IO.monoNanosNow
  let checked ← if let some cached := req.cached then do
    let (delta, region) ← CompactedRegion.read (α := Array ConstantInfo) cached #[]
    own #[region]
    pure ⟨← restore env delta, delta, #[]⟩
  else do
    onReplay
    try
      replay env data.constants req.threads (config.independent.getD false) (config.literalPull.getD false)
    catch e => return workerError e
  try validateExports exports checked.env
  catch e => return workerError e
  let tReplay1 ← IO.monoNanosNow
  let mut verdict := Json.null
  if req.target then
    for c in checked.delta do owners := owners.insert c.name req.name.toName
    let foundation ← if needsFoundation then st.foundation else pure st.basis
    let verified : VerifiedModule := {
      name := req.name.toName, env := checked.env, input := data
      dependencies := req.deps, owners, foundation, goalEnvironment := st.goalEnvironment
      uniformImports := prepared.uniform && !exactView }
    let evaluated ← policy verified
    match evaluated with
    | .ok report => verdict := report
    | .error reason => return response "rejected" [("reason", toJson reason), ("modulePolicyRejected", toJson true)]
    if req.retain then
      let retained : RetainedMeta := {
        external := req.external, imports := req.imports, parts := req.parts
        delta := checked.delta, hadConflict := conflict.isSome }
      state.modify fun s => {s with last := some verified, lastMeta := some retained}
  let tSave0 ← IO.monoNanosNow
  if req.cached.isNone then
    discard <| CompactedRegion.save req.output (req.name.toName.str "_leck") checked.delta #[] none
  let tSave1 ← IO.monoNanosNow
  return response (if req.cached.isSome then "reused" else "replayed") ([
    ("policy", verdict),
    ("spans", toJson checked.spans),
    ("declarations", toJson checked.delta.size),
    ("restoreMs", toJson (restoreNs / 1000000)),
    ("readMs", toJson (readNs / 1000000)),
    ("replayMs", toJson (nanosToMs tReplay0 tReplay1)),
    ("saveMs", toJson (nanosToMs tSave0 tSave1))
  ] ++ (if req.retain then [("extraRoots", toJson st.extraRoots)] else []) ++
    (conflict.map (fun msg => [("reason", toJson s!"rechecked import closure: {msg}")])).getD [])

def decode [FromJson α] (line : String) : IO α :=
  IO.ofExcept (Json.parse line >>= fromJson?)

private def writeReply (j : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn j.compress
  out.flush

structure ImportQuery where
  name : String
  imports : Array Import
  deriving FromJson

/-- Classify the header against the resident authority without loading another foundation. -/
private def classifyImports (config : WorkerConfig) (pinned : NameSet) (req : ImportQuery) : IO Json := do
  let trusted (name : Name) := do
    return pinned.contains name || (← (modToFilePath (libDir config.sysroot) name "olean").pathExists)
  if ← trusted req.name.toName then
    throw <| IO.userError s!"target shadows trusted module {req.name}"
  let oldPath ← searchPathRef.get
  try
    searchPathRef.set (config.basePath.push (libDir config.sysroot)).toList
    let mut external : Array Name := #[]
    for imp in req.imports do
      if ← trusted imp.module then
        validateTrustedPath config.sysroot config.basePath imp.module
        external := external.push imp.module
    return response "classified" [("trusted", toJson external)]
  finally
    searchPathRef.set oldPath

/-- Memoize the issuer view after successful initialization. Replacing the action also
    releases its reference to the intermediate import state. Requests run serially. -/
private unsafe def issuerEnvironment (config : WorkerConfig) (prepare : IO Environment)
    (loadExts : Bool := true) : IO (IO Environment) := do
  let slot ← IO.mkRef (Sum.inl prepare : Sum (IO Environment) Environment)
  return do
    match ← slot.get with
    | .inr env => return env
    | .inl load =>
      let original ← searchPathRef.get
      try
        searchPathRef.set (libDir config.sysroot :: config.basePath.toList)
        if loadExts then enableInitializersExecution
        let env ← load
        slot.set (.inr env)
        return env
      finally searchPathRef.set original

private unsafe def memoizePinned (config : WorkerConfig) : IO (IO NameSet) := do
  let slot ← IO.mkRef (none : Option NameSet)
  return do
    match ← slot.get with
    | some s => return s
    | none =>
      let s ← foundationModuleNames config.sysroot config.basePath config.foundation
      slot.set (some s)
      return s

private unsafe def workerFoundation (config : WorkerConfig) :
    IO (Environment × Array String × NameSet × IO NameSet × IO Environment × IO Environment) := do
  searchPathRef.set (libDir config.sysroot :: config.basePath.toList)
  if config.foundation.isEmpty then
    let empty ← mkEmptyEnvironment
    let goalEnv ← issuerEnvironment config (goalEnvironment #[])
    return (empty, #[], {}, pure {}, pure empty, goalEnv)
  if config.foundation.any (·.toName.isAnonymous) then
    throw <| IO.userError "import failed, trying to import module with anonymous name"
  if config.isLazy then
    let getPinned ← memoizePinned config
    let empty ← mkEmptyEnvironment
    let foundationEnv ← issuerEnvironment config (trustedEnvironment config.sysroot config.basePath config.foundation) false
    let goalEnv ← issuerEnvironment config (goalEnvironment config.foundation true) true
    return (empty, #[], {}, getPinned, foundationEnv, goalEnv)
  let imports : Array Import := config.foundation.map fun n => {module := n.toName}
  let (basis, raw) ← loadBasis config config.foundation
  let pinned := basis.header.moduleNames.foldl (fun s n => s.insert n) ({} : NameSet)
  let issuer ← issuerEnvironment config (withImporting <|
    finalizeImport raw imports {} 0 (leakEnv := false) (loadExts := true))
  return (basis, dedupSorted config.foundation, pinned, pure pinned, pure basis, issuer)

private unsafe def extendRetainedEnv (config : WorkerConfig) (state : IO.Ref WorkerState)
    (v : VerifiedModule) (regions : IO.Ref (Array CompactedRegion)) (missingMods : Array Name) :
    IO Kernel.Environment := do
  let st ← state.get
  let pinned ← st.getPinned
  let pinnedMissing := missingMods.filter (fun m => pinned.contains m && !v.env.header.moduleNames.contains m)
  if pinnedMissing.isEmpty then
    return v.env
  let some retained := st.lastMeta | return v.env
  let roots := dedupSorted (st.basisRoots ++ pinnedMissing.map Name.toString)
  let extBasis ← trustedEnvironment config.sysroot config.basePath roots
  let own := fun rs => regions.modify (· ++ rs)
  own extBasis.header.regions
  let mut env := extBasis.toKernelEnv
  if retained.parts.size > 1 || retained.hadConflict then
    env ← importView retained.imports v.dependencies (retained.parts.size > 1) env st.loaded retained.hadConflict
      (pure ()) own (config.independent.getD false) (config.literalPull.getD false)
  else
    for dep in v.dependencies do
      let some cached := st.loaded[dep.object]? | throw <| IO.userError s!"missing checked object for {dep.name}"
      env ← restore env cached.1
  restore env retained.delta

/-- Entry point for a trusted host worker. Use a fresh target when a policy must run on each request. -/
unsafe def serve (policy : Policy := fun _ => pure (.ok Json.null))
    (onGoal : Option GoalPolicy := none) (inspector : Option TheoremInspector := none)
    (hasModulePolicy : Bool := true) : IO Unit := do
  let input ← IO.getStdin
  let config : WorkerConfig ← decode (← input.getLine)
  let (basis, basisRoots, basisModules, getPinned, foundationEnv, goalEnv) ← workerFoundation config
  let needsFoundation := hasModulePolicy || onGoal.isSome || inspector.isSome
  -- With no explicit baseline, goal issuance uses Init while module replay starts empty.
  let operatorFoundation : IO Environment ← if config.foundation.isEmpty then
    issuerEnvironment config (goalEnvironment #[] false) false else pure foundationEnv
  let state ← IO.mkRef {
    basisRoots, basisModules, basis, getPinned
    foundation := foundationEnv, goalEnvironment := goalEnv : WorkerState}
  writeReply (response "ready" [("githash", toJson Lean.githash), ("pinnedImports", toJson 1),
    ("independentKernel", toJson (if (config.independent.getD false) then 1 else 0))])
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    try
      let message ← IO.ofExcept (Json.parse line)
      if let .ok request := message.getObjVal? "foundationGoal" then
        let goal : FoundationGoal ← IO.ofExcept (fromJson? request)
        let originalPath ← searchPathRef.get
        try
          searchPathRef.set (libDir config.sysroot :: config.basePath.toList)
          let env ← goalEnv
          let parsed : Except IO.Error Goal ←
            try pure (.ok (← prepareGoal env goal.text goal.limits)) catch e => pure (.error e)
          match parsed with
          | .error e => writeReply (workerError e "goalError")
          | .ok value =>
            discard <| CompactedRegion.save goal.output `Leck.goal value #[] none
            writeReply (response "issued" [])
        finally searchPathRef.set originalPath
      else if let .ok request := message.getObjVal? "inspectWith" then
        let st ← state.get
        let some v := st.last | throw <| IO.userError "no retained verified module"
        let regions ← IO.mkRef #[]
        try writeReply (← inspectTheoremWith v (← IO.ofExcept (fromJson? request)) regions inspector
          (st.rawBasis.map fun raw => (st.basis, raw)))
        finally for region in (← regions.get).reverse do region.free
      else if let .ok request := message.getObjVal? "query" then
        let st ← state.get
        let some v := st.last | throw <| IO.userError "no retained verified module"
        let regions ← IO.mkRef #[]
        try
          let extendEnv := extendRetainedEnv config state v regions
          writeReply (← queryTheorem v (← IO.ofExcept (fromJson? request)) regions onGoal
            operatorFoundation extendEnv (st.rawBasis.map fun raw => (st.basis, raw)))
        finally freeRequestRegions (← regions.get)
      else if let .ok request := message.getObjVal? "classifyImports" then
        writeReply (← classifyImports config (← getPinned) (← IO.ofExcept (fromJson? request)))
      else if let .ok request := message.getObjVal? "warmImports" then
        releaseTarget state
        let _ ← restoreImports config state (← IO.ofExcept (fromJson? request))
        writeReply (response "warmed" [("prefix", toJson (← state.get).prefixEnvs.size)])
      else
        try
          writeReply (← verifyModule config state (← IO.ofExcept (fromJson? message)) policy
            (writeReply (response "running" [])) needsFoundation)
        finally
          if (← state.get).last.isNone then releaseTarget state
    catch e => writeReply (err "incomplete" e.toString)

end Leck
