import Leck.Query

namespace Leck
open Lean System

structure WorkerConfig where
  sysroot : FilePath
  basePath : Array FilePath
  foundation : Array String
  independent : Option Bool := none
  literalPull : Option Bool := none
  deriving FromJson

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

structure WorkerState where
  roots : Array String := #[]
  basis : Environment
  foundation : Environment
  goalEnvironment : IO Environment
  pinned : NameSet
  prefixEnvs : Array CheckedPrefix := #[]
  loaded : Std.HashMap FilePath (Array ConstantInfo × CompactedRegion) := {}
  last : Option VerifiedModule := none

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
  conflict : Option String

private structure ImportBatch where
  external : Array String
  deps : Array Dependency
  deriving FromJson

/-- Both warmup and replay use exactly the same prefix identity and conflict rules. -/
private unsafe def restoreImports (config : WorkerConfig) (state : IO.Ref WorkerState)
    (req : ImportBatch) : IO ImportEnvironment := do
  let st ← state.get
  let roots := (req.external.filter (fun s => !st.pinned.contains s.toName)).qsort (· < ·)
  if roots != st.roots then
    let basis ← trustedEnvironment config.sysroot config.basePath (config.foundation ++ roots)
    state.set {st with roots, basis, prefixEnvs := #[]}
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
  for dep in req.deps.extract common req.deps.size do
    let cached ← match (← state.get).loaded[dep.object]? with
      | some a => pure a
      | none => do
        let a ← CompactedRegion.read (α := Array ConstantInfo) dep.object #[]
        state.modify fun s => {s with loaded := s.loaded.insert dep.object a}
        pure a
    uniform := uniform && dep.parts.size == 1
    for c in cached.1 do
      if uniform then
        if let some previous := env.find? c.name then
          if previous != c then uniform := false
      if !owners.contains c.name then owners := owners.insert c.name dep.name.toName
    if conflict.isNone then
      try env ← restore env cached.1
      catch e => conflict := some e.toString
    if conflict.isNone then history := history.push ⟨dep, env, owners, uniform⟩
  state.modify fun s => {s with prefixEnvs := history}
  return ⟨env, owners, uniform, conflict⟩

private def nanosToMs (startNs stopNs : Nat) : Nat :=
  (stopNs - startNs) / 1000000

unsafe def verifyModule (config : WorkerConfig) (state : IO.Ref WorkerState)
    (req : CheckRequest) (policy : Policy := fun _ => pure (.ok Json.null))
    (onReplay : IO Unit := pure ()) : IO Json := do
  state.modify fun s => {s with last := none}
  let tRestore0 ← IO.monoNanosNow
  let prepared ← restoreImports config state ⟨req.external, req.deps⟩
  let tRestore1 ← IO.monoNanosNow
  let mut restoreNs := tRestore1 - tRestore0
  let st ← state.get
  let mut env := prepared.env
  let mut owners := prepared.owners
  let conflict := prepared.conflict
  let tRead0 ← IO.monoNanosNow
  let data ← readInput req.parts
  let tRead1 ← IO.monoNanosNow
  let readNs := tRead1 - tRead0
  unless data.imports == req.imports do
    throw <| IO.userError s!"compiled imports changed for {req.name} during resolution"
  if req.parts.size > 1 || conflict.isSome then
    let tView0 ← IO.monoNanosNow
    try
      env ← importView req.imports req.deps (req.parts.size > 1) st.basis.toKernelEnv
        (← state.get).loaded conflict.isSome onReplay (config.independent.getD false) (config.literalPull.getD false)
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
    let (delta, _) ← CompactedRegion.read (α := Array ConstantInfo) cached #[]
    pure ⟨← restore env delta, delta, #[]⟩
  else do
    onReplay
    try
      replay env data.constants req.threads (config.independent.getD false) (config.literalPull.getD false)
    catch e => return workerError e
  try validateExports req.parts checked.env
  catch e => return workerError e
  let tReplay1 ← IO.monoNanosNow
  let mut verdict := Json.null
  if req.target then
    for c in checked.delta do owners := owners.insert c.name req.name.toName
    let verified : VerifiedModule := {
      name := req.name.toName, env := checked.env, input := data
      dependencies := req.deps, owners, foundation := st.foundation, goalEnvironment := st.goalEnvironment
      uniformImports := prepared.uniform && req.parts.size == 1 && conflict.isNone }
    let evaluated ← policy verified
    match evaluated with
    | .ok report => verdict := report
    | .error reason => return response "rejected" [("reason", toJson reason), ("modulePolicyRejected", toJson true)]
    if req.retain then state.modify fun s => {s with last := some verified}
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
  ] ++ (if req.retain then [("extraRoots", toJson st.roots)] else []) ++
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

private unsafe def workerFoundation (config : WorkerConfig) : IO (Environment × IO Environment) := do
  searchPathRef.set (libDir config.sysroot :: config.basePath.toList)
  if config.foundation.isEmpty then
    return (← mkEmptyEnvironment, ← issuerEnvironment config (goalEnvironment #[]))
  let imports : Array Import := config.foundation.map fun n => {module := n.toName}
  if imports.any (·.module.isAnonymous) then
    throw <| IO.userError "import failed, trying to import module with anonymous name"
  -- Both views use Lean's importModules stages on exactly the same pinned module data.
  let (raw, basis) ← withImporting do
    let (_, raw) ← (importModulesCore imports).run
    let basis ← finalizeImport raw imports {} 0 (leakEnv := false) (loadExts := false)
    pure (raw, basis)
  let issuer ← issuerEnvironment config (withImporting <|
    finalizeImport raw imports {} 0 (leakEnv := false) (loadExts := true))
  return (basis, issuer)

/-- Entry point for a trusted host worker. Use a fresh target when a policy must run on each request. -/
unsafe def serve (policy : Policy := fun _ => pure (.ok Json.null))
    (onGoal : Option GoalPolicy := none) (inspector : Option TheoremInspector := none) : IO Unit := do
  let input ← IO.getStdin
  let config : WorkerConfig ← decode (← input.getLine)
  let (basis, goalEnv) ← workerFoundation config
  let pinned := basis.header.moduleNames.foldl (fun s n => s.insert n) ({} : NameSet)
  -- With no explicit baseline, goal issuance uses Init while module replay starts empty.
  let operatorFoundation : IO Environment ← if config.foundation.isEmpty then
    issuerEnvironment config (goalEnvironment #[] false) false else pure (pure basis)
  let state ← IO.mkRef {basis, pinned, foundation := basis, goalEnvironment := goalEnv : WorkerState}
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
        let some v := (← state.get).last | throw <| IO.userError "no retained verified module"
        let regions ← IO.mkRef #[]
        try writeReply (← inspectTheoremWith v (← IO.ofExcept (fromJson? request)) regions inspector)
        finally for region in (← regions.get).reverse do region.free
      else if let .ok request := message.getObjVal? "query" then
        let some v := (← state.get).last | throw <| IO.userError "no retained verified module"
        let regions ← IO.mkRef #[]
        try writeReply (← queryTheorem v (← IO.ofExcept (fromJson? request)) regions onGoal operatorFoundation)
        finally for region in (← regions.get).reverse do region.free
      else if let .ok request := message.getObjVal? "classifyImports" then
        writeReply (← classifyImports config pinned (← IO.ofExcept (fromJson? request)))
      else if let .ok request := message.getObjVal? "warmImports" then
        state.modify fun s => {s with last := none}
        let _ ← restoreImports config state (← IO.ofExcept (fromJson? request))
        writeReply (response "warmed" [("prefix", toJson (← state.get).prefixEnvs.size)])
      else
        writeReply (← verifyModule config state (← IO.ofExcept (fromJson? message)) policy
          (writeReply (response "running" [])))
    catch e => writeReply (err "incomplete" e.toString)

end Leck
