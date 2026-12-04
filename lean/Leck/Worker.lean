import Leck.Query

namespace Leck
open Lean System

structure WorkerConfig where
  sysroot : FilePath
  basePath : Array FilePath
  foundation : Array String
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

unsafe def verifyModule (config : WorkerConfig) (state : IO.Ref WorkerState)
    (req : CheckRequest) (policy : Policy := fun _ => pure (.ok Json.null))
    (onReplay : IO Unit := pure ()) : IO Json := do
  state.modify fun s => {s with last := none}
  let prepared ← restoreImports config state ⟨req.external, req.deps⟩
  let st ← state.get
  let mut env := prepared.env
  let mut owners := prepared.owners
  let conflict := prepared.conflict
  let data ← readInput req.parts
  unless data.imports == req.imports do
    throw <| IO.userError s!"compiled imports changed for {req.name} during resolution"
  if req.parts.size > 1 || conflict.isSome then
    try env ← importView req.imports req.deps (req.parts.size > 1) st.basis.toKernelEnv (← state.get).loaded conflict.isSome onReplay
    catch e => return workerError e
    let imported := req.deps.foldl (fun s d => s.insert d.name.toName) ({} : NameSet)
    owners := owners.foldl (init := {}) fun table n original =>
      if (env.find? n).isNone then table else
        let owner := (env.const2ModIdx[n]?.bind (fun i => env.header.moduleNames[i.toNat]?)).getD original
        if imported.contains owner then table.insert n owner else table
  let checked ← if let some cached := req.cached then do
    let (delta, _) ← CompactedRegion.read (α := Array ConstantInfo) cached #[]
    pure ⟨← restore env delta, delta, #[]⟩
  else do
    onReplay
    try replay env data.constants req.threads catch e => return workerError e
  try validateExports req.parts checked.env
  catch e => return workerError e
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
  if req.cached.isNone then
    discard <| CompactedRegion.save req.output (req.name.toName.str "_leck") checked.delta #[] none
  return response (if req.cached.isSome then "reused" else "replayed") ([("policy", verdict), ("spans", toJson checked.spans),
    ("declarations", toJson checked.delta.size)] ++ (if req.retain then [("extraRoots", toJson st.roots)] else []) ++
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

private unsafe def issuerEnvironment (config : WorkerConfig) (slot : IO.Ref (Option Environment))
    (loadExts : Bool := true) :
    IO Environment := do
  if let some env ← slot.get then return env
  let original ← searchPathRef.get
  try
    searchPathRef.set (libDir config.sysroot :: config.basePath.toList)
    if loadExts then enableInitializersExecution
    let env ← goalEnvironment config.foundation loadExts
    slot.set (some env)
    return env
  finally searchPathRef.set original

/-- Entry point for a trusted host worker. Use a fresh target when a policy must run on each request. -/
unsafe def serve (policy : Policy := fun _ => pure (.ok Json.null))
    (onGoal : Option GoalPolicy := none) (inspector : Option TheoremInspector := none) : IO Unit := do
  let input ← IO.getStdin
  let config : WorkerConfig ← decode (← input.getLine)
  let basis ← trustedEnvironment config.sysroot config.basePath config.foundation
  let pinned := basis.header.moduleNames.foldl (fun s n => s.insert n) ({} : NameSet)
  let goalEnv := issuerEnvironment config (← IO.mkRef none)
  -- With no explicit baseline, goal issuance uses Init while module replay starts empty.
  let defaultOperatorSlot ← IO.mkRef none
  let operatorFoundation : IO Environment := if config.foundation.isEmpty then
    issuerEnvironment config defaultOperatorSlot false else pure basis
  let state ← IO.mkRef {basis, pinned, foundation := basis, goalEnvironment := goalEnv : WorkerState}
  writeReply (response "ready" [("githash", toJson Lean.githash), ("pinnedImports", toJson 1)])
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
            try pure (.ok (← prepareGoal env goal.text)) catch e => pure (.error e)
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
