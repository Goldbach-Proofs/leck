import Leck.Views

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
  deriving FromJson

/-- An in-process consumer may inspect the target and the already checked environment.
    The input declarations are provided for provenance, while lookups use the kernel result. -/
structure VerifiedModule where
  name : Name
  env : Kernel.Environment
  input : ModuleData
  dependencies : Array Dependency
  owners : NameMap Name

abbrev Policy := VerifiedModule → IO (Except String Json)

structure WorkerState where
  roots : Array String := #[]
  basis : Environment
  pinned : NameSet
  prefixEnvs : Array (Dependency × Kernel.Environment × NameMap Name) := #[]
  loaded : Std.HashMap FilePath (Array ConstantInfo × CompactedRegion) := {}

private def response (state : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("state", toJson state) :: fields)

private def err (state message : String) : Json :=
  response state [("reason", toJson message)]

private def replayError (e : IO.Error) : Json :=
  match e with
  | .userError message =>
    let text := message.toLower
    let resource := (text.splitOn "\n").any fun line =>
      ["out of memory", "stack overflow", "maximum number of heartbeats", "interrupted"].any
        (fun (marker : String) => line.trimAsciiStart.toString.startsWith marker)
    if resource then
      err "incomplete" message
    else err "rejected" message
  | _ => err "incomplete" e.toString

unsafe def verifyModule (config : WorkerConfig) (state : IO.Ref WorkerState)
    (req : CheckRequest) (policy : Policy := fun _ => pure (.ok Json.null))
    (onReplay : IO Unit := pure ()) : IO Json := do
  let st ← state.get
  let roots := (req.external.filter (fun s => !st.pinned.contains s.toName)).qsort (· < ·)
  if roots != st.roots then
    let basis ← trustedEnvironment config.sysroot config.basePath (config.foundation ++ roots)
    state.set {st with roots, basis, prefixEnvs := #[]}
  let st ← state.get
  let mut common := 0
  while common < min st.prefixEnvs.size req.deps.size do
    let some (prev, _, _) := st.prefixEnvs[common]? | break
    let next := req.deps[common]!
    if prev.object != next.object || prev.name != next.name then break
    common := common + 1
  let mut history := st.prefixEnvs.extract 0 common
  let mut conflict : Option String := none
  let mut env := history.back?.map (·.2.1) |>.getD st.basis.toKernelEnv
  let mut owners := history.back?.map (·.2.2) |>.getD {}
  for dep in req.deps.extract common req.deps.size do
    let cached ← match (← state.get).loaded[dep.object]? with
      | some a => pure a
      | none => do
        let a ← CompactedRegion.read (α := Array ConstantInfo) dep.object #[]
        state.modify fun s => {s with loaded := s.loaded.insert dep.object a}
        pure a
    if conflict.isNone then
      try env ← restore env cached.1
      catch e => conflict := some e.toString
    for c in cached.1 do
      if !owners.contains c.name then owners := owners.insert c.name dep.name.toName
    if conflict.isNone then history := history.push (dep, env, owners)
  state.modify fun s => {s with prefixEnvs := history}
  let data ← readInput req.parts
  unless data.imports == req.imports do
    throw <| IO.userError s!"compiled imports changed for {req.name} during resolution"
  if req.parts.size > 1 || conflict.isSome then
    try env ← importView req.imports req.deps (req.parts.size > 1) st.basis.toKernelEnv (← state.get).loaded conflict.isSome onReplay
    catch e => return replayError e
    let imported := req.deps.foldl (fun s d => s.insert d.name.toName) ({} : NameSet)
    owners := owners.foldl (init := {}) fun table n original =>
      if (env.find? n).isNone then table else
        let owner := (env.const2ModIdx[n]?.bind (fun i => env.header.moduleNames[i.toNat]?)).getD original
        if imported.contains owner then table.insert n owner else table
  onReplay
  let checked ← try replay env data.constants req.threads catch e =>
    return replayError e
  try validateExports req.parts checked.env
  catch e => return replayError e
  let mut verdict := Json.null
  if req.target then
    for c in checked.delta do owners := owners.insert c.name req.name.toName
    let evaluated ← policy ⟨req.name.toName, checked.env, data, req.deps, owners⟩
    match evaluated with
    | .ok report => verdict := report
    | .error reason => return err "rejected" reason
  discard <| CompactedRegion.save req.output (req.name.toName.str "_leck") checked.delta #[] none
  return response "replayed" ([("policy", verdict), ("spans", toJson checked.spans),
    ("declarations", toJson checked.delta.size)] ++
    (conflict.map (fun msg => [("reason", toJson s!"rechecked import closure: {msg}")])).getD [])

def decode [FromJson α] (line : String) : IO α :=
  IO.ofExcept (Json.parse line >>= fromJson?)

private def writeReply (j : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn j.compress
  out.flush

/-- Entry point for a trusted host worker. Use a fresh target when a policy must run on each request. -/
unsafe def serve (policy : Policy := fun _ => pure (.ok Json.null)) : IO Unit := do
  let input ← IO.getStdin
  let config : WorkerConfig ← decode (← input.getLine)
  let basis ← trustedEnvironment config.sysroot config.basePath config.foundation
  let pinned := basis.header.moduleNames.foldl (fun s n => s.insert n) ({} : NameSet)
  let state ← IO.mkRef {basis, pinned : WorkerState}
  writeReply (response "ready" [("githash", toJson Lean.githash)])
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    try writeReply (← verifyModule config state (← decode line) policy (writeReply (response "running" [])))
    catch e => writeReply (err "incomplete" e.toString)

end Leck
