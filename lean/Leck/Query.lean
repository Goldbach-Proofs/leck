import Leck.Audit
import Leck.Goal
import Leck.Views

namespace Leck
open Lean System

structure VerifiedModule where
  name : Name
  env : Kernel.Environment
  input : ModuleData
  dependencies : Array Dependency
  owners : NameMap Name
  /-- The host-selected authority before adding any submission dependencies. -/
  foundation : Environment
  /-- Borrow the issuer's immutable foundation with syntax extensions. The worker owns its
      regions. Each elaboration starts in a fresh command state. -/
  goalEnvironment : IO Environment := throw (IO.userError "goal environment unavailable")
  /-- A flat import union in which every occurrence of a declaration has identical content. -/
  uniformImports : Bool

/-- A policy may refuse or annotate a successful witness for the caller's explicit goal.
    The goal's universe parameters correspond positionally to the theorem's level parameters. -/
structure GoalPolicy where
  id : String
  check : VerifiedModule → TheoremVal → Goal → Array Name → Json → IO (Except String Json)

/-- Read a verified theorem in relation to a caller-issued reference. Returns data, not a witness. -/
structure TheoremInspector where
  id : String
  inspect : VerifiedModule → TheoremVal → Goal → Json → IO (Except String Json)

structure InspectionRequest where
  theoremName : String
  reference : FilePath
  context : Option GoalContext := none
  input : Json := Json.null
  deriving FromJson

structure AuditFiles where
  input : Option FilePath := none
  output : FilePath
  deriving FromJson

structure TheoremRequest where
  theoremName : String
  goal : Option FilePath := none
  goalOperator : Option String := none
  policyInput : Json := Json.null
  context : Option GoalContext := none
  importsCache : AuditFiles
  targetCache : AuditFiles
  shared : Array (String × AuditFiles) := #[]
  deriving FromJson

private abbrev Entries := Array (Name × Array Name)

private unsafe def mapObject {α : Type} [Nonempty α] (regions : IO.Ref (Array CompactedRegion))
    (path : FilePath) : IO α := do
  let (value, region) ← CompactedRegion.read (α := α) path #[]
  regions.modify (·.push region)
  return value

private unsafe def readFacts (regions : IO.Ref (Array CompactedRegion)) (source : Option FilePath) : IO AxiomTable := do
  let some p := source | return {}
  let items : Entries ← mapObject regions p
  return Std.HashMap.ofList items.toList

private unsafe def saveFacts (p : FilePath) (table : AxiomTable) : IO Unit := do
  let entries : Entries := table.toArray
  discard <| CompactedRegion.save p `Leck.audit entries #[] none

private def printType (env : Kernel.Environment) (type : Expr) : IO String := do
  let ctx : Core.Context := {fileName := "<verified theorem>", fileMap := default}
  let (fmt, _) ← ((Meta.ppExpr type).run' {} {}).toIO ctx {env := .ofKernelEnv env}
  return toString fmt

private def result (state code : String) (fields : List (String × Json)) : Json :=
  Json.mkObj <| [("state", toJson state), ("code", toJson code)] ++ fields

private def ownedTheorem (v : VerifiedModule) (n : Name) : Except Json TheoremVal := do
  let some raw := v.input.constants.find? (·.name == n)
    | throw <| result "rejected" (if (v.env.find? n).isSome then "wrong_owner" else "unknown_theorem") []
  unless raw matches .thmInfo _ do throw <| result "rejected" "not_a_theorem" []
  unless v.owners.find? n == some v.name do throw <| result "rejected" "wrong_owner" []
  let some (.thmInfo thm) := v.env.find? n | throw <| result "incomplete" "missing_checked_theorem" []
  return thm

unsafe def inspectTheoremWith (v : VerifiedModule) (req : InspectionRequest)
    (regions : IO.Ref (Array CompactedRegion)) (inspector : Option TheoremInspector)
    (contextBasis : Option (Environment × ImportState) := none) : IO Json := do
  let some hook := inspector | return result "incomplete" "inspector_unavailable" []
  let thm ← match ownedTheorem v req.theoremName.toName with
    | .ok thm => pure thm
    | .error err => return err
  let reference : Goal ← mapObject regions req.reference
  if let some ctx := req.context then
    if let some reason ← checkGoalContext ctx reference v.env contextBasis then
      return result "incomplete" "context_mismatch" [("reason", toJson reason)]
  match ← hook.inspect v thm reference req.input with
  | .ok value => return result "inspected" "inspected" [("value", value)]
  | .error why => return result "rejected" "host_inspection" [("reason", toJson why)]

unsafe def queryTheorem (v : VerifiedModule) (req : TheoremRequest)
    (regions : IO.Ref (Array CompactedRegion))
    (policy : Option GoalPolicy := none) (operatorFoundation : IO Environment := pure v.foundation)
    (extendMatchEnv : Array Name → IO Kernel.Environment := fun _ => pure v.env)
    (contextBasis : Option (Environment × ImportState) := none) : IO Json := do
  let n := req.theoremName.toName
  let thm ← match ownedTheorem v n with
    | .ok thm => pure thm
    | .error err => return err
  let start ← IO.monoMsNow
  let trace := (← IO.getEnv "LECK_TRACE_QUERY") == some "1"
  let mark (phase : String) : IO Unit := if trace then IO.eprintln s!"leck: {phase}" else pure ()
  let previous ← readFacts regions req.importsCache.input
  let localFacts ← readFacts regions req.targetCache.input
  let mut known := previous
  for (k, val) in localFacts do known := known.insert k val
  let mut packs : Std.HashMap Name AxiomTable := {}
  if v.uniformImports && !known.contains n then
    for (owner, files) in req.shared do
      if files.input.isSome then
        let pack ← readFacts regions files.input
        packs := packs.insert (if owner.isEmpty then .anonymous else owner.toName) pack
        for (key, val) in pack do known := known.insert key val
  mark "auditing checked declarations"
  let (axs, state) ← match auditNewDeclarations v.env n known with
    | .ok pair => pure pair
    | .error why => return result "incomplete" "incomplete_axiom_audit" [("reason", toJson why)]
  mark s!"audit complete ({state.visited} declarations visited)"
  -- Keep foundation entry points and project facts, without serializing the entire mathlib map.
  let mut boundaries : NameSet := {}
  let mut own := localFacts.insert n axs
  let mut imported := previous
  if state.visited > 0 then
    for (key, facts) in state.facts do
      if v.owners.contains key then
        if v.owners.find? key == some v.name then own := own.insert key facts
        else imported := imported.insert key facts
        if let some info := v.env.find? key then
          for dep in info.getUsedConstantsAsSet do
            unless v.owners.contains dep do boundaries := boundaries.insert dep
    for k in boundaries do
      -- An entry point reached by a new declaration may already be in a shared pack.
      if let some facts := state.facts[k]? <|> state.seed[k]? then
        imported := imported.insert k facts
  let writeImports : Bool := imported.size > previous.size
  let writeTarget : Bool := own.size > localFacts.size
  mark s!"writing audit summaries ({imported.size} import facts, {own.size} target facts)"
  if writeImports then saveFacts req.importsCache.output imported
  if writeTarget then saveFacts req.targetCache.output own
  let mut changed : NameSet := {}
  if v.uniformImports && !req.shared.isEmpty && state.visited > 0 then
    for table in #[imported, own] do
      for (key, facts) in table do
        let owner := (v.owners.find? key).getD Name.anonymous
        let pack := packs.getD owner {}
        unless pack.contains key do
          packs := packs.insert owner (pack.insert key facts)
          changed := changed.insert owner
    for (owner, files) in req.shared do
      let origin := if owner.isEmpty then .anonymous else owner.toName
      if changed.contains origin then saveFacts files.output (packs.getD origin {})
  mark "formatting checked type"
  let fields := [("type", toJson (← printType v.env thm.type)), ("axioms", toJson axs),
    ("visited", toJson state.visited), ("hits", toJson state.hits),
    ("cached", toJson state.used.toList.length),
    ("sharedHits", toJson (state.used.toList.filter fun k => !previous.contains k && !localFacts.contains k).length),
    ("auditMs", toJson ((← IO.monoMsNow) - start)),
    ("writeImports", toJson writeImports), ("writeTarget", toJson writeTarget)]
  let some path := req.goal | return result "verified" "inspected" fields
  let expected : Goal ← mapObject regions path
  if let some ctx := req.context then
    if let some reason ← checkGoalContext ctx expected v.env contextBasis then
      return result "incomplete" "context_mismatch" (("reason", toJson reason) :: fields)
  let mut matchEnv := v.env
  let mut missingMods : Array Name := #[]
  for (c, m) in expected.references do
    if (matchEnv.find? c).isNone then
      missingMods := missingMods.push m
  if let some op := req.goalOperator then
    let opName := op.toName
    if (matchEnv.find? opName).isNone then
      let fEnv ← operatorFoundation
      if let some idx := fEnv.getModuleIdxFor? opName then
        missingMods := missingMods.push fEnv.header.moduleNames[idx.toNat]!
  if !missingMods.isEmpty then
    matchEnv ← extendMatchEnv missingMods
  let (expected, fields) ← match req.goalOperator with
    | none => pure (expected, fields)
    | some op =>
      match applyGoalOperator (← operatorFoundation) matchEnv expected op with
      | .ok applied => pure (applied, ("goalOperator", toJson op) :: fields)
      | .error why => return result "incomplete" "invalid_goal_operator" (("reason", toJson why) :: fields)
  let fields := [("goalReferences", toJson expected.references), ("goalAxioms", toJson expected.axioms)] ++ fields
  let witnessStart ← IO.monoMsNow
  mark "checking kernel witness"
  let aligned ← match matchGoal? matchEnv thm expected with
    | .ok goal => pure goal
    | .error e => return result "incomplete" "kernel_error" (("reason", toJson (← (e.toMessageData {}).toString)) :: fields)
  let fields := [("matchesGoal", toJson aligned.isSome), ("witnessMs", toJson ((← IO.monoMsNow) - witnessStart))] ++ fields
  let some expected := aligned | return result "rejected" "goal_mismatch" fields
  let some host := policy | return result "verified" "matched" fields
  let policyStart ← IO.monoMsNow
  mark "checking host policy"
  let decision ← try host.check v thm expected axs req.policyInput
    catch e => return result "incomplete" "policy_error" (("reason", toJson e.toString) :: fields)
  let fields := ("policyMs", toJson ((← IO.monoMsNow) - policyStart)) :: fields
  match decision with
  | .ok receipt => return result "verified" "matched" (("policy", receipt) :: fields)
  | .error why => return result "rejected" "host_policy" (("reason", toJson why) :: fields)

end Leck
