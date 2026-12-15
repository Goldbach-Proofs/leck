import Leck.Worker
import Leck.Workspace

namespace Leck
open Lean

/-- Run a standalone worker. A policy worker always checks each requested target afresh. -/
unsafe def workerMain (args : List String) (policy : Option Policy := none)
    (onGoal : Option GoalPolicy := none) (modulePolicyId : String := "")
    (inspector : Option TheoremInspector := none) : IO UInt32 := do
  try
    if policy.isSome && modulePolicyId.isEmpty || onGoal.any (fun p => p.id.isEmpty)
        || inspector.any (fun p => p.id.isEmpty) then
      throw <| IO.userError "a host policy requires a stable identifier"
    match args with
    | ["version"] => IO.println Lean.githash
    | ["capabilities"] => IO.println <| (Json.mkObj [
        ("protocol", toJson 1), ("independentKernel", toJson 1), ("theoremQueries", toJson 2), ("pinnedImports", toJson 1),
        ("foundationGoals", toJson 1), ("goalApplications", toJson 1), ("goalLimits", toJson 1),
        ("goalCommand", toJson 1), ("goalEnvSnapshot", toJson 1), ("githash", toJson Lean.githash),
        ("policy", toJson policy.isSome), ("modulePolicyId", toJson (if policy.isSome then some modulePolicyId else none)),
        ("goalPolicy", toJson onGoal.isSome), ("goalPolicyId", toJson (onGoal.map (·.id))),
        ("theoremInspectorId", toJson (inspector.map (·.id)))]).compress
    | "workspace" :: rest => IO.println (← workspace rest.head?).compress
    | ["inspect"] =>
      let req ← decode (← (← IO.getStdin).getLine)
      IO.println (toJson (← inspect req)).compress
    | ["scan-goal-imports"] =>
      let req ← decode (← (← IO.getStdin).getLine)
      IO.println (toJson (← scanGoalImports req)).compress
    | ["parse-header"] =>
      let req ← decode (← (← IO.getStdin).getLine)
      IO.println (← parseGoalHeader req).compress
    | ["target-header"] =>
      let parts ← decode (← (← IO.getStdin).getLine)
      IO.println (toJson (← readInput parts).imports).compress
    | ["goal"] => writeGoal (← decode (← (← IO.getStdin).getLine))
    | ["goal-issue"] =>
      let req ← decode (← (← IO.getStdin).getLine)
      IO.println (← issueGoal req).compress
    | ["goal-warm"] =>
      let req ← decode (← (← IO.getStdin).getLine)
      IO.println (← warmGoalEnv req).compress
    | ["serve"] => serve (policy.getD fun _ => pure (.ok Json.null)) onGoal inspector policy.isSome
    | _ => throw <| IO.userError "expected version, capabilities, workspace, inspect, scan-goal-imports, parse-header, target-header, goal, goal-issue, goal-warm or serve"
    return 0
  catch e =>
    IO.eprintln e
    return 2

end Leck
