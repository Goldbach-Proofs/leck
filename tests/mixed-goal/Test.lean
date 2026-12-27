import Leck.Goal

open Lean Leck

/- Compile the two fixtures first. A regular .olean may depend on all three
   parts of a Lean module. Loading that closure must not weaken comparison. -/
unsafe def main : IO Unit := do
  let base ← importModules #[{module := `Init}] {}
  let actual ← importModules #[{module := `Ordinary}] {}
  let split := (("Split", #["Split.olean", "Split.olean.server", "Split.olean.private"]) : String × Array System.FilePath)
  let ordinary := (("Ordinary", #["Ordinary.olean"]) : String × Array System.FilePath)
  let mixed : GoalContext := { root := "Ordinary", modules := #[split, ordinary] }
  let goal : Goal := { levels := [], type := mkConst `True, references := #[(`ordinaryValue, `Ordinary)], axioms := #[] }
  if let some err ← checkGoalContext mixed goal actual.toKernelEnv then
    throw <| IO.userError err
  if (← checkGoalContext mixed goal base.toKernelEnv).isNone then
    throw <| IO.userError "missing reference was accepted"
  let splitGoal := { goal with references := #[(`splitValue, `Split)] }
  if let some err ← checkGoalContext { root := "Split", modules := #[split] } splitGoal actual.toKernelEnv then
    throw <| IO.userError err
  if let some err ← checkGoalContext { root := "Ordinary", modules := #[ordinary] } goal actual.toKernelEnv then
    throw <| IO.userError err
  IO.println "Mixed, split, ordinary and missing-reference checks passed."
