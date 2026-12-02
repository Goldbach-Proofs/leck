import Leck
import GoldRef

open Lean ResearchChecker

/-- Run the pinned platform's policy against the already checked kernel environment. -/
unsafe def judge (v : Leck.VerifiedModule) : IO (Except String Json) := do
  let some kind ← IO.getEnv "FIXTURE_KIND" | throw <| IO.userError "missing fixture kind"
  let some stmtFile ← IO.getEnv "FIXTURE_STATEMENT" | throw <| IO.userError "missing fixture statement"
  unless ["check", "refute", "reduce"].contains kind do throw <| IO.userError "invalid fixture kind"
  let previous ← searchPathRef.get
  try
    let ctx ← match ← loadStmtContext with
      | .ok ctx => pure ctx
      | .error (_, lines) => throw <| IO.userError ("\n".intercalate lines.toList)
    let names := (v.dependencies.map (·.name.toName)).push v.name
    for m in names do
      unless isProject m && !isDefs m && !ctx.stmtModules.contains m do
        return .error s!"not an outside proof module: {m}"
      let (data, region) ← readModuleData (← findOLean m)
      let problem := data.constants.findSome? fun c =>
        if reserved.isPrefixOf c.name then some "reserved-name"
        else if let some original := ctx.libEnv.find? c.name then
          if ResearchChecker.sameTheorem c original then none else some "redeclares"
        else none
      region.free
      if let some reason := problem then return .error reason
    let mut extras := none
    if kind == "reduce" then
      let others := v.input.constants.filter (·.name != v.name)
      if others.any (fun c => v.name.isPrefixOf c.name) then
        let imported ← importModules #[{module := v.name}] {} (loadExts := false)
        extras := some <| others.filterMap fun c => if generatedFor imported v.name c then none else some c.name
        imported.freeRegions
      else
        extras := some (others.map (·.name))
    -- The original policy accepts a replay base. An empty declaration map makes its first
    -- step a no-op. Its theorem, axiom, statement, reduction and witness checks run unchanged.
    let (code, lines) ← verifyLoaded ctx v.name (← IO.FS.readFile stmtFile) kind names
      ctx.defsModules {} extras (some v.env)
    if code == 0 then return .ok (toJson lines)
    if code == 1 then return .error ("\n".intercalate lines.toList)
    throw <| IO.userError ("\n".intercalate lines.toList)
  finally searchPathRef.set previous

unsafe def main (args : List String) : IO UInt32 := Leck.workerMain args (some judge)
