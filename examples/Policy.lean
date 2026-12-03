import Leck

open Lean

/-- The host provides the declaration name and a trusted proposition from its request. -/
def goalPolicy (verified : Leck.VerifiedModule) : IO (Except String Json) := do
  let some theoremName ← IO.getEnv "EXAMPLE_THEOREM"
    | throw <| IO.userError "set EXAMPLE_THEOREM"
  let some expected ← IO.getEnv "EXAMPLE_GOAL"
    | throw <| IO.userError "set EXAMPLE_GOAL"
  let name := theoremName.toName
  unless verified.input.constants.any (fun c => c.name == name && c matches .thmInfo _) do
    return .error s!"target does not declare theorem {name}"
  unless verified.owners.find? name == some verified.name do
    return .error s!"{name} belongs to an import"
  let witness := Declaration.thmDecl {
    name := `LeckExample.witness, levelParams := [], type := mkConst expected.toName,
    value := mkConst name }
  match verified.env.addDeclCore 0 0 witness (cancelTk? := none) with
  | .ok _ => return .ok (Json.mkObj [("theorem", toJson name), ("goal", toJson expected)])
  | .error _ => return .error s!"{name} does not prove {expected}"

unsafe def main (args : List String) : IO UInt32 := Leck.workerMain args (some goalPolicy) (modulePolicyId := "example.module/v1")
