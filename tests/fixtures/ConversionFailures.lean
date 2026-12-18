import Lean

open Lean

-- Keep the original proofs. Change one theorem's type in each test copy
-- so an unrelated rejection cannot mask a missed comparison.
def main (args : List String) : IO Unit := do
  let input :: output :: cases := args | throw <| IO.userError "expected input and output directory"
  let (data, _) ← readModuleData input
  for exampleName in cases do
    let name := Name.mkSimple exampleName
    let mismatch := Name.mkSimple (exampleName ++ "Mismatch")
    let some (.defnInfo alt) := data.constants.find? (·.name == mismatch)
      | throw <| IO.userError s!"missing type for {name}"
    let constants := data.constants.map fun c =>
      match c with
      | .thmInfo t => if t.name == name then .thmInfo { t with type := alt.value } else c
      | other => other
    unless constants != data.constants do throw <| IO.userError s!"missing theorem {name}"
    saveModuleData (System.FilePath.mk output / (exampleName ++ ".olean"))
      `Diamond.LocalDefs { data with constants }
