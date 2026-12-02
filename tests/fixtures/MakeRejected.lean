import Lean

open Lean

/-- Produce a negative kernel fixture independently of the ordinary source elaborator. -/
def main (args : List String) : IO Unit := do
  let [input, output] := args | throw <| IO.userError "expected input and output files"
  let (data, _) ← readModuleData input
  let bad := data.constants.map fun c =>
    match c with
    | .thmInfo t => if t.name == `Diamond.independent then .thmInfo {t with value := mkNatLit 0} else c
    | other => other
  unless bad != data.constants do throw <| IO.userError "fixture theorem missing"
  saveModuleData output `Diamond.Independent {data with constants := bad}
