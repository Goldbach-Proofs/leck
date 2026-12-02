import Lean

open Lean System

/-- Change an import-all fixture to an ordinary import. Its proof needs the hidden definition. -/
def main (args : List String) : IO Unit := do
  let [source, dest] := args | throw <| IO.userError "expected source and destination"
  let files (p : FilePath) := #[p, OLeanLevel.server.adjustFileName p, OLeanLevel.private.adjustFileName p]
  let original ← readModuleDataParts (files source)
  let changed := (files dest).zip (original.map fun (d, _) =>
    {d with imports := d.imports.map fun i => if i.module == `Split.Base then {i with importAll := false} else i})
  saveModuleDataParts `Split.All changed
