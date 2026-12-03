import Leck

open Lean

/-- The operator selects the allowed axiom names separately for each request. -/
private def allowlist (_ : Leck.VerifiedModule) (_ : TheoremVal) (_ : Leck.Goal)
    (axioms : Array Name) (input : Json) : IO (Except String Json) := do
  let allowed ← IO.ofExcept (input.getObjValAs? (Array String) "allow")
  let extra := axioms.filter fun n => !allowed.contains n.toString
  if !extra.isEmpty then return .error s!"unapproved axioms: {extra.toList}"
  return .ok (Json.mkObj [("allowed", toJson allowed)])

unsafe def main (args : List String) : IO UInt32 :=
  Leck.workerMain args none (some ⟨"example.axiom-allowlist/v1", allowlist⟩)
