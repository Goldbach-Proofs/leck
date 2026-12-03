import Leck

open Lean

/-- The operator selects the allowed axiom names separately for each request. -/
private def allowlist (_ : Leck.VerifiedModule) (_ : TheoremVal) (_ : Leck.Goal)
    (axioms : Array Name) (input : Json) : IO (Except String Json) := do
  let allowed ← IO.ofExcept (input.getObjValAs? (Array String) "allow")
  let extra := axioms.filter fun n => !allowed.contains n.toString
  if !extra.isEmpty then return .error s!"unapproved axioms: {extra.toList}"
  return .ok (Json.mkObj [("allowed", toJson allowed)])

/-- A small structural query for chains of True/False implications with a supplied conclusion. -/
private def premiseNames (e reference : Expr) : Except String (List String) := do
  if e == reference then return []
  match e with
  | .forallE _ (.const n []) tail _ =>
    unless n == ``True || n == ``False do throw "expected a True or False premise"
    return n.toString :: (← premiseNames tail reference)
  | _ => throw "the conclusion differs from the supplied reference"

private def inspectPremises (_ : Leck.VerifiedModule) (thm : TheoremVal) (reference : Leck.Goal)
    (_ : Json) : IO (Except String Json) :=
  pure ((premiseNames thm.type reference.type).map toJson)

unsafe def main (args : List String) : IO UInt32 :=
  Leck.workerMain args none (some ⟨"example.axiom-allowlist/v1", allowlist⟩)
    (inspector := some ⟨"example.propositional-premises/v1", inspectPremises⟩)
