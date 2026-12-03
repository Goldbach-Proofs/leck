import Leck

open Lean

private unsafe def checkIssuer (v : Leck.VerifiedModule) (thm : TheoremVal) (expected : Leck.Goal)
    (_ : Array Name) (_ : Json) : IO (Except String Json) := do
  let issuer ← v.goalEnvironment
  if (issuer.find? thm.name).isSome then return .error "target leaked into issuer"
  let reference ← Leck.prepareGoal issuer "True"
  if reference.type != expected.type then return .error "unexpected issued proposition"
  return .ok (toJson true)

unsafe def main (args : List String) : IO UInt32 :=
  Leck.workerMain args none (some ⟨"test.issuer/v1", checkIssuer⟩)
