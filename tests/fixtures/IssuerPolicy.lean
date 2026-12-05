import Leck

open Lean

private unsafe def checkIssuer (v : Leck.VerifiedModule) (thm : TheoremVal) (expected : Leck.Goal)
    (_ : Array Name) (_ : Json) : IO (Except String Json) := do
  let issuer ← v.goalEnvironment
  if (issuer.find? thm.name).isSome then return .error "target leaked into issuer"
  unless expected.levels.isEmpty do
    let instantiated := expected.type.instantiateLevelParams expected.levels (thm.levelParams.map mkLevelParam)
    match Kernel.isDefEq (.ofKernelEnv v.env) {} instantiated thm.type with
    | .ok true => return .ok (toJson (expected.levels.map Name.toString))
    | _ => return .error "policy received misaligned universe parameters"
  let reference ← Leck.prepareGoal issuer "True"
  if reference.type != expected.type then return .error "unexpected issued proposition"
  return .ok (toJson true)

unsafe def main (args : List String) : IO UInt32 :=
  Leck.workerMain args none (some ⟨"test.issuer/v1", checkIssuer⟩)
