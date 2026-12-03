import Leck

open Lean

def bodyUsesAxiom (env : Kernel.Environment) : IO Bool := do
  let some (.thmInfo info) := env.find? `sharedTheorem | throw <| IO.userError "missing theorem"
  return info.value.getUsedConstantsAsSet.contains `Alternative.assumption

def probe (v : Leck.VerifiedModule) : IO (Except String Json) := do
  return .ok <| Json.mkObj [("usesAxiom", toJson (← bodyUsesAxiom v.env)),
    ("owner", toJson (v.owners.find? `sharedTheorem))]

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["reference"] then
    initSearchPath (← findSysroot)
    let full ← importModules #[{module := `Overlap.Join}] {}
    let owner := (full.getModuleIdxFor? `sharedTheorem).map (fun i => full.header.moduleNames[i.toNat]!)
    IO.println <| (Json.mkObj [("usesAxiom", toJson (← bodyUsesAxiom full.toKernelEnv)),
      ("owner", toJson owner)]).compress
    return 0
  Leck.workerMain args (some probe) (modulePolicyId := "test.provenance/v1")
