import Leck.Audit

open Lean Leck

namespace AuditTest

axiom premise : True
theorem fresh : True := premise
theorem another : True := fresh
theorem other : True := fresh
theorem diamond : True ∧ True := ⟨another, other⟩

-- The query path consumes only differences. The public API still returns all facts.
private def check (env : Kernel.Environment) : Except String Unit := do
  let (_, cold) ← auditDeclaration env ``premise
  let mut seed := cold.facts
  for i in [:4096] do
    seed := seed.insert (.num `Unused i) #[]
  let (axs, delta) ← auditNewDeclarations env ``fresh seed
  unless axs == #[``premise] && delta.facts.size == 1 && delta.facts[``fresh]? == some axs do
    throw "the delta must contain only the newly audited declaration"
  unless delta.visited == 1 && delta.hits == 2 && delta.used.contains ``premise &&
      delta.used.contains ``True && delta.used.toList.length == 2 do
    throw "wrong seed usage for the type and proof"
  let (same, full) ← auditDeclaration env ``fresh seed
  unless same == axs && full.facts.size == seed.size + 1 && full.facts[``fresh]? == some axs do
    throw "the complete audit lost facts"
  for (key, summary) in seed do
    unless full.facts[key]? == some summary do throw "changed seed entry"
  let (_, warm) ← auditNewDeclarations env ``fresh full.facts
  unless warm.visited == 0 && warm.hits == 1 && warm.facts.isEmpty && warm.used.contains ``fresh do
    throw "a cached root must not produce any new entries"
  let (again, chain) ← auditNewDeclarations env ``another seed
  unless again == axs && chain.visited == 2 && chain.facts.size == 2 &&
      chain.hits == 3 && chain.used.toList.length == 2 do
    throw "shared seed hits must count uses and distinct keys separately"

  -- The second branch hits fresh, which was completed by the first branch.
  let (_, pair) ← auditDeclaration env ``And.intro seed
  let (both, branches) ← auditNewDeclarations env ``diamond pair.facts
  unless both == axs && branches.visited == 4 && branches.facts.size == 4 &&
      branches.hits == 8 && branches.used.toList.length == 4 && !branches.used.contains ``fresh do
    throw s!"unexpected diamond counts {branches.visited}, {branches.hits}, {branches.used.toList}"

run_meta do
  match check (← getEnv).toKernelEnv with
  | .ok _ => pure ()
  | .error err => throwError "{err}"

end AuditTest
