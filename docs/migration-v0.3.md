# Upgrading to v0.3.0

v0.3.0 pairs the Rust driver with a Lean 4.36.0 worker implementing theorem-query protocol 2. Install both release executables together, including on any machine that consumes shared records. Rebuild custom theorem workers against the same tag. A v0.2.0 theorem worker cannot establish the new strict match contract.

## CLI and receipts

| v0.2.0 caller | v0.3.0 caller |
| --- | --- |
| `leck +Library.Main` or `leck --jobs 4` | `leck verify +Library.Main` or `leck verify --jobs 4` |
| `leck inspect` or `leck match` with an omitted input | Supply one owning module, source file, or a prepared manifest naming exactly one target. |
| A custom callback returns a different goal | Construct the effective proposition in the caller and pass it with `--expect` or `theorem.check(&goal)`. |
| Infer module failure from the top-level query outcome | Read `outcome` for the operation, `module_outcome` for module verification, `matches_goal` for the witness, and `goal_policy` for admission. |
| A service uses one goal for a whole batch | Use one JSON Lines row per operation or one SDK call per request. Each may have its own goal, theorem, context and policy input. |

A theorem of `¬ P` matches a file containing `¬ P`. A theorem of `A → B → P` matches that whole implication. If a service receives the business question `P`, its adapter owns that translation and should keep both the original statement's identity and the effective frozen goal ID in its receipt. Previously recorded v0.2.0 policy receipts retain their historical meaning. A v0.3.0 witness claim requires a schema-2 theorem report. [Report fields and examples](theorems-and-goals.md)

## Rust and Lean callers

For a one-shot caller, `verify`, `query_theorem` and `Session::open(&request)` still work. New services can select an authority through `Session::new(SessionConfig::new(project, store))` and issue a goal before they receive compiled inputs. In Rust, `TheoremReport::outcome`, `reason`, `timings_ms` and `exit_code()` describe the whole operation. The `verification` field retains the underlying module report. Read an issued goal through `goal.key()`, `goal.source()` and `goal.cache_hit()`. Its identity and issuance metadata are immutable.

A Lean `GoalPolicy` now supplies a stable `id` and a `check` callback returning `Except String Json`. Return a rejection reason or a receipt after the witness has succeeded. Per-request input arrives as JSON. A custom module worker supplies its identity with `modulePolicyId`. Configure the corresponding trusted worker on both the session and requests. [Embedding guide and compilable examples](integration.md)

## Reusing an existing store

Keep the existing artifact directory. v0.3.0 preserves the module record format, replay keys and audit keys. Foundation-only goals preserve their previous input identity. A project-context goal has a new key that also binds its checked specification. Scoping a goal to a new revision of that specification issues another goal. Moving a workspace or adjusting worker concurrency does not change a compatible module key.

Keep `records/` with their referenced `objects/` when transferring a store. To reuse persisted goal and audit records, include their corresponding entries under `queries/`. A pinned in-process import handle is recreated by the new process. An upgrade needs no cache conversion or prewarming step for compatible on-disk data. [Cache layout and recovery](artifact-cache.md) · [Import snapshots](pinned-imports.md)
