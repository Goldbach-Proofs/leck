# Theorems and goals

A theorem query takes one owning module and the fully qualified name of a theorem declared in that module. Use `inspect` for the checked type and transitive axioms. Use `goal` to independently check and freeze a standalone proposition (with optional Lean `import` header) before any proof exists, or add `--expect FILE` / `--goal-id ID` to `match` to check what that theorem proves.

```sh
cd examples/specification
leck inspect +Lab.Proof --theorem Lab.answer --json
leck match Lab/Proof.lean --theorem Lab.answer --expect expected.txt --context +Lab.Spec --json

# Or issue and freeze the proposition first, then match by goal ID:
printf 'import Lab.Spec\n\nLab.IsZero ⟨0⟩\n' > statement.lean
GOAL_ID=$(leck goal statement.lean --json | jq -r '.goal_id')
leck match +Lab.Proof --theorem Lab.answer --goal-id "$GOAL_ID" --json
```

`--expect` and `--goal-id` are mutually exclusive. Both `inspect` and `match` also accept `--prepared MANIFEST` with one target. `--fresh` replays the selected target and preserves compatible dependency records. The source path and the module name select the same owner. [Standalone `leck goal` and `goal-env` snapshots](goal.md)

## Which environment gives a goal its meaning?

| Goal | How to issue it |
| --- | --- |
| A proposition using the pinned standard `Init` definitions | Supply a UTF-8 file with one Lean term, such as `∀ n : Nat, n = n`. |
| A proposition using a project definition | Select a distinct imported specification with `--context +Lab.Spec`. The example goal is `Lab.IsZero ⟨0⟩`. |
| A service-owned foundation such as Mathlib and fixed definitions | Select its immutable roots, directories and content identity in a controller-owned manifest. |
| A specification issued before a submission arrives | Verify the operator's specification module, issue a goal with `module.prepare_goal_in("Lab.Spec", text)` and retain or save the resulting `Goal`. |

For a project context, Leck checks the compiled module and its dependency closure, gives Lean the private snapshots of those files, and uses the import view available to an ordinary consumer of the specification. Split modules use their exported interface. A goal binds the specification module's transitive replay key. To check it, the target must import that exact key. Leck also checks the meaning of referenced kernel declarations and their transitive references in the target's actual view. This covers two imports providing competing declarations with the same name.

During this comparison, the worker can share already mapped foundation files when they form the exact start of the specification's import order with the same visibility. It loads the project declarations separately. Split specifications, interleaved project modules and a wider target foundation fall back to a fresh import. Set `LECK_TRACE_QUERY=1` to see whether the worker shared the import prefix. This optimization requires no cache migration.

Expected propositions can use pattern matching, tactics in proof arguments and local recursive definitions. Leck first elaborates the usual axiom header. If Lean leaves metavariables in that declaration, Leck retries in a fresh command state with a temporary theorem of type `P → True` and proof `fun _ => True.intro`. Lean can lift local recursive definitions in a theorem header. Leck takes the domain `P` and expands its newly generated safe definitions and checked auxiliary proofs. A single or mutually recursive `let rec` can therefore appear in a reference.

The kernel checks that the extracted expression has type `Prop` in the **original** specification environment. The axiom audit follows its actual references. The temporary theorem and its proof are discarded. Matching a submission still requires its own kernel witness.

A public judging service chooses the specification and any syntax extensions used for goal elaboration. The Lean kernel checks the resulting proposition. Native extensions, macros, elaborators and Lake configuration run as code in the environment selected by the operator. In a single local project the user already controls the project and can directly name an imported specification. [Trust and prepared inputs](integration.md)

## Issue several goals under one foundation

Services with deterministic, issuer-controlled syntax can call `session.reuse_goal_environment(threads_per_module)?` once. On startup the worker loads the compiled modules of its explicit foundation for kernel replay. On the first `prepare_goal(text)` cache miss, it initializes syntax extensions from those same in-memory modules. Further misses reuse that environment with a fresh elaborator state for each goal. A portable goal cache hit skips elaboration, so a worker serving only hits can leave the syntax environment uninitialized.

The goal environment contains the configured foundational modules. Verifying a submission does not extend that environment. An invalid goal returns an error and does not replace the retained theorem. If syntax uses external inputs or depends on mutable process state, use `prepare_goal_fresh` to start a clean process. Explicit specification-module contexts use the checked inputs of the selected module. Existing frozen goal IDs and compatible v0.3.1 disk records remain usable.

The batch example accepts `--reuse-goal-environment`. A service can also prepare and save official goals when publishing a specification and share their records across workers.

Native policies and inspectors can borrow the same issuer environment with
`let env ← verified.goalEnvironment`. Use it to elaborate a reference proposition
or render terms in the foundation's notation. The worker loads its extensions on
first use and owns the environment for the lifetime of the session. Each call to
`Leck.prepareGoal env text` starts a fresh elaborator state. The independently
verified target is available through `verified.env`.

### Goal elaboration limits

Lean 4.36 defaults to 200,000 heartbeats per command and a recursion depth of 512.
For a reference that exhausts either limit, set the corresponding option on `match`.

```sh
leck match +Lab.Proof --theorem Lab.answer --expect expected.txt \
  --context +Lab.Spec --goal-max-heartbeats 400000 --goal-max-rec-depth 1024
```

Rust clients can set either limit on a session.

```rust
session.set_goal_limits(leck::GoalLimits {
    max_rec_depth: Some(1024),
    ..Default::default()
})?;
```

These settings apply to fresh, resident and specification-module goal elaboration. Omit a setting for Lean's default. An explicit zero disables that Lean limit. A worker must advertise `goalLimits` to accept overrides. Budget exhaustion gives an incomplete result.

Explicit settings travel in `goal_source.limits` and select a separate goal cache entry, since elaborators and tactics can observe their options. Default settings retain the existing source format and cache keys. A saved goal can be loaded from its exact cached object under any limits. Rebuilding a missing object requires the limits recorded at issuance and the same resulting digest.

## What establishes a match?

```mermaid
flowchart LR
    S["Issuer's spec and proposition"] --> G["Frozen goal"]
    M["Verified target"] --> T["Owned theorem, checked type and axioms"]
    G --> W["Kernel checks theorem as a witness for this goal"]
    T --> W
    W -->|mismatch| N["matches_goal = false"]
    W -->|match| Y["matches_goal = true"]
    Y --> P["Optional named host policy"]
```

Leck constructs a fresh theorem declaration whose type is the supplied proposition and whose value is the selected theorem, applied to its universe parameters. Lean checks it using definitional equality. A one-to-one renaming can change both the names and declaration order of universes. For example, a goal mentioning `Type u` then `Type v` can match a theorem declared with `.{v,u}`. The number of universe parameters must agree.

Leck tries declaration order and first occurrence in the types, then uses kernel equality to prune alternative alignments. Every successful match checks a fully polymorphic kernel witness. Exhausting the 256-step fallback search produces an incomplete result. A goal policy receives the original proposition with its universe parameter list aligned to the theorem.

A goal policy runs after a successful witness. It can veto the operation or attach an application receipt. Its result cannot change the proposition that was checked. For a proof of a refutation, pass the full negated proposition. For a theorem with premises, pass the full implication. The caller decides the relationship between that effective proposition and its original question.

## Reading a theorem receipt

| Field | Contract in schema 2 |
| --- | --- |
| `schema_version`, `outcome` | Theorem reports use version 2. Overall outcome is `verified`, `rejected` or `incomplete`. |
| `module_outcome`, `modules` | Independent module verification outcome and per-module details. A null outcome means no module verdict was obtained. A target module policy, if configured, participates in its module verdict. |
| `module`, `theorem`, `type` | Target owner, selected declaration and printed checked type. Type appears after successful lookup and audit. |
| `axioms` | Sorted transitive axioms reached through the proof and its type, including indirect uses of `sorryAx`. An empty array means the audit completed and found none. |
| `goal_source` | Exact UTF-8 proposition and foundation identity. For a project specification this includes its logical module and transitive replay key. |
| `goal`, `goal_references`, `goal_axioms` | Frozen goal identity, direct declaration/owner pairs and axioms used by the proposition. |
| `matches_goal` | True after a successful witness, false after a definite type mismatch, absent when no comparison completed. |
| `goal_policy`, `policy` | Named goal policy and state. States are `not_configured`, `not_run`, `passed`, `rejected` or `incomplete`. `policy` carries the successful worker's optional payload. |
| `stage`, `code`, `reason` | Machine-readable stage and code, with a human-readable reason when available. |
| `goal_cache_hit`, `audit`, `query_ms`, `timings_ms` | Goal-object reuse, newly visited declarations and audit hits, query intervals and operation timings in milliseconds. `query_ms.audit_lock_wait` counts time acquiring audit publication locks. Each module reports its own cache `lock_wait_ms`. Skipped stages may be absent. |

The following outcomes can occur for the same compiled module.

| Situation | Exit | `module_outcome` | `matches_goal` | `code` |
| --- | ---: | --- | --- | --- |
| Module theorem proves the requested goal | 0 | `verified` | true | `matched` |
| Same theorem, different proposition | 1 | `verified` | false | `goal_mismatch` |
| Matched theorem uses a disallowed axiom | 1 | `verified` | true | `host_policy` |
| Name belongs to an import | 1 | `verified` | absent | `wrong_owner` |
| Issued specification differs from target's import | 2 | `verified` | absent | `context_mismatch` |
| Goal cannot elaborate in the default foundation | 2 | null | absent | `goal_error` |

If an import check is incomplete, `match` and `inspect` stop scheduling new
imports for that query. Running checks finish. The report preserves the
failed import's diagnostic and marks unscheduled modules and the target
as `blocked`. The query exits with code 2. A standalone `verify` continues
checking independent branches.

For `inspect`, success is `inspected` and there is no match field. Missing theorem names and non-theorem declarations yield `unknown_theorem` and `not_a_theorem`. Command-line syntax errors exit 2 and print usage on standard error. A killed process may have no final JSON.

## Applying a proposition operator

A theorem can also be matched against a named proposition operator applied to an issued goal.
For example, given a checked module with a theorem of type `¬ P`:

```rust
let original = session.prepare_goal("P")?; // P is declared in the foundation
let mut module = session.verify_module(&request).expect("verified module");
let report = module.theorem("Example.refutation").check_application(&original, "Not");
assert_eq!(report.matches_goal, Some(true));
```

The operator must be a safe, nonpartial, monomorphic constant of type `Prop → Prop` in the session foundation. The kernel checks the application to the original expression directly, including its universe parameters. The operator and its dependencies must have the same meaning in the theorem's environment. Use `check_application_with_policy` to run a named policy on the matched application. A missing capability or invalid operator produces an incomplete result.

For an applied goal, `goal_application` records `operator`, the frozen `argument` key and its `argument_source`. The effective `goal` is the SHA-256 of the compact UTF-8 JSON array `["leck.goal.application.v1", operator, argument]`. The argument's cache hit is reported in `goal_cache_hit`. Applying the operator creates no second frozen object. An exact match continues to report its `goal_source`.

## Persisting a goal

`leck goal` persists both the frozen goal object in `queries/objects/<sha256>` and its metadata index in `queries/goals/<goal-id>.json`, allowing `leck match --goal-id <ID>` and `Session::load_goal_by_id` to match against it directly without re-elaborating the statement. When a goal was issued against project or community imports, `match --goal-id` verifies that the target imports the exact `.olean` SHA-256 digests recorded at issuance and runs Lean's kernel declaration-equality check (`checkGoalContext`).

In Rust, `Goal::save` writes the authoritative source description and the digest of the kernel object. `Session::load_goal` restores a compatible object from the trusted query store. For foundation-only goals, a missing object can be rebuilt if fresh elaboration reproduces its original digest. For a project-context goal, copy the matching query record and object, or reissue it using the independently verified specification. Changing the foundation or the specification requires new issuance. `prepare_goal_fresh` bypasses the shared source index for trusted foundation syntax that reads external state. [Shared records and objects](artifact-cache.md) · [Standalone `leck goal` reference](goal.md)
