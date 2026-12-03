# Theorems and goals

A module can contain several valid theorems. A caller with a particular proposition to establish supplies the target module, its own theorem's fully qualified name and a file containing that proposition.

```sh
leck inspect +Submission --theorem Submission.answer --json
leck match +Submission --theorem Submission.answer --expect target.txt --fresh --json
```

Both commands work with a Lake source path or a trusted `--prepared` manifest. `--fresh` requests a new target replay and preserves verified imports. For a project-wide replay, use `leck verify`.

## What the checks establish

1. Leck fixes the compiled inputs, resolves their actual imports and obtains a checked environment from new replay or a verified record.
2. The selected name must designate a theorem owned by the target. A name supplied by an import, a definition and an unknown name each have a distinct diagnostic.
3. The audit follows the theorem's type and proof, definitions and the kernel declarations they reference. It reports all reachable axioms in a stable order. A recursive group receives the union of the axioms reachable from that group.
4. For `match`, the caller supplies a UTF-8 file containing one Lean proposition. Leck elaborates it in the authority's foundation. The kernel validates the resulting expression and checks a new witness whose value is the selected theorem and whose type is the expected proposition. Definitional equality therefore works without comparing printed text.

```mermaid
flowchart TD
    A["Submission.answer"] --> B["Imported lemma"]
    B --> C["Axiom used by its proof"]
    I["Another declaration in the same import"] --> U["Unused axiom"]
    A --> W["Kernel witness"]
    G["Frozen proposition"] --> W
```

In this graph the reported axiom set contains only the axiom reached through the imported lemma. Importing an unrelated assumption leaves the result unchanged. An indirect use of `sorryAx` appears in the same report as any other axiom. A host can reject that proof under its own policy.

For the theorem `Submission.answer : 1 + 1 = 2`, try both goal files against the same compiled module and store.

```sh
printf 'Nat.succ 1 = 2\n' > equal.txt
printf 'False\n' > different.txt
leck match +Submission --theorem Submission.answer --expect equal.txt --json
leck match +Submission --theorem Submission.answer --expect different.txt --json
```

The first report contains `"code":"matched"`. The second contains `"code":"goal_mismatch"` and `"matches_goal":false`. Both report the theorem's empty axiom set. The second call reuses the same module record and audit.

## Issuing a proposition

The default goal scope imports `Init`. For Mathlib notation or a platform definitions library, use a prepared manifest with the trusted roots, search directories and the host's content identity for the full foundation. Set the roots to, for example, `["Mathlib", "MyProject.Definitions"]`. The submission's own declarations and notation stay outside the goal's elaboration scope. The proposition must type-check in that original foundation, including after elaboration has introduced any temporary names. Universe parameters bind positionally when the kernel checks the witness.

A Rust host can issue a goal once with `Session::prepare_goal`, save its portable description using `Goal::save` and recover it using `Session::load_goal`. The saved description binds the source, foundation and frozen object's digest. When the corresponding object is absent, re-elaboration must reproduce that digest. A change of foundation requires explicit issuance of a new goal. Use `prepare_goal_fresh` for trusted syntax extensions that read external state outside the foundation identity. A fresh expansion does not replace the shared text index.

## Reading the report

| Field | Meaning |
| --- | --- |
| `module`, `theorem`, `type` | Selected owner, qualified name and printed checked type. |
| `axioms` | Complete sorted proof axiom set. An empty array means the audit completed and found none. An unavailable result omits the field. |
| `goal`, `goal_references`, `goal_axioms` | Frozen goal identity, its direct name/module pairs, and the axioms of the proposition itself. |
| `goal_cache_hit` | Whether preparing or loading the supplied goal restored a stored object. A Rust session can use the same issued goal for many submissions after one preparation. |
| `matches_goal` | `true` after a successful witness; `false` after a definite mismatch. An unavailable verdict omits the field. |
| `code`, `stage` | Machine-readable result such as `matched`, `goal_mismatch`, `wrong_owner`, `not_a_theorem` or `goal_error`. |
| `audit` | `visited` counts newly inspected declarations. `hits` includes memoization within the traversal. `cached` counts distinct previously stored facts used and `shared` counts those supplied by another compatible import view. |
| `query_ms` | Measured goal preparation, axiom audit, optional host policy and final witness intervals, in milliseconds. |

A matching theorem exits with status 0, a definite refusal with 1 and an incomplete check with 2. The host can combine these facts with its current admission policy. [Embedding Leck](integration.md)
