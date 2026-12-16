# Optimizing leck-kernel

A fast path can reach the right answer and still make a proof impractical
to check. Look for repeated work and retained memory on individual proofs,
even when the benchmark average improves.

## Preserve sharing

Prefer fixing how the evaluator shares work over recognizing a particular
proof or syntax pattern. A standard library shortcut must check the
definition it relies on. A name alone is insufficient.

For example, a shared function can build a table once and then take an
index. Rebuilding the table for every lookup made scalar evaluation much
slower than general reduction. Share the closure before applying the index.
Test two different indices, force a collection between steps, and check
that a pending update cannot keep an unused table alive.

When a definition is fully applied, prefer sharing its body under the
bindings it actually reads. Vary the binder order and count, change unused
arguments, then vary each live input as a negative control. Include a case
with no repeated work. Keep the check off the ordinary lambda-step path
unless measurements justify that cost.

Distinguish a suspended argument from a demanded call. Building keys for
every intermediate argument can cost more than the work it saves. A
lookup must leave the original environment available on a miss. Test
both a short scope and a distant binding by forcing the resulting thunk.

Check how early reuse interacts with later observations. Tail calls can
publish to the same result slot. A second pending update can hide an
existing lookup after a guard has exposed a large integer. Exercise both
lookups together and verify that an unrelated continuation still runs.

## Compare with the fast path disabled

- Keep a way to bypass the optimization in tests or a diagnostic build.
  Compare both paths inside the Rust kernel. Switching to the official Lean
  kernel answers a separate question about agreement between checkers.
- Keep a small regression set of real workloads, including past slowdowns
  and memory spikes. Add a minimal test for the underlying behavior. Prefer
  counting repeated operations to asserting wall time in unit tests.
- Alternate runs with the same input, build settings, CPU allocation,
  parallelism and cache state. For cold replay, use a separate empty store
  per run. `--fresh` alone still allows import reuse.
- Compare verdicts first. For `match`, also compare the theorem type, goal
  match and axioms. Record wall time and peak memory per case, including
  unfinished runs and their limits. Investigate outliers before merging.

## Keep fallback safe

An optimization that cannot decide can defer to general reduction. A slow
path that keeps recomputing may never reach that fallback. Automatic
recovery from this case remains open. Any future mechanism should abandon
only the optimization, preserve the original checking obligation and avoid
retrying the same shortcut indefinitely. A timeout or allocation failure
establishes no verdict about the proof.

See [independent replay](../docs/independent-kernel.md) and
[benchmark methodology](../docs/benchmarks.md#measurement-details).
