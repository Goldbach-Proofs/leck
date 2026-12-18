# Independent replay

Leck uses Lean's kernel by default. The experimental Rust backend lets you
compare the two checkers on the same compiled modules. Keep the official
checker as the reference when investigating a disagreement.

## Check a compiled module

From a Lean project with Leck on the path, select the backend for one command.

```sh
LECK_KERNEL=independent leck verify +Main --fresh
LECK_KERNEL=official leck verify +Main --fresh
```

The Rust SDK makes the choice explicit with `Kernel::Independent.verify(request)`
or `Session::new_with_kernel(config, Kernel::Independent)`. Ordinary SDK calls
keep the official checker even when the environment variable is set.

The diagram follows one module with `LECK_KERNEL=independent`. A cache hit
skips replay of that module. A `match` request also checks the named theorem
against the judge's goal, including when verification reused a record.

![A store hit reuses the verified module. A miss takes the declarations through the Lean worker to the Rust kernel. Matching joins the verified theorem with a separate goal.](replay.svg)

The pinned Lean worker reads the compiled module and sends its local declarations
and the required portion of its verified imports to Rust. Rust must successfully
replay the declarations before the worker can use them. A rejection, an
unsupported construct or a broken connection cannot trigger a successful
fallback to a different checker. Lean still prepares propositions, matches the
theorem and runs policies. The worker, toolchain, foundations and trusted
artifact store remain part of the trust boundary.

The worker numbers expression nodes as it visits them. References to the
same node share an ID within one stream. Two modules can contain separate
copies of the same expression, so Rust may receive two IDs for equal terms.
This avoids a structural comparison on each visit to a shared subterm.
The stream contains no memory addresses. Rust still checks conversion.

Each replay policy uses distinct replay keys. `--fresh` rechecks the selected
module and allows verified imports to be reused. Start with an empty
`--artifact-dir` to measure a cold run. Use a new store when experimenting
with changes to the verifier.

## Check a Lean export

The standalone checker takes an NDJSON export. Each release archive includes
a small input you can check without Lean, using
`./bin/leck-kernel --stats examples/pair-eta.ndjson`.

To export a theorem of your own, install [`leck-kernel`](install.md) and
use Lean 4.36.0 in a POSIX shell.

```sh
work=$(mktemp -d)
printf '%s\n' 'theorem three : [2, 3, 5].length = 3 := by decide +kernel' > "$work/Three.lean"
lean -R "$work" -o "$work/Three.olean" "$work/Three.lean"
LEAN_PATH="$work" leanexport Three -- three > "$work/three.ndjson"
leck-kernel -j 4 --stats "$work/three.ndjson"
```

Only the last command checks the export. It includes decoding and runs
without starting Lake or a Lean worker.

Only exit code 0 means success. Code 1 indicates invalid input, 2 an
unsupported input or invocation, and 3 an internal error. An interrupted
process has no successful result. The export checker cannot establish which
problem the author intended to solve. Use `leck match` with an independent
specification when that matters.

## How the Rust kernel checks an export

The small theorem [`three`](#check-a-lean-export) exports 96 declarations
in 72 groups. The top row shows those counts with four checker threads.
Below, the list example illustrates demand-driven evaluation. The memory
diagram illustrates what happens during longer reductions.

![Threads share one decoded program and check all 72 groups. The length computation follows list constructors. During a long reduction, the collector copies reachable values into a compact working set.](rust-kernel.svg)

1. **Decode once.** The reader resolves references between names, universe
   levels, expressions and declarations. Worker threads share this immutable
   representation.
2. **Check the declarations.** Workers take groups of declarations. A group
   can use preceding declarations in the export. Mutually defined inductives
   stay together. The checker validates the whole export before returning
   success, even when a later group finishes first.
3. **Compare types.** A proof's inferred type must agree with its declared
   type under definitional equality. For example, `n + 0` reduces to `n`.
   A specialized evaluator handles computations over natural numbers and
   Booleans, including many proofs by `decide +kernel`. It evaluates only
   the operands needed for a result. For example, computing `List.length`
   follows the list's constructors without evaluating each element.
   Other terms use general conversion.
4. **Reclaim temporary values.** Each thread keeps its own working state.
   During long computations the evaluator follows live values from pending
   operations and reclaims unreachable intermediate terms.

The checker validates every `let` binding, even when its body ignores the
bound variable. It can then compare expressions that refer to the binding
without computing its value. For example, `x + 1` reduces to `Nat.succ x`
even if `x` names a very large power. Comparing `x + 1` with a numeral
can require the value of `x`, so the usual arithmetic limits still apply.

The scalar evaluator can share a fully applied definition with another
evaluation of the same body. The key contains the body expression and the
values of every free variable it references, in binding order. For example,
in `def f (x y z : Nat) := x - y`, changing `z` leaves the key unchanged.
Exchanging `x` and `y` can change the result and requires a separate entry.
Stored closures follow the same rule, including across binder batches.
The evaluator uses a sparse set for distant variables.

An argument may never be demanded. The evaluator can share a suspended
argument by immediate values or a single captured field. For multiple
bindings, each heap input must have survived a collection. For example,
two iterations can share a table built from the same pair of records
without evaluating the table to look it up. Once a definition is called,
the body can use all of its heap inputs regardless of their age or order.
A constructor that just wraps existing slots can use the fields directly
without another lookup. An application with pending arguments cannot
publish the caller's answer under the partially applied function.

Inputs can be small values or identities in the current evaluation. The
evaluator never forces an argument to construct a key. When a live table
is indexed by a known primitive operation, `f x y 5` and `f x y (k - j)`
can share a result if `k` and `j` already hold 9 and 4. Most entries expire
at collection. The collector traces up to 512 captured thunks and their
bindings as roots. Up to 4,096 additional answers can survive if all
referenced heap inputs remain live independently of those answers. The
collector discards dead keys before measuring pressure. Otherwise a batch
of temporary arguments could evict a shared table between two lookups.
Under pressure it gives recently reused entries a second chance.

All three sets share a 1 MiB budget for key data per evaluator. This
excludes map overhead and the values themselves. A miss or a full table
leaves the original computation to run normally.

Tail calls can share one pending result. A branch that exposes an exact
large integer can still reuse an answer after the guard runs. The evaluator
publishes only completed results. These changes are local to replay and
do not change the on-disk artifact format.

Deeply nested proofs can use the same expression in many local contexts.
For example, `fun x => x + a` captures `a`. Changing an unrelated hypothesis
leaves that closure unchanged. For distant variables the checker computes
the occupied slots on demand, preserving their positions and any universe
substitution the expression uses. When comparing generated types for exact
structure, it can also reuse pairs already proved equal within that comparison.
Both optimizations are local to the worker and require no on-disk cache.

For a concrete positive integer, the evaluator computes `Nat.log2` from its
bit length. It returns zero for both 0 and 1. This shortcut and the ones for
`List.length` and `List.get` require the exact standard library definitions
and their computational dependencies. If a definition differs, the checker
uses ordinary reduction. [Measurements on a list-heavy proof](benchmarks.md#a-128-module-submission)

An export can contain axioms. Acceptance establishes type correctness relative
to the declarations in the export. It does not authenticate the exporter or
bind the proof to an external problem. For those checks, supply trusted inputs,
[match a theorem](theorems-and-goals.md) and [apply an axiom policy](integration.md#attach-a-host-policy).

## Rust API

Use `leck-kernel = { path = "../leck/kernel" }` in a sibling project's
`[dependencies]`. The library name in Rust is `leck_kernel`.

```rust
use leck_kernel::Program;
use std::path::Path;

fn main() -> Result<(), leck_kernel::Error> {
    let program = Program::read(Path::new("prelude.ndjson"))?;
    program.check(4)?;
    println!("Checked {} declarations", program.declarations());
    Ok(())
}
```

`Program::decode(reader, estimated_bytes)` accepts a `std::io::Read` source.
Reading or decoding prepares the input. Call `check` to obtain a verdict.
The library reports `ErrorKind::Invalid`, `Unsupported` or `Internal` on failure.
Only `Ok(())` from `check` means the whole export passed.

For compiled Lean modules or resident judging, use the [project SDK](integration.md).

## Lean Kernel Arena

The [Arena workflow](../.github/workflows/arena.yml) checks the standalone
`leck-kernel -j 4` with Malachite. Open the **mathlib** job summary for the
instruction count, Arena seconds, peak RSS and elapsed time. Each JSON
artifact records individual verdicts, timings and input digests.

- Changes to the kernel or harness run the 238 tests in the
  [public archive](https://arena.lean-lang.org/), plus Init and Mathlib.
  Select **Run workflow → full** to include the remaining 38 tests.
- The Mathlib job trains a profile on Init, then measures both exports in new
  processes. The other jobs use the release build without profile training.
  Decoding and replay count towards the result. Building Leck,
  generating exports, checking their hashes and training are outside the timer.
- [Arena](https://github.com/leanprover/lean-kernel-arena/blob/70b7ebefec28caa8aa742a028c67b3c5a0c69a74/lka.py#L2703)
  divides retired instructions by 6 billion per second. Peak RSS comes from
  GNU time on the native run. On VMs without hardware counters, the job
  reports a separate **software estimate** from Cachegrind's user instruction
  count. Compare results from the same counter source, input and build.
- An `either` case permits acceptance or rejection. Timeouts, crashes,
  unsupported inputs and missing cases fail the run.

The Arena script builds only `leck-kernel` with Malachite in a separate
output directory. Local builds target the host CPU. The CI workflow clears
`RUSTFLAGS` for a portable build. To train a profile on Init, run

```sh
bash scripts/arena/build.sh --train-init
```

Run the command from the repository root with Lean 4.36.0 installed.
It exports the pinned Lean toolchain's `Init`, checks the export digest,
and trains the checker on this file alone. The binary is written to
`kernel/target/arena/x86_64-unknown-linux-gnu/release/leck-kernel`.
The build needs a matching `llvm-profdata` from Rust's `llvm-tools-preview`
or on `PATH`. The resulting binary has no Lean runtime dependency.

To reproduce the Mathlib job on x86-64 Linux, install Python 3.12+,
GNU time, `perf` and Rust with `llvm-tools-preview`. The generator uses
`venv` and Git and installs Elan if needed. Pick an empty directory for the
Arena checkout. A VM without hardware counters also needs Valgrind.

```sh
rustup component add llvm-tools-preview
arena=$(mktemp -d)
bash scripts/arena/exports.sh mathlib "$arena"
RUSTFLAGS="" bash scripts/arena/build.sh "$arena/_build/tests/init.ndjson"
python3 scripts/arena/run.py mathlib --exports "$arena/_build/tests" --estimate \
  --binary kernel/target/arena/x86_64-unknown-linux-gnu/release/leck-kernel
```

The [manifest](../scripts/arena/tests.tsv) pins each export by SHA-256.
To review a new round, download [results.json](https://arena.lean-lang.org/results.json)
and run `python3 scripts/arena/inputs.py --pin results.json`. Review the
upstream revision and input changes, update the suite counts and run all
groups before committing.

## Hybrid replay

For a judge that accepts either kernel, opt in per invocation.

```sh
LECK_KERNEL=hybrid leck verify +Main -j4 -t4 --progress jsonl --json
```

The SDK equivalent is `Kernel::Hybrid.verify(request)` or
`Session::new_with_kernel(config, Kernel::Hybrid)`. The default remains
`official`. Use `independent` to measure standalone Rust coverage.
The standalone `leck-kernel` binary always checks independently.

In the example, up to four modules run concurrently with four Rust threads
per module. If Rust reaches a checker depth limit, Leck retires that worker
and replays the entire affected module once in a fresh official worker with
one thread. It uses the same compiled input and verified dependencies.
Other lanes can continue. Only one official retry runs at a time per Leck
process. The next module starts on Rust again. For `match` and `inspect`,
the worker that completed replay supplies the checked environment.

Rejections, malformed inputs, invalid settings, worker failures and other
infrastructure errors never trigger the retry. Neither do goal mismatches
or policy decisions. A failed retry produces no new successful record.
Set an external memory limit for the whole job. Serial retries reduce
concurrency but a single proof can still require substantial memory.

Hybrid JSON reports include `"kernel": "hybrid"`. Each checked or reused
module carries its own provenance in `modules[].hybrid`. For example,
a module completed by Rust has `{"kernel":"independent"}`. After a retry,
the kernel is `official` and `independent_reason` contains the Rust
diagnostic. A module checked by Rust can depend on an officially checked
import. Inspect the whole report when accounting for these cases.

`replay_count` includes both attempts. A cache hit reports zero attempts
and preserves the recorded kernel. JSONL progress emits `kernel_fallback`
when a retry is requested and includes provenance in `module_done`.
The hybrid cache is separate from both strict modes, even on a run where
every module finished on Rust.

## Replay depth

If a compiled module reports `checker recursion depth`, retry it with a
higher limit for the Rust kernel. Both entry points accept the same
environment variable.

```sh
LECK_KERNEL=independent LECK_KERNEL_MAX_REC_DEPTH=200000 \
  leck verify +Main --no-build

LECK_KERNEL_MAX_REC_DEPTH=200000 leck-kernel -j 4 Main.ndjson
```

The default is 65,536 nested checker calls per thread. Consecutive head
reductions run in a loop. Checks that depend on the result of a nested
reduction still use the stack. Lean's `maxRecDepth` and the Rust checker
count different operations, so their values need not match. This setting
does not change Lean compilation, goal elaboration or official replay.

Use a positive integer. An invalid value or exhaustion returns
`incomplete` (exit 2). Completed verification records remain reusable.
The stack reservation per Rust worker grows from 192 MiB at the default
to about 586 MiB at 200,000. Actual resident memory depends on the work
performed and the operating system. Consider reducing parallelism for
deeply nested proofs.

## Large natural numbers

### Budget for computed naturals

When several declarations evaluate large arithmetic expressions at once,
their intermediate values can outlive the operations that used them. The
Rust kernel defaults to a **24 GiB soft budget** (24,576 MiB) for computed
natural numbers per process. It allocates memory on demand. Set
`LECK_KERNEL_BIGINT_MIB` to adjust the budget or use `0` to disable eviction.

```sh
LECK_KERNEL=independent LECK_KERNEL_BIGINT_MIB=8192 \
  leck verify +Main -j4 -t4 --fresh

LECK_KERNEL_BIGINT_MIB=8192 LECK_KERNEL_STATS=1 \
  leck-kernel -j 4 Main.ndjson
```

The 8 GiB in these examples applies once per Rust process, including all
concurrent modules and declaration workers. Each separate invocation gets
its own budget. A long-lived host reads the setting on its first nonempty
Rust replay. The setting
does not change verification keys or the requested thread count.

The kernel tracks the digit buffers of computed naturals, including live
scalar evaluator values. Under pressure it samples large results and weighs
their size, recent use and the work needed to recover missing operands.
For example, after a shift of an expensive product, the checker can drop
the shifted value and keep the product. A later read repeats the same
arithmetic on the original operands. Each missing node in a shared
dependency graph is computed once per recovery.

This is a **soft target**. Values under active use, small values and results
without a reconstruction recipe count toward the target and can exceed it.
Allow additional memory for imported literals, expression tables, metadata,
allocator overhead, arithmetic scratch space and Lean processes. Use a
container or operating system limit to bound total memory.

With `LECK_KERNEL_STATS=1`, the `BIGINT` lines on stderr report process-wide
counters. `live` and `peak` are accounted bytes after eviction. `misses`
counts reads that triggered recovery, and `rebuilt` counts operations
repeated for those reads. `rebuild_ns` sums elapsed arithmetic time across
threads, so it can exceed wall time. If repeated work dominates, try a
larger budget or fewer concurrent declarations. Compare runs with the same
verified imports and measure total peak memory separately.

### Imported literals

When both sides support it, the worker sends large natural numbers from
verified imports on demand. An imported numeral of at least 32 KiB gets
a ticket scoped to that replay. Threads share a single response for each
ticket. The host checks its number and length before reading the value.
A failed request invalidates the replay. Every numeral in a **local**
declaration still travels inline. Older workers send all the values inline.

The worker uses a portable Lean encoder by default. With a compatible
GMP-backed Lean toolchain, it can export a large natural in one call to
[GMP](https://gmplib.org/manual/Integer-Import-and-Export.html) through
[Lean's public interface](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean_gmp.h).
Set `LECK_GMP_INCLUDE` **at build time** to the directory containing a
`gmp.h` that matches the toolchain's target and GMP ABI.

```sh
# Debian or Ubuntu on x86-64, with libgmp-dev installed
LECK_GMP_INCLUDE=/usr/include/x86_64-linux-gnu lake build leck-worker
```

```powershell
# Windows x64 with the matching MSYS2 MinGW64 headers
$env:LECK_GMP_INCLUDE = 'C:\msys64\mingw64\include'
lake build leck-worker
```

The Linux release workflow enables this path. Running a prebuilt worker
does not require the development headers. To build from source without
those headers, omit the variable or set it to the empty string. An explicit but unusable path can fail the build. The worker always
writes the same little-endian 64-bit words. The standalone kernel and Rust
arithmetic have no GMP build dependency. Plain Cargo builds use Dashu and
`--features malachite` enables the [release arithmetic backend](redistribution.md).
