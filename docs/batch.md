# Independent requests in one session

Use the Rust `Session` API in an application that receives already compiled modules. The `judge` Cargo example is a serial reader for JSON Lines and a practical starting point for a controller. Build it from the source checkout. The release archive contains the standalone `leck` CLI and worker. [Example source](../examples/judge.rs)

## Run the example

Start in the repository root with Rust and the pinned Lean toolchain installed.

```sh
cargo build --release --locked --example judge
lake build leck-worker
export LECK_WORKER="$PWD/.lake/build/bin/leck-worker"
judge="$PWD/target/release/examples/judge"
cd examples/specification
lake build +Lab.Proof:olean
python3 prepare.py
"$judge" --pin-imports library.json ./store --requests requests.jsonl
```

The example reports setup once and a verdict for each request. It exits with
0 for success, 1 for a completed refusal and 2 for incomplete work. The
highest status among the requests determines the batch exit code.

## Input

Use `judge [OPTIONS] STORE --requests FILE`. Each line is one JSON object. Paths inside a row are relative to the request file. Paths to compiled parts inside a manifest are relative to that manifest.

```jsonl
{"id":"library","op":"verify","manifest":"library.json"}
{"id":"facts","op":"inspect","manifest":"proof.json","theorem":"Lab.refutes"}
{"id":"reading","op":"match","manifest":"proof.json","theorem":"Lab.answer","expect":"expected.txt","context":"Lab.Spec"}
```

| Field | Accepted value |
| --- | --- |
| `id` | Nonempty caller-supplied string echoed in the result. The one-based line number also identifies a row. |
| `op`, `manifest` | Every row selects `verify`, `inspect` or `match` and a prepared manifest with one target. |
| `theorem` | Required by `inspect` and `match`. The target must own the declaration. |
| `expect` | Required by `match`. Names a UTF-8 file containing a single Lean proposition. |
| `context` | Optional logical import name for `match`, such as `Lab.Spec`. On the standalone CLI the equivalent is `--context +Lab.Spec`. |
| `policy_input` | Optional per-match JSON for a configured host goal policy. A controller chooses both the worker and the authority. |

Use distinct IDs when joining these receipts to a job database. A controller owns the file paths, expected goals and manifest bindings. Keep submitted proofs separate from controller configuration.

## Output and process status

The first line includes `setup_ms`, `issued_imports`, `warmed_prefix` and `warm_ms`. Each following line has `line`, `id`, `elapsed_ms`, `pinned_imports` and `report`. A match reports the same theorem facts as the standalone CLI. A malformed JSON row has `id: null` when its ID cannot be recovered. An unreadable manifest or invalid row produces an incomplete receipt. The reader proceeds to the next row.

| Receipts observed | Process status |
| --- | ---: |
| Every operation verified, including an empty input after successful setup | 0 |
| At least one rejection and all other checks completed | 1 |
| Any incomplete operation, malformed request or setup failure | 2 |

A setup failure is reported on standard error. A code of 1 can accompany later successful rows. Consume every output line before interpreting the process status.

## Derive ordered premises

The batch runner accepts the same `--goal-max-heartbeats` and `--goal-max-rec-depth` options as `leck match`. They apply to the reference and to any derived proposition. [Goal elaboration limits](theorems-and-goals.md#goal-elaboration-limits)

A `match` row can set `inspect_premises_with` to a trusted worker's inspector ID. The `expect` file supplies the independent conclusion. The inspector reads the already checked theorem and returns a nonempty ordered array of premise texts. The example issues the resulting implication chain in the same specification context, then checks its kernel witness and final goal policy on the retained target. Supply `policy_input` explicitly. An inspection refusal ends that row before matching. Its receipt identifies the inspector, module, theorem and frozen reference. [Rust and Lean extension interfaces](integration.md#inspect-a-retained-theorem-before-matching)

The runner uses `reference.source().implication_text(&premises)` to preserve line boundaries for multiline terms and trailing Lean comments. An inspector publishing premise text should also check that each rendered premise elaborates back to the intended expression in the public specification environment, including any scoped notation or coercions.

```json
{"id":"conditional","op":"match","manifest":"proof.json","theorem":"Lab.conditional","expect":"conclusion.txt","inspect_premises_with":"example.propositional-premises/v1","policy_input":{"allow":[]}}
```

## Choosing a lifetime

| Option | Effect |
| --- | --- |
| `--toolchain-dir DIR` | Select the Lean toolchain in this directory when starting outside the package. Defaults to the current directory. |
| `--authority MANIFEST` | Use a controller-owned manifest's foundation to open the session. The default is the pinned toolchain with no additional trusted roots. |
| `--pin-imports MANIFEST` | Select its foundation and privately retain its verified dependency closure. |
| `--warm-imports MANIFEST` | Pin the same closure and load its ordered prefix into the first worker during setup. |
| `--reuse-goal-environment` | Reuse the worker's syntax environment for new foundation goals. Each goal starts in a fresh elaboration state. |
| `--max-requests N` | Replace the worker between requests after the configured number of target uses. The default is 16. |
| `--jobs N`, `--threads-per-module N` | Control module and intra-module replay parallelism within each request. Both default to 1 in this example. |

The example freshly replays each target and reuses compatible imports. A worker replacement drops its in-memory environment. The private pin and the store continue serving subsequent requests. Start with pinning when imports repeat, and measure setup, first receipt and steady receipts separately before enabling preloading. [Import ownership and recovery](pinned-imports.md)
