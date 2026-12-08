# Embedding Leck

A service can use the same kernel checks as the CLI while choosing its own input authority, admission rules and scheduling. The Rust library runs a native Lean worker on the same machine. These examples use a matching Leck checkout at `../leck` for both Rust and Lean. For released builds, you can pin both dependencies to the same published Git tag and install its worker.

```toml
[dependencies]
leck = { path = "../leck" }
```

## Select the authority once

`SessionConfig` holds the toolchain directory, trusted foundation, artifact store, worker and resource limits. Opening a session does not require a target. A `VerifyRequest` selects the actual Lake or prepared inputs, replay behavior and degree of parallelism for one operation. It must agree with the session's worker, store, toolchain and foundation.

```rust
use leck::{Goal, Inputs, Outcome, PreparedModules, Session, SessionConfig, TargetReplay, VerifyRequest};
use std::{error::Error, path::Path};

fn judge(project: &Path, store: &Path, input: &Path) -> Result<bool, Box<dyn Error>> {
    let config = SessionConfig::new(project, store);
    let mut session = Session::new(config)?;
    let goal: Goal = session.prepare_goal("∀ n : Nat, n = n")?;
    let request = VerifyRequest {
        inputs: Inputs::PreparedModules(PreparedModules::read(input)?),
        artifact_dir: store.into(), worker: None, jobs: 1, threads_per_module: 1,
        target_replay: TargetReplay::Fresh, output: None,
    };
    let mut module = session.verify_module(&request)
        .map_err(|r| format!("module verification {:?}: {:?}", r.outcome, r.reason))?;
    let report = module.theorem("Submission.answer").check(&goal);
    Ok(report.outcome == Outcome::Verified)
}
```

Choose the matching worker through the config and request, by putting it next to the host binary, or by setting `LECK_WORKER`. A service that changes authorities opens another session. Use `leck::verify(&request)` for a one-shot module report or `Session::open(&request)` when the first input is already available. A verified module borrows the session for the lifetime of its theorem handles.

## Own the prepared input

The host supplies a manifest with `targets`, `modules`, and an optional `baseline`. Each module has a logical `name`, a `path` to its compiled file, and an ordered array of SHA-256 digests. A legacy module has one digest. A split module has three, for `.olean`, `.olean.server` and `.olean.private`, in that order. The worker follows actual import headers. Required non-foundation modules must have bindings. Paths are relative to the manifest file.

```sh
cd examples/specification
lake build +Lab.Proof:olean
python3 prepare.py
leck verify --prepared proof.json --fresh --json
```

That example uses the toolchain foundation. For additional trusted roots, configure `baseline.modules`, `baseline.search_path`, and `baseline.identity` from a host-validated snapshot. The identity is a SHA-256 digest covering the entire trusted foundation, including transitive inputs. Keep its directories immutable for the session. The example generator and a full working manifest recipe are in the source checkout. [Manifest generator](../examples/specification/prepare.py)

## Issue an independent specification

Issue a foundation goal with `session.prepare_goal(text)`. For a separately supplied project specification, first call `verify_module` on its operator-owned manifest, then `spec.prepare_goal_in("Lab.Spec", text)`. Keep the returned goal, release the spec handle, and check each future target using `module.theorem(name).check(&goal)`. A target with another revision of `Lab.Spec` receives `context_mismatch`. To issue and check within a trusted project in one call, select a verified import with `--context +Lab.Spec`.

```mermaid
sequenceDiagram
    participant H as Controller
    participant S as Session
    participant K as Lean kernel
    H->>S: Independent specification and expected proposition
    S-->>H: Frozen goal
    loop Each target and theorem
        H->>S: Compiled inputs and digests
        S->>K: Restore verified imports and replay target
        S->>K: Check theorem as witness for the frozen goal
        S-->>H: Module verdict, theorem facts, match and policy result
    end
```

## Attach a host policy

| Callback | Inputs and effect | Receipt |
| --- | --- | --- |
| Module `Leck.Policy` | Examines the checked target and its provenance. A configured module policy forces fresh target replay. A refusal prevents publication of a new successful target record. | The target's `modules[]` entry carries `module_policy` and any successful `policy` payload. |
| Named `Leck.GoalPolicy` | Runs after the kernel has matched an explicit goal. Receives the verified target, selected theorem, frozen goal, audited axioms and this request's JSON. It can accept with a receipt or refuse with a reason. | The theorem report carries `goal_policy`, optional `policy`, and the independent witness result. |

A named example compares the theorem's transitive axioms against an operator-supplied allowlist. Copy `examples/AxiomPolicy.lean` to the root of a Lean project with Leck's pinned toolchain. Add the following dependency and executable to its `lakefile.toml`. Its entry point is `Leck.workerMain args none (some ⟨"example.axiom-allowlist/v1", allowlist⟩)`. For a module policy use `Leck.workerMain args (some policy) (modulePolicyId := "your-policy/v1")`. Give a changed rule set a recognizable policy identity or record its input version in your own receipt. [Goal policy example](../examples/AxiomPolicy.lean) · [Module policy example](../examples/Policy.lean)

```toml
[[require]]
name = "leck"
path = "../leck"

[[lean_exe]]
name = "policy-worker"
root = "AxiomPolicy"
supportInterpreter = true
```

```sh
lake build policy-worker
export LECK_WORKER="$PWD/.lake/build/bin/policy-worker"
# Set LECK_CHECKOUT to the absolute path of your Leck source checkout.
cd "$LECK_CHECKOUT/examples/specification"
printf '{"allow":[]}\n' > allow.json
leck match +Lab.Proof --theorem Lab.answer --expect expected.txt --context +Lab.Spec --policy-input allow.json --json
```

Rust callers use `theorem.check_with_policy(&goal, &input)`. The operator selects the worker and writes the policy input. A mismatch skips the goal callback. A policy refusal preserves the successful witness and the module's verification record.

## Inspect a retained theorem before matching

A named `TheoremInspector` can read a retained theorem before the final witness. For example, a host can derive the premises of an implication chain relative to its independently issued conclusion. Each invocation receives the owner-checked theorem, frozen reference and host-supplied JSON. It yields data or a refusal. The Rust caller selects the inspector by its stable ID and obtains the formal decision separately. Rebuild the trusted worker against v0.3.1 to advertise its inspector. A missing or different ID produces an SDK error.

```rust
let reference = session.prepare_goal(parent_text)?;
let mut module = session.verify_module(&request).map_err(|r| anyhow::anyhow!("{:?}", r.reason))?;
let reading = module.theorem(name).inspect_with(inspector_id, &reference, &input)?;
let premises: Vec<String> = match reading.result {
    leck::InspectionResult::Inspected { value } => serde_json::from_value(value)?,
    leck::InspectionResult::Rejected { reason, .. } => anyhow::bail!("{reason}"),
};
let proposition = reference.source().implication_text(&premises);
let goal = module.prepare_goal(&proposition)?;
let verdict = module.theorem(name).check_with_policy(&goal, &input);
```

The session retains the verified module throughout this sequence. For a project-scoped reference, issue the effective goal using `prepare_imported_goal` with the same specification module. The runnable JSON Lines example demonstrates the contract for ordered premise texts, including the final policy veto. [Batch example](../examples/judge.rs) · [Example inspector and goal policy](../examples/AxiomPolicy.lean)

## Checking standalone statements in CI

CI workers checking newly submitted problem statements often run inside isolated, network-less sandboxes with pre-built Mathlib bases and dynamically compiled community dependencies, without invoking `lake`.

```mermaid
flowchart LR
    Q["Enqueue statement + ordered imports"] --> R["Resolve transitive community DAG & pin commit SHA"]
    R --> C["Check local & remote .olean cache"]
    C -->|cache miss| B["Compile missing official deps (DagCompiler + OOM backoff)"]
    B --> U["Backfill compiled official .olean cache"]
    C -->|all hit| G["Write statement.lean (ordered imports + proposition)"]
    U --> G
    G --> L{"leck goal statement.lean (zero-lake flags, RO --goal-env-dir)"}
    L -->|imports == Mathlib & valid snapshot| S["Restore goal-env/<env-key>/ snapshot"]
    L -->|other imports or fallback| F["Full Lean import (community + base .oleans)"]
    S --> K["Elaborate & kernel-check Prop -> freeze goal_id"]
    F --> K
    K -->|exit 0| OK["ACCEPTED (goal_id + object SHA-256)"]
    K -->|exit 1| REJ["REJECTED (statement syntax/type/non-Prop error)"]
    K -->|exit 2 / timeout / OOM| ERR["ERROR (resource/import/infra failure)"]
```

### 1. Warm the shared Mathlib snapshot once per host

After worker startup verifies the Lean toolchain and local Mathlib base, the trusted worker host process warms a read-only shared directory (for example `/var/lib/goldbach-ci-v4/goal-env`, owned `root:root` mode `0755`):

```sh
leck goal warm \
  --toolchain-dir /opt/goldbach-ci/toolchains/lean-4.36.0 \
  --base-search-path /var/lib/goldbach-ci-v4/base/lean/.lake/build/lib/lean \
  --base-search-path /var/lib/goldbach-ci-v4/base/lean/.lake/packages/mathlib/.lake/build/lib/lean \
  --base-search-path /var/lib/goldbach-ci-v4/base/lean/.lake/packages/batteries/.lake/build/lib/lean \
  --baseline-module Mathlib \
  --baseline-identity "$BASE_IDENTITY_SHA256" \
  --artifact-dir /var/lib/goldbach-ci-v4/cache/leck \
  --goal-env-dir /var/lib/goldbach-ci-v4/goal-env \
  --worker /opt/goldbach-ci-v4/bin/leck-worker \
  --json
```

Concurrent workers on the same machine serialize on the per-key lock; if the snapshot is still warming when a statement arrives, `leck goal` falls back transparently to full import without blocking.

### 2. Invoke `leck goal` inside each job sandbox (zero `lake`)

Mount `--goal-env-dir` and the base `.olean` directories **read-only**, pass any job-compiled community `.olean` directory via `--search-path`, and invoke `leck goal`:

```sh
leck goal "$WORK_DIR/statement.lean" \
  --toolchain-dir /opt/goldbach-ci/toolchains/lean-4.36.0 \
  --search-path "$WORK_DIR/out" \
  --base-search-path /var/lib/goldbach-ci-v4/base/lean/.lake/build/lib/lean \
  --base-search-path /var/lib/goldbach-ci-v4/base/lean/.lake/packages/mathlib/.lake/build/lib/lean \
  --baseline-module Mathlib \
  --baseline-identity "$BASE_IDENTITY_SHA256" \
  --artifact-dir /var/lib/goldbach-ci-v4/cache/leck \
  --goal-env-dir /var/lib/goldbach-ci-v4/goal-env \
  --worker /opt/goldbach-ci-v4/bin/leck-worker \
  --json
```

- **Pure `Mathlib` statements** (`import Mathlib`) restore `goal-env/<env-key>/` directly, avoid re-scanning Mathlib via `--baseline-identity`, and produce frozen objects byte-identical to full import.
- **Statements with community imports** (or mixed base imports like `Mathlib` + `ResearchSupport.Defs`, or `Init`-only files) skip the Mathlib snapshot, hash all resolved community `.olean`s and their transitive dependencies into the `queries/` cache key, and run a full import against the exact ordered imports.
- **Verdict classification**: treat exit `0` as accepted, exit `1` (`"code":"goal_error"`) as a definite statement rejection, and exit `2` (`"resource_exhausted"`, `"import_error"`, `"setup_error"`, `"worker_error"`) or sandbox timeout/OOM as an infrastructure/resource error rather than an author error. [Full `leck goal` reference](goal.md)

## Process boundaries

Lake project configuration, native syntax extensions and the worker executable are trusted code. A service compiles third-party submissions in its own isolated build environment, supplies controller-owned manifests and specifications, controls writers to its store and enforces resource limits. Leck returns kernel facts and policy decisions. The caller owns job identity, rate limiting, publication and durable receipts. The JSON Lines example exercises the same public SDK. [Batch processing](batch.md) · [Worker lifetime and pinning](pinned-imports.md) · [Theorem report schema](theorems-and-goals.md)
