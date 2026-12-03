# Embedding Leck

A host can give Leck compiled modules with pinned identities, require fresh replay of its candidate and apply its own judgment to the resulting kernel environment.

```mermaid
sequenceDiagram
    participant Host
    participant Leck
    participant Store
    participant Kernel
    Host->>Leck: Prepared modules, foundation and candidate
    Leck->>Store: Resolve records for ordered imports
    Leck->>Kernel: Restore checked imports and replay candidate
    Kernel->>Host: VerifiedModule in the worker process
    Host-->>Leck: Current policy result
    Leck-->>Host: Structured report and outcome
```

## Rust entry point

Add the tagged library to your host's `Cargo.toml` and install the matching native worker alongside the host or select it through `VerifyRequest::worker`.

```toml
[dependencies]
leck = { git = "https://github.com/Goldbach-Proofs/leck.git", tag = "v0.2.0" }
```

`leck::verify(&VerifyRequest) -> Report` is the same entry point used by the CLI. Use `Inputs::LakeProject` to resolve a package or `Inputs::PreparedModules` to supply artifacts from an immutable build. `TargetReplay::Fresh` requests a new kernel check for each explicit target. Setting `worker` selects a trusted executable that can apply a host policy.

A prepared JSON manifest needs a logical name, file path and ordered SHA-256 values for each non-trusted module in the closure. The CLI resolves relative paths from the manifest's directory. This example generates a complete manifest for one module from the included diamond fixture.

```sh
cd tests/fixtures/diamond
lake build +Diamond.Independent:olean
python3 - <<'PY'
import hashlib, json, pathlib
p = pathlib.Path(".lake/build/lib/lean/Diamond/Independent.olean").resolve()
binding = {"name": "Diamond.Independent", "path": str(p),
           "sha256": [hashlib.sha256(p.read_bytes()).hexdigest()]}
pathlib.Path("prepared.json").write_text(json.dumps({"targets": [binding["name"]], "modules": [binding]}))
PY
leck verify --prepared prepared.json --fresh --json
```

For split modules, append the digests of `.olean.server` and `.olean.private`, in that order. The worker reads the actual imports, checks digest-bound snapshots of the input parts and rejects missing bindings. By default only modules supplied by the pinned Lean system installation are trusted. A host can supply an explicit `baseline` with `modules`, immutable `search_path` directories and a SHA-256 `identity` covering its validated foundation and transitive inputs.

## Apply a current judgment

Implement `Leck.Policy` in Lean and call `Leck.workerMain args (some policy)` from the executable's main function. The CLI also accepts its path in `LECK_WORKER`. The driver detects policy workers and forces fresh targets even with a warm store. Dependencies keep their ordinary reuse behavior. A rejected policy result cannot publish a new successful record for the attempt.

The callback receives the checked `Kernel.Environment`, the target's raw compiled declarations for provenance, its dependency list and the declaration ownership map. Look up the checked theorem in the environment. A host can check its expected type by submitting a witness declaration to the same kernel, inspect its axioms and serialize its own result in the module report. Keep authoritative goals and allowed axioms under host control. Raw declarations alone do not carry a kernel judgment.

The example worker checks that a theorem declared by the target proves a specified proposition. The regression suite runs it against the same compiled proof of `True` twice. The `True` request passes and the `False` request is rejected. [Complete example](https://github.com/Goldbach-Proofs/leck/blob/v0.2.0/examples/Policy.lean)

To build that example in your own Lake project, copy it to `Policy.lean`, select Leck's pinned toolchain and add the following entries to `lakefile.toml`.

```toml
[[require]]
name = "leck"
git = "https://github.com/Goldbach-Proofs/leck.git"
rev = "v0.2.0"

[[lean_exe]]
name = "policy-worker"
root = "Policy"
supportInterpreter = true
```

Run `lake build policy-worker`. Pass the absolute path of `.lake/build/bin/policy-worker` to the driver and set `EXAMPLE_THEOREM` and `EXAMPLE_GOAL` for the current request.

| Exit | Outcome | Host interpretation |
| ---: | --- | --- |
| 0 | `verified` | The selected closure passed under the declared trust assumptions, including the configured target policy. |
| 1 | `rejected` | The kernel or host policy rejected the input. |
| 2 | `incomplete` | Input preparation, tool execution or storage could not complete. Inspect the module or report reason. |

The host owns request isolation, limits, the build environment and the set of principals allowed to write the store. Lake loads project configuration as part of resolving a workspace. A service accepting third-party submissions can compile them in isolation and give Leck a controller-owned prepared manifest. Keep the worker executable, foundation identities and writable store under that same authority. An externally terminated CLI may produce no final JSON. Treat that process outcome as incomplete.

## Issue a goal and judge multiple submissions

```mermaid
sequenceDiagram
    participant H as Host
    participant S as Leck session
    participant K as Lean kernel
    H->>S: Authoritative proposition and foundation
    S-->>H: Frozen goal
    loop Each submission
        H->>S: Prepared module and theorem name
        S->>K: Restore verified imports and check target
        S->>K: Check selected theorem against frozen proposition
        S-->>H: Type, transitive axioms and match result
    end
```

`PreparedModules::read` resolves paths relative to the manifest. `Session::open` selects the worker, toolchain, store and foundation. Call `prepare_goal` at issuance, then `verify_module`, `module.theorem(name)` and `theorem.check(&goal)` for each submission. `theorem.inspect()` returns the type and axioms without a goal. The Rust borrow prevents replacing a submission while its theorem handle is live.

```sh
cargo run --release --example judge -- "$store" target.txt \
  first.json Submission.answer second.json Another.answer
```

The example prints one JSON line per submission and measures each call independently. The host can apply an updated axiom allowlist to the reported facts. Fresh replay still runs once per submitted target. The default session rotates its worker after 16 module requests. `Session::with_limits` can set an earlier request count or a Linux RSS threshold. A worker failure yields an incomplete result and a later submission can start another worker. [Rust example](https://github.com/Goldbach-Proofs/leck/blob/v0.2.0/examples/judge.rs)

Servers that receive many submissions with the same dependencies can also issue a verified import snapshot on the experimental branch. [Pinning verified imports](pinned-imports.md)

For custom shape rules a Lean worker can pass an `onGoal` callback to `Leck.workerMain`. It gets the checked theorem, its current import view, the caller's frozen goal and audited axioms. It may reject with a reason or return a derived goal and receipt. The driver releases the receipt only after the kernel witness succeeds. Existing module policy callbacks run at every target replay and can veto publication of a module record. A theorem mismatch has a separate lifecycle and preserves the module's previously established replay result.
