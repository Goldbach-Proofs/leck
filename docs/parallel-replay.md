# Parallel kernel replay

`--jobs` limits the number of modules in flight. `--threads-per-module` limits simultaneous kernel replay tasks **inside each module**. Both default to one. Use `leck verify +Main -j1 -t4 --fresh` to give a single fresh target up to four kernel threads while allowing verified imports to hit the cache. `inspect` and `match` accept both limits for the module-replay stage. The declaration audit follows the chosen theorem and reuses previously checked axiom summaries. Goal elaboration, checking the final witness and invoking a host policy are separate stages. In a resident session a controller can fix these limits per request while retaining the same pinned dependency handles. [Batch resource controls](batch.md#choosing-a-lifetime)

```mermaid
flowchart LR
    I["Checked imports"] --> A["Independent proof A"]
    I --> B["Independent proof B"]
    I --> C["Independent proof C"]
    I --> D["Independent proof D"]
    A --> E["Proof using A and B"]
    B --> E
    C --> F["Certificate"]
    D --> F
    E --> F
```

Leck derives declaration dependencies from the type and body in the compiled module. Structural declarations, mutual groups and their local prerequisites stay together. Tasks at the same level start from the same immutable kernel environment. The next level receives the declarations produced by successfully completed kernel tasks. A long chain of dependent theorems leaves little independent work for additional threads.

## Reproduce the measurement

With the pinned toolchain installed and `leck` on your path, run this from a source checkout on Linux:

```sh
python3 scripts/benchmark.py --runs 3 --output results.json
```

The sample contains 32 independent theorems. Checking each proof requires the kernel to reduce a depth-10 binary tree. The script builds the module once, warms its one import and forces a fresh target with `-j1`. It alternates one- and four-thread runs. Kernel time spans the first task starting to the last task finishing. Peak resident memory is the maximum reported by GNU time for the command and its children.

| Threads | Median kernel time | Median end-to-end time | Maximum observed overlap | Peak resident memory |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 449 ms | 1,173 ms | 1 | 463 MiB |
| 4 | 135 ms | 893 ms | 4 | 516 MiB |

Measurement on an Intel Core i7-13700KF under Ubuntu 24.04 on WSL2, using Lean 4.36.0. Each row summarizes three runs on the same input. Four threads gave a 3.3× kernel speedup and a 1.3× end-to-end speedup on this sample. The end-to-end column includes Lake startup, scanning and cache I/O. The regression suite checks for overlapping tasks on this workload without setting a machine-specific timing threshold.

```text
Median runs, milliseconds from the first kernel task
1 thread    0.00 ├─────────────────────────────────────────────┤ 448.84
4 threads   0.00 ├────────────┤                                  130.30
            0.00 ├────────────┤                                  130.58
            0.01 ├─────────────┤                                 134.79
            0.02 ├───────────┤                                   126.88
```

The report includes the start and end of every kernel task in monotonic nanoseconds, along with its declaration count. Each module also reports scheduling offsets in microseconds, so automation can distinguish simultaneous modules from simultaneous tasks inside one module. The output JSON from the benchmark retains the raw intervals for each run.

The release regression compares all nine combinations of 1, 2 and 4 jobs with 1, 2 and 4 threads per module against a serial run. It checks successful and rejected inputs, frozen goals, witnesses, ownership, axiom policy and module keys. Cold, warm and fresh-target runs must replay the expected modules. A four-branch graph with 32 independent proofs per branch runs at 4 × 4 and must produce the same witness and keys as serial replay while both levels of parallelism are observable. Separate barriers exercise two independent processes sharing a store. [Correctness matrix and contention test](https://github.com/Goldbach-Proofs/leck/blob/v0.3.1/tests/concurrency.py)
