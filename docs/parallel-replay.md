# Parallel kernel replay

`--jobs` limits the number of modules in flight. `--threads-per-module` limits simultaneous kernel replay tasks **inside each module**. Both default to one. Use `leck +Main -j1 -t4 --fresh` to give a single fresh target up to four kernel threads while allowing verified imports to hit the cache.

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

| Threads | Median kernel time | Maximum observed overlap | Peak resident memory |
| ---: | ---: | ---: | ---: |
| 1 | 456 ms | 1 | 449 MiB |
| 4 | 133 ms | 4 | 491 MiB |

Measurement on an Intel Core i7-13700KF under Ubuntu 24.04 on WSL2, using Lean 4.36.0. Each row summarizes three runs on the same input. The four-thread kernel time was 3.4 times faster on this sample. Lake startup, scanning and cache I/O are outside that timing.

```text
Median runs, milliseconds from the first kernel task
1 thread    0.00 ├─────────────────────────────────────────────┤ 455.78
4 threads   0.00 ├────────────┤                                  128.98
            0.12 ├────────────┤                                  130.83
            0.11 ├────────────┤                                  129.10
            0.08 ├─────────────┤                                 133.41
```

The report includes the start and end of every kernel task in monotonic nanoseconds, along with its declaration count. Each module also reports scheduling offsets in microseconds, so automation can distinguish simultaneous modules from simultaneous tasks inside one module. The output JSON from the benchmark retains the raw intervals for each run.
