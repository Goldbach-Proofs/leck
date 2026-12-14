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

The pinned Lean worker reads the compiled module and sends its local declarations
and the required portion of its verified imports to Rust. Rust must successfully
replay the declarations before the worker can use them. A rejection, an
unsupported construct or a broken connection cannot trigger a successful
fallback to a different checker. Lean still prepares propositions, matches the
theorem and runs policies. The worker, toolchain, foundations and trusted
artifact store remain part of the trust boundary.

The two backends use distinct replay keys. `--fresh` rechecks the selected
module and allows verified imports to be reused. Start with an empty
`--artifact-dir` to measure a cold run. Use a new store when experimenting
with changes to the verifier.

## Check a Lean export

The standalone checker reads an NDJSON export and does not start Lake or a
Lean worker. Its process includes decoding and checking.

```sh
cargo build --release --locked --manifest-path kernel/Cargo.toml
kernel/target/release/leck-kernel --jobs 4 --stats example.ndjson
```

Only exit code 0 means success. Code 1 indicates invalid input, 2 an
unsupported input or invocation, and 3 an internal error. An interrupted
process has no successful result. The export checker cannot establish which
problem the author intended to solve. Use `leck match` with an independent
specification when that matters.

## Large natural numbers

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
