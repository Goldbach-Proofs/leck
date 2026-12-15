# Installing Leck

For the fastest Rust replay, [build on the target machine](#project-verifier-from-source).
Use a [release archive](#release-archives) for a mixed fleet or a quick trial.
Both include the CLI, the Lean worker and the standalone Rust checker.

Both Rust packages support Rust **1.99** and newer. With [rustup](https://rustup.rs/),
this checkout selects the exact compiler in `rust-toolchain.toml` for local builds,
CI and releases.

## Standalone Rust checker

The [release archives](#release-archives) include `leck-kernel` starting with
v0.5.0. Run `./bin/leck-kernel --stats examples/pair-eta.ndjson` from the
unpacked directory. Checking a Lean NDJSON export needs no Lean, Lake or Leck
worker at runtime.

To build just the checker from source, install Rust and a C
compiler for the allocator, then run these commands from the repository root.

```sh
cargo install --locked --path kernel --features malachite
leck-kernel --help
```

Omit `--features malachite` to use Dashu. See [relinking and licenses](redistribution.md).

## Project verifier from source

Install Rust, a C compiler and [Elan](https://github.com/leanprover/elan). Select the repository's
[Lean toolchain](../lean-toolchain) in the project you plan to check.
Build the CLI and worker from the same revision. On Linux and macOS, run
the installer from the repository root.

```sh
./scripts/install.sh "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
leck --version
leck-kernel --version
```

On Windows, build from the repository root in PowerShell. The CLI looks for
the worker beside its own executable. Set `LECK_WORKER` when they are in
separate directories.

```powershell
lake build leck-worker
cargo build --release --locked --features malachite
$env:LECK_WORKER = (Resolve-Path -LiteralPath .\.lake\build\bin\leck-worker.exe).Path
$env:PATH = "$PWD\target\release;$env:PATH"
leck --version
leck-kernel --version
```

## Build options

From the repository root, `cargo build --release` builds both `leck` and
`leck-kernel` in `target/release/`. Add `-p leck-kernel` for just the
standalone checker. Both packages share a version, one `Cargo.lock` and
the same release profile. Lake builds the Lean worker separately.

| Build | CPU | Large integers |
| --- | --- | --- |
| `cargo build --release` | Build host | Dashu |
| `cargo build --release --features malachite` or `./scripts/install.sh` | Build host | Malachite |
| [Release archive](#release-archives) | Platform baseline | Malachite |

The CLI embeds the Rust kernel. Rebuilding only `leck-kernel` affects the
standalone export checker. Rebuild `leck` to speed up `verify`, `inspect`
and `match` with `LECK_KERNEL=independent`. The default project backend
remains Lean's official kernel.

The repository's `.cargo/config.toml` selects
[`target-cpu=native`](https://doc.rust-lang.org/rustc/codegen-options/index.html#target-cpu)
for Rust code and its dependencies. A consuming SDK project controls
its own build flags. Explicit [Cargo rustflags](https://doc.rust-lang.org/cargo/reference/config.html#buildrustflags)
override the checkout default. Set `RUSTFLAGS=""` for a portable local
build or when cross-compiling with Cargo. Unset `CARGO_ENCODED_RUSTFLAGS` first if set.

For CI workers, install once per host or group of identical CPUs. Use a
fresh build directory if you move the checkout to a different CPU. Keep
the matching Lean worker with the CLI.

### Building a release archive

The [release workflow](https://github.com/Goldbach-Proofs/leck/blob/main/.github/workflows/release.yml) runs the same
packager and smoke tests on Linux, macOS and Windows. To run them locally
with Python 3.12+ from the repository root, use

```sh
python3 scripts/dist.py dist
python3 scripts/test-dist.py dist
```

The installer builds under `target/install/`. Packaging builds both Rust
binaries under `target/dist/` with the platform's default CPU flags.
The archive includes [licenses and offline rebuild sources](redistribution.md).

## Release archives

Download the [archive and matching SHA-256 file](https://github.com/Goldbach-Proofs/leck/releases/latest)
for your platform into an empty directory. Verify the archive before extracting it.

| Platform | Archive suffix |
| --- | --- |
| Linux x86-64 | `x86_64-unknown-linux-gnu.tar.gz` |
| macOS on Apple silicon | `aarch64-apple-darwin.tar.gz` |
| Windows x86-64 | `x86_64-pc-windows-msvc.zip` |

### Linux and macOS

Use Bash. On macOS, use `shasum -a 256 -c` for the checksum.

```bash
if command -v sha256sum >/dev/null; then
  sha256sum -c leck-v*.tar.gz.sha256
else
  shasum -a 256 -c leck-v*.tar.gz.sha256
fi || exit 1
tar -xzf leck-v*.tar.gz
install -d "$HOME/.local/bin"
install -m 755 ./leck-v*/bin/{leck,leck-worker,leck-kernel} "$HOME/.local/bin/"
export PATH="$HOME/.local/bin:$PATH"
leck --version
leck-kernel --version
```

### Windows

Run in PowerShell. The path change applies to this session.

```powershell
$archive = Get-Item .\leck-v*-x86_64-pc-windows-msvc.zip
$expected = (Get-Content -LiteralPath "$($archive.FullName).sha256" -Raw).Split(' ')[0]
if ((Get-FileHash -LiteralPath $archive.FullName -Algorithm SHA256).Hash -ne $expected) {
    throw "Archive checksum mismatch"
}
Expand-Archive -LiteralPath $archive.FullName -DestinationPath .\leck
$env:PATH = "$((Resolve-Path .\leck\leck-v*\bin).Path);$env:PATH"
leck --version
leck-kernel --version
```

[Kernel selection](independent-kernel.md) · [Project example](../README.md#check-one-theorem-against-an-independent-specification) · [Distribution and relinking](redistribution.md)
