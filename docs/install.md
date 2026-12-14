# Installing Leck

## Standalone Rust checker

The [release archives](#release-archives) include `leck-kernel` starting with
v0.5.0. Run `./bin/leck-kernel --stats examples/pair-eta.ndjson` from the
unpacked directory. Checking a Lean NDJSON export needs no Lean, Lake or Leck
worker at runtime.

To build just the checker from source, install Rust 1.89 or newer and a C
compiler for the allocator, then run these commands from the repository root.

```sh
cargo install --locked --path kernel
leck-kernel --help
```

The default build uses Dashu. Add `--features malachite` to select the same
large-integer arithmetic as the Arena workflow. See [relinking and licenses](redistribution.md).

## Project verifier from source

Install Rust 1.89+, a C compiler and [Elan](https://github.com/leanprover/elan). Select the repository's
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
cargo build --release --locked
cargo build --release --locked --manifest-path kernel/Cargo.toml
$env:LECK_WORKER = (Resolve-Path -LiteralPath .\.lake\build\bin\leck-worker.exe).Path
$env:PATH = "$PWD\target\release;$PWD\kernel\target\release;$env:PATH"
leck --version
leck-kernel --version
```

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
