# Installing Leck

## Standalone Rust checker

Build `leck-kernel` from the repository root with Rust 1.89 or newer and a C
compiler for the allocator. The standalone binary accepts a Lean NDJSON
export. It has no runtime dependency on Lean, Lake, or the Leck worker.

```sh
cargo install --locked --path kernel
leck-kernel --help
```

The default build uses Dashu. Add `--features malachite` to select the same
large-integer arithmetic as the Arena workflow. See [relinking and licenses](redistribution.md).

## Project verifier from source

To try the independent backend, use a checkout that contains `kernel/`. Install
[Elan](https://github.com/leanprover/elan) and select the repository's
[Lean toolchain](../lean-toolchain) in the project you plan to check.
Build the CLI and worker from the same revision.

```sh
./scripts/install.sh "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
leck --version
```

For a local build without installing, run `lake build leck-worker` and
`cargo build --release --locked`. The CLI is `target/release/leck` and the
worker is `.lake/build/bin/leck-worker`. Set `LECK_WORKER` to the worker's
absolute path if the executables are in separate directories. On Windows,
include the `.exe` suffix.

The [v0.4.2 release](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.4.2)
predates the independent kernel. The release archive installs the project CLI
and its worker. Build the standalone checker separately.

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
install -m 755 ./leck-v*/bin/{leck,leck-worker} "$HOME/.local/bin/"
export PATH="$HOME/.local/bin:$PATH"
leck --version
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
```

[Kernel selection](independent-kernel.md) · [Project example](../README.md#check-a-submission) · [Distribution and relinking](redistribution.md)
