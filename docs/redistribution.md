# Release components and relinking

Leck's own code is licensed under Apache-2.0. The `leck` and `leck-kernel`
executables in the release archives both statically link
[Malachite](https://github.com/mhogrefe/malachite) for large natural-number
operations in the optional Rust checker. The two libraries, `malachite-base`
and `malachite-nz`, are distributed under **LGPL-3.0-only**. Copyright © 2025
Mikhail Hogrefe and other contributors. Individual files carry additional
attributions, including those for code derived from GMP and FLINT.

Each binary archive contains the exact versions and full license texts in
`licenses/crates/malachite-*/` (GNU LGPL v3 and GNU GPL v3). `LICENSE` covers
Leck. Keep these notices and the matching `source.tar.gz` with the binaries
when redistributing this package. You may modify and replace Malachite,
relink Leck, and reverse engineer the combined work to debug such changes.

## Rebuild both Rust executables

Install Rust 1.89 or later and a native C toolchain. From the extracted
distribution, unpack the included source archive. It contains the application,
the locked Rust dependencies and the build configuration.

```sh
tar -xzf source.tar.gz
cd source
cargo build --offline --locked --release --features malachite
cargo build --offline --locked --release --features malachite --manifest-path kernel/Cargo.toml
```

To use your own changes, edit the library files under
`vendor/malachite-base-*/` or `vendor/malachite-nz-*/` and rebuild from
`source/` with the two libraries treated as local path dependencies.

```sh
cargo build --offline --release --features malachite --config .cargo/relink.toml
cargo build --offline --release --features malachite --config .cargo/relink.toml --manifest-path kernel/Cargo.toml
```

These commands update the two local lockfiles for the edited paths. Copy
`target/release/leck` and `kernel/target/release/leck-kernel` into the
distribution's `bin/` directory. On Windows, both filenames end in `.exe`.
Keep the matching `leck-worker` beside `leck`. The Lean worker runs in a
separate process and does not link Malachite. To rebuild it as well, install
the Lean version in `lean-toolchain` and run `lake build leck-worker`.

For a build without Malachite, omit `--features malachite` from the locked
build commands in an unmodified source bundle. Large integers then use
Dashu, distributed here under Apache-2.0. This is the default for Cargo,
including the `release` profile. Project verification with `leck` defaults
to Lean's official kernel with either arithmetic library. Use a fresh
artifact store after modifying a verification backend.
