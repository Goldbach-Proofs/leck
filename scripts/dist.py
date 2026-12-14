#!/usr/bin/env python3
"""Package Leck, its matching Lean worker, the standalone Rust kernel and notices."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def detect_target():
    sys_name = platform.system()
    mach = platform.machine().lower()
    if sys_name == "Linux" and mach in ("x86_64", "amd64"):
        return "x86_64-unknown-linux-gnu", "", "tar.gz"
    if sys_name == "Windows" and mach in ("x86_64", "amd64"):
        return "x86_64-pc-windows-msvc", ".exe", "zip"
    if sys_name == "Darwin" and mach in ("arm64", "aarch64"):
        return "aarch64-apple-darwin", "", "tar.gz"
    if sys_name == "Darwin" and mach in ("x86_64", "amd64"):
        return "x86_64-apple-darwin", "", "tar.gz"
    raise SystemExit(f"unsupported release host: {(sys_name, mach)!r}")


def output(*argv, env=None):
    return subprocess.check_output(argv, cwd=ROOT, text=True, env=env).strip()


def worker_env():
    env = os.environ.copy()
    if platform.system() == "Windows":
        lean_bin = str(Path(output("lean", "--print-prefix")) / "bin")
        env["PATH"] = lean_bin + os.pathsep + env.get("PATH", "")
    return env


def strip_binary(target: Path):
    sys_name = platform.system()
    if sys_name == "Windows":
        return
    strip_bin = shutil.which("strip")
    if not strip_bin:
        return
    flag = "-x" if sys_name == "Darwin" else "--strip-debug"
    subprocess.run([strip_bin, flag, str(target)], check=True)


def write_tar_gz(tree: Path, archive: Path):
    with archive.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w|") as tar:
            for p in [tree, *sorted(tree.rglob("*"))]:
                info = tar.gettarinfo(str(p), str(p.relative_to(tree.parent).as_posix()))
                info.uid = info.gid = info.mtime = 0
                info.uname = info.gname = ""
                info.mode = 0o755 if p.is_dir() or p.parent == tree / "bin" else 0o644
                if p.is_file():
                    with p.open("rb") as src:
                        tar.addfile(info, src)
                else:
                    tar.addfile(info)


def write_zip(tree: Path, archive: Path):
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for p in sorted(tree.rglob("*")):
            if not p.is_file():
                continue
            arcname = p.relative_to(tree.parent).as_posix()
            zi = zipfile.ZipInfo(filename=arcname, date_time=(1980, 1, 1, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = (0o755 if p.parent == tree / "bin" else 0o644) << 16
            zf.writestr(zi, p.read_bytes())


# This feature is a property of our binary distribution. Cargo's default
# features stay empty for library users and ordinary local builds.
RELEASE_FEATURES = "malachite"
MALACHITE = {"malachite-base", "malachite-nz"}


def archive_sources(tree: Path, crates: dict[str, str]):
    """Ship the exact Rust application and an offline, editable dependency tree."""
    if crates.keys() != MALACHITE:
        raise RuntimeError(f"unexpected Malachite dependency set: {crates}")
    source = tree.parent / "source"
    source.mkdir()
    for name in ("Cargo.lock", "Cargo.toml", "kernel/Cargo.lock", "kernel/Cargo.toml",
                 "LICENSE", "README.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "lean/native/lake-manifest.json", "lean/native/nat_bytes.c",
                 "scripts/dist.py", "scripts/test-dist.py", "docs/redistribution.md",
                 "docs/independent-kernel.md"):
        dst = source / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, dst)
    for folder, pattern in (("src", "*.rs"), ("kernel/src", "*.rs"), ("kernel/tests", "*.rs"),
                            ("kernel/src/input/fixtures", "*.ndjson"), ("lean", "*.lean")):
        for src in (ROOT / folder).rglob(pattern):
            if ".lake" in src.relative_to(ROOT).parts:
                continue
            dst = source / src.relative_to(ROOT)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
    shutil.copytree(ROOT / "licenses", source / "licenses")
    subprocess.run(["cargo", "vendor", "--locked", "--sync", "kernel/Cargo.toml",
                    "--versioned-dirs", "--respect-source-config",
                    str(source / "vendor")], cwd=ROOT, stdout=subprocess.DEVNULL, check=True)
    config = source / ".cargo"
    config.mkdir()
    (config / "config.toml").write_text(
        '[source.crates-io]\nreplace-with = "bundled"\n[source.bundled]\ndirectory = "vendor"\n',
        encoding="utf-8",
    )
    # Treat just the two libraries as editable path dependencies on request.
    # This leaves Cargo's normal checksum verification in place for other crates.
    lines = ["[patch.crates-io]"]
    for crate, version in sorted(crates.items()):
        folder = f"vendor/{crate}-{version}"
        if not (source / folder / "src/lib.rs").is_file():
            raise RuntimeError(f"missing library source: {folder}")
        lines.append(f'{crate} = {{ path = "{folder}" }}')
    (config / "relink.toml").write_text("\n".join(lines) + "\n", encoding="utf-8")
    write_tar_gz(source, tree / "source.tar.gz")


def crate_notices(notices: Path, packages: list[dict]) -> dict[str, str]:
    crates = {}
    for pkg in packages:
        if not pkg["source"]:
            continue
        name, version = pkg["name"], pkg["version"]
        directory = Path(pkg["manifest_path"]).parent
        files = [p for p in directory.iterdir() if p.is_file() and
                 p.name.upper().startswith(("LICENSE", "COPYING", "NOTICE", "UNLICENSE"))]
        # These registry archives omit license texts. Check the SPDX expression
        # before adding them and retain all upstream notices (including ibig).
        if name in MALACHITE:
            if pkg["license"] != "LGPL-3.0-only" or name in crates:
                raise RuntimeError(f"review the license and version of {name}")
            crates[name] = version
            files.extend([ROOT / "licenses/LGPL-3.0.txt", ROOT / "licenses/GPL-3.0.txt"])
        elif name in {"dashu-base", "dashu-int"} and pkg["license"] == "MIT OR Apache-2.0":
            files.append(ROOT / "LICENSE")
        if not files:
            raise RuntimeError(f"missing redistribution notice for {name}")
        location = notices / "crates" / f"{name}-{version}"
        location.mkdir(parents=True)
        for file in files:
            shutil.copy2(file, location / file.name)
    return crates


def package(dest):
    triple, exe, fmt = detect_target()
    # The CLI links the kernel library. The standalone binary has its own
    # manifest, lockfile and release profile. Cover both dependency graphs.
    packages = {}
    for manifest in ("Cargo.toml", "kernel/Cargo.toml"):
        options = ["--manifest-path", manifest, "--locked", "--features", RELEASE_FEATURES]
        metadata = json.loads(output("cargo", "metadata", "--format-version", "1",
                                     "--filter-platform", triple, *options))
        packages.update((p["id"], p) for p in metadata["packages"])
        subprocess.run(["cargo", "build", "--release", *options], cwd=ROOT, check=True)
    project = next(p for p in packages.values() if Path(p["manifest_path"]).resolve() == (ROOT / "Cargo.toml").resolve())
    version = project["version"]
    archive_stem = f"leck-v{version}-{triple}"
    subprocess.run(["lake", "build", "leck-worker"], cwd=ROOT, check=True)
    w_env = worker_env()
    with tempfile.TemporaryDirectory() as work:
        tree = Path(work) / archive_stem
        (tree / "bin").mkdir(parents=True)
        for file in (ROOT / f"target/release/leck{exe}", ROOT / f".lake/build/bin/leck-worker{exe}",
                     ROOT / f"kernel/target/release/leck-kernel{exe}"):
            target = tree / "bin" / file.name
            shutil.copy2(file, target)
            strip_binary(target)
        leck_bin = tree / "bin" / f"leck{exe}"
        kernel_bin = tree / "bin" / f"leck-kernel{exe}"
        worker_bin = tree / "bin" / f"leck-worker{exe}"
        if output(str(leck_bin), "--version") != "leck " + version:
            raise RuntimeError("binary version differs from Cargo package")
        if output(str(kernel_bin), "--version") != "leck-kernel " + version:
            raise RuntimeError("standalone kernel version differs from Leck")
        if output(str(worker_bin), "version", env=w_env) != output("lean", "--githash"):
            raise RuntimeError("worker toolchain differs from project")
        capabilities = json.loads(output(str(worker_bin), "capabilities", env=w_env))
        required = {"protocol": 1, "independentKernel": 1, "theoremQueries": 2, "policy": False, "goalPolicy": False,
                    "goalApplications": 1, "goalLimits": 1, "goalCommand": 1, "goalEnvSnapshot": 1}
        for key, expected in required.items():
            actual = capabilities.get(key)
            if type(actual) is not type(expected) or actual != expected:
                raise RuntimeError(f"release worker must report {key}={expected!r}, got {actual!r}")
        for file in ("LICENSE", "README.md", "lean-toolchain"):
            shutil.copy2(ROOT / file, tree / file)
        shutil.copytree(ROOT / "docs", tree / "docs")
        # Ship the runnable quick-start inputs alongside the guides. Build outputs and stores
        # can be present in a maintainer's checkout and must never enter a release archive.
        examples = tree / "examples"
        examples.mkdir()
        shutil.copy2(ROOT / "kernel/src/input/fixtures/pair-eta.ndjson", examples)
        for name in ("AxiomPolicy.lean", "Policy.lean", "judge.rs"):
            shutil.copy2(ROOT / "examples" / name, examples / name)
        spec = Path("examples/specification")
        for name in ("Lab.lean", "Lab/Spec.lean", "Lab/Proof.lean", "lean-toolchain", "lakefile.toml",
                     "expected.txt", "prepare.py", "requests.jsonl"):
            target = tree / spec / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / spec / name, target)
        diamond = Path("tests/fixtures/diamond")
        for src in sorted((ROOT / diamond / "Diamond").glob("*.lean")):
            target = tree / diamond / "Diamond" / src.name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, target)
        for name in ("lean-toolchain", "lakefile.toml"):
            shutil.copy2(ROOT / diamond / name, tree / diamond / name)
        notices = tree / "licenses"
        lean = Path(output("lean", "--print-prefix"))
        (notices / "lean").mkdir(parents=True)
        for file in ("LICENSE", "LICENSES"):
            src_lic = lean / file
            if src_lic.is_file():
                shutil.copy2(src_lic, notices / "lean" / file)
        rust = Path(output("rustc", "--print", "sysroot")) / "share/doc/rust"
        if (rust / "licenses").is_dir():
            shutil.copytree(rust / "licenses", notices / "rust")
        else:
            (notices / "rust").mkdir(parents=True, exist_ok=True)
        for name in ("COPYRIGHT-library.html", "COPYRIGHT.html", "LICENSE-APACHE", "LICENSE-MIT"):
            src_r = rust / name
            if src_r.is_file():
                shutil.copy2(src_r, notices / "rust" / name)
        crates = crate_notices(notices, list(packages.values()))
        shutil.copy2(ROOT / "docs/redistribution.md", tree / "THIRD-PARTY.md")
        archive_sources(tree, crates)
        dest.mkdir(parents=True, exist_ok=True)
        archive = dest / f"{tree.name}.{fmt}"
        if fmt == "zip":
            write_zip(tree, archive)
        else:
            write_tar_gz(tree, archive)
        with archive.open("rb") as src:
            digest = hashlib.file_digest(src, "sha256").hexdigest()
        (dest / (archive.name + ".sha256")).write_text(f"{digest}  {archive.name}\n", encoding="utf-8")
        print(archive, digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    package(parser.parse_args().output.resolve())
