#!/usr/bin/env python3
"""Package the Linux CLI, its matching worker and redistribution notices."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def output(*argv):
    return subprocess.check_output(argv, cwd=ROOT, text=True).strip()


def package(dest):
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        raise SystemExit("build the Linux x86-64 archive on a compatible host")
    metadata = json.loads(output("cargo", "metadata", "--locked", "--format-version", "1",
                                 "--filter-platform", "x86_64-unknown-linux-gnu"))
    project = next(p for p in metadata["packages"] if Path(p["manifest_path"]) == ROOT / "Cargo.toml")
    version = project["version"]
    archive_stem = f"leck-v{version}-x86_64-unknown-linux-gnu"
    subprocess.run(["cargo", "build", "--release", "--locked"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "leck-worker"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as work:
        tree = Path(work) / archive_stem
        (tree / "bin").mkdir(parents=True)
        for file in (ROOT / "target/release/leck", ROOT / ".lake/build/bin/leck-worker"):
            target = tree / "bin" / file.name
            shutil.copy2(file, target)
            subprocess.run(["strip", "--strip-debug", target], check=True)
        if output(tree / "bin/leck", "--version") != "leck " + version:
            raise RuntimeError("binary version differs from Cargo package")
        if output(tree / "bin/leck-worker", "version") != output("lean", "--githash"):
            raise RuntimeError("worker toolchain differs from project")
        capabilities = json.loads(output(tree / "bin/leck-worker", "capabilities"))
        required = {"protocol": 1, "theoremQueries": 2, "policy": False, "goalPolicy": False,
                    "goalApplications": 1, "goalLimits": 1}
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
            shutil.copy2(lean / file, notices / "lean" / file)
        rust = Path(output("rustc", "--print", "sysroot")) / "share/doc/rust"
        shutil.copytree(rust / "licenses", notices / "rust")
        shutil.copy2(rust / "COPYRIGHT-library.html", notices / "rust")
        for pkg in metadata["packages"]:
            if not pkg["source"]:
                continue
            directory = Path(pkg["manifest_path"]).parent
            files = [p for p in directory.iterdir() if p.is_file() and
                     p.name.upper().startswith(("LICENSE", "COPYING", "NOTICE", "UNLICENSE"))]
            if not files:
                raise RuntimeError("missing redistribution notice for " + pkg["name"])
            location = notices / "crates" / (pkg["name"] + "-" + pkg["version"])
            location.mkdir(parents=True)
            for file in files:
                shutil.copy2(file, location / file.name)
        dest.mkdir(parents=True, exist_ok=True)
        archive = dest / (tree.name + ".tar.gz")
        with archive.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w|") as tar:
                for p in [tree, *sorted(tree.rglob("*"))]:
                    info = tar.gettarinfo(str(p), str(p.relative_to(tree.parent)))
                    info.uid = info.gid = info.mtime = 0
                    info.uname = info.gname = ""
                    info.mode = 0o755 if p.is_dir() or p.parent == tree / "bin" else 0o644
                    if p.is_file():
                        with p.open("rb") as src:
                            tar.addfile(info, src)
                    else:
                        tar.addfile(info)
        with archive.open("rb") as src:
            digest = hashlib.file_digest(src, "sha256").hexdigest()
        (dest / (archive.name + ".sha256")).write_text(f"{digest}  {archive.name}\n")
        print(archive, digest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    package(parser.parse_args().output.resolve())
