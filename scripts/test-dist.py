#!/usr/bin/env python3
"""Cross-platform end-to-end verification of a packaged Leck release archive."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from dist import MALACHITE, detect_target, package, worker_env  # noqa: E402


def check_source_bundle(package_dir: Path, scratch: Path) -> None:
    notice = (package_dir / "THIRD-PARTY.md").read_text(encoding="utf-8")
    assert "LGPL-3.0-only" in notice and "relink.toml" in notice
    with tarfile.open(package_dir / "source.tar.gz", "r:gz") as bundle:
        bundle.extractall(scratch, filter="data")
    source = scratch / "source"
    assert not list((source / "lean").rglob(".lake"))
    assert not (source / "kernel/Cargo.lock").exists()
    for file in ("Cargo.lock", "Cargo.toml", "kernel/Cargo.toml", "src/main.rs", "kernel/src/main.rs",
                 "kernel/src/lib.rs", "kernel/src/check/arithmetic.rs",
                 "lean/native/lakefile.lean", "lean/native/lake-manifest.json", "lean/native/nat_bytes.c"):
        assert (source / file).read_bytes() == (ROOT / file).read_bytes()
    args = ["cargo", "metadata", "--offline", "--features", "malachite", "--format-version", "1"]
    locked = json.loads(subprocess.check_output([*args, "--locked"], cwd=source))
    members = {p["name"]: p["version"] for p in locked["packages"]
               if p["id"] in locked["workspace_default_members"]}
    assert set(members) == {"leck", "leck-kernel"} and len(set(members.values())) == 1, members
    vendor = {p["name"]: p["version"] for p in locked["packages"] if p["name"] in MALACHITE}
    assert set(vendor) == MALACHITE, vendor
    for name, version in vendor.items():
        folder = f"{name}-{version}"
        for text in ("LGPL-3.0.txt", "GPL-3.0.txt"):
            license_file = package_dir / "licenses/crates" / folder / text
            assert license_file.read_bytes() == (ROOT / "licenses" / text).read_bytes()
        with (source / "vendor" / folder / "src/lib.rs").open("a", encoding="utf-8") as f:
            f.write("\n// Local change for the relinking test.\n")
    editable = json.loads(subprocess.check_output([*args, "--config", ".cargo/relink.toml"], cwd=source))
    patched = [p for p in editable["packages"] if p["name"] in MALACHITE]
    assert {p["name"] for p in patched} == MALACHITE
    for pkg in patched:
        name = pkg["name"]
        expected = source / "vendor" / f"{name}-{vendor[name]}" / "Cargo.toml"
        # macOS can expose the same directory via /var and /private/var.
        assert pkg["source"] is None and expected.samefile(pkg["manifest_path"]), (
            name, pkg["source"], pkg["manifest_path"], expected,
        )


def check_standalone(package_dir: Path, scratch: Path, exe: str, version: str) -> None:
    binary = package_dir / "bin" / f"leck-kernel{exe}"
    example = package_dir / "examples/pair-eta.ndjson"
    # Exercise the extracted file, with no Lean, Lake or installed checker on PATH.
    env = dict(os.environ, PATH=str(scratch))
    actual = subprocess.check_output([str(binary), "--version"], cwd=scratch, env=env, text=True)
    assert actual.strip() == f"leck-kernel {version}", actual
    args = [str(binary), "-j", "2", "--stats"]
    result = subprocess.run([*args, str(example)], cwd=scratch, env=env, text=True, capture_output=True)
    assert result.returncode == 0 and "checked " in result.stderr, result.stderr

    # Keep the input well-formed but supply the proposition as its own proof.
    lines = example.read_text(encoding="utf-8").splitlines()
    last = json.loads(lines[-1])
    last["thm"]["value"] = last["thm"]["type"]
    lines[-1] = json.dumps(last)
    invalid = scratch / "invalid.ndjson"
    invalid.write_text("\n".join(lines) + "\n", encoding="utf-8")
    result = subprocess.run([*args, str(invalid)], cwd=scratch, env=env, text=True, capture_output=True)
    assert result.returncode == 1 and "type mismatch" in result.stderr, result.stderr


def verify(assets_dir: Path | None) -> None:
    triple, exe, fmt = detect_target()
    version = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["workspace"]["package"]["version"]
    stem = f"leck-v{version}-{triple}"
    archive_name = f"{stem}.{fmt}"

    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        if assets_dir is None:
            assets = scratch / "assets"
            package(assets)
        else:
            assets = assets_dir.resolve()

        archive = assets / archive_name
        sha_file = assets / f"{archive_name}.sha256"
        expected_hash = sha_file.read_text(encoding="utf-8").strip().split()[0]
        with archive.open("rb") as fh:
            actual_hash = hashlib.file_digest(fh, "sha256").hexdigest()
        assert actual_hash == expected_hash, f"sha256 mismatch: {actual_hash} != {expected_hash}"

        if fmt == "zip":
            with zipfile.ZipFile(archive, "r") as zf:
                zf.extractall(scratch)
        else:
            with tarfile.open(archive, "r:gz") as tf:
                tf.extractall(scratch, filter="data")

        pkg_dir = scratch / stem
        check_standalone(pkg_dir, scratch, exe, version)
        check_source_bundle(pkg_dir, scratch)
        bin_dir = pkg_dir / "bin"
        leck_bin = bin_dir / f"leck{exe}"

        env = os.environ.copy()
        env["PATH"] = str(bin_dir) + os.pathsep + env.get("PATH", "")
        env["XDG_CACHE_HOME"] = str(scratch / "cache")
        env.pop("LECK_WORKER", None)
        env.pop("LECK_KERNEL", None)

        worker_version = subprocess.check_output(
            [str(bin_dir / f"leck-worker{exe}"), "version"], env=worker_env(), text=True, cwd=ROOT,
        ).strip()
        assert worker_version == subprocess.check_output(
            ["lean", "--githash"], cwd=ROOT, text=True, env=env,
        ).strip(), "worker and pinned Lean versions differ"

        got_ver = subprocess.check_output([str(leck_bin), "--version"], text=True, env=env).strip()
        assert got_ver == f"leck {version}", f"unexpected version: {got_ver}"

        spec_dir = pkg_dir / "examples" / "specification"
        store_dir = scratch / "store"

        # Verify leck auto-locates sibling leck-worker[.exe] AND (on Windows) Lean runtime DLLs!
        matched = json.loads(
            subprocess.check_output(
                [
                    str(leck_bin),
                    "match",
                    "+Lab.Proof",
                    "--theorem",
                    "Lab.answer",
                    "--expect",
                    "expected.txt",
                    "--context",
                    "+Lab.Spec",
                    "--goal-max-heartbeats",
                    "300000",
                    "--artifact-dir",
                    str(store_dir),
                    "--json",
                ],
                cwd=spec_dir,
                text=True,
                env=env,
            )
        )
        assert matched["schema_version"] == 2 and matched["matches_goal"] and matched["code"] == "matched"
        assert matched["goal_source"]["context"]["module"] == "Lab.Spec"
        assert matched["goal_source"]["limits"] == {"maxHeartbeats": 300000}

        other_txt = scratch / "other.txt"
        other_txt.write_text("0 = 1\n", encoding="utf-8")
        mismatch_proc = subprocess.run(
            [
                str(leck_bin),
                "match",
                "+Lab.Proof",
                "--theorem",
                "Lab.refutes",
                "--expect",
                str(other_txt),
                "--artifact-dir",
                str(store_dir),
                "--json",
            ],
            cwd=spec_dir,
            text=True,
            capture_output=True,
            env=env,
        )
        assert mismatch_proc.returncode == 1, f"expected exit 1, got {mismatch_proc.returncode}"
        refused = json.loads(mismatch_proc.stdout)
        assert refused["code"] == "goal_mismatch" and refused["module_outcome"] == "verified"
        assert refused["matches_goal"] is False

        subprocess.run([sys.executable, "prepare.py"], cwd=spec_dir, check=True, env=env)
        reused = json.loads(
            subprocess.check_output(
                [str(leck_bin), "verify", "--prepared", "proof.json", "--artifact-dir", str(store_dir), "--json"],
                cwd=spec_dir,
                text=True,
                env=env,
            )
        )
        assert reused["outcome"] == "verified" and all(m["state"] == "reused" for m in reused["modules"])

        independent = json.loads(subprocess.check_output(
            [str(leck_bin), "verify", "--prepared", "proof.json", "--artifact-dir", str(store_dir), "--json"],
            cwd=spec_dir, text=True, env=dict(env, LECK_KERNEL="independent"),
        ))
        assert independent["outcome"] == "verified" and independent["modules"]
        assert all(m["state"] == "replayed" for m in independent["modules"])
        assert {m["key"] for m in reused["modules"]}.isdisjoint(m["key"] for m in independent["modules"])

        goal_file = scratch / "standalone_goal.lean"
        goal_file.write_text("import Lab.Spec\n\nLab.IsZero ⟨0⟩\n", encoding="utf-8")
        issued_goal = json.loads(
            subprocess.check_output(
                [str(leck_bin), "goal", str(goal_file), "--artifact-dir", str(store_dir), "--json"],
                cwd=spec_dir,
                text=True,
                env=env,
            )
        )
        assert issued_goal["outcome"] == "verified" and issued_goal["code"] == "issued"
        assert issued_goal["goal_id"] and issued_goal["object"]
        matched_by_id = json.loads(
            subprocess.check_output(
                [
                    str(leck_bin),
                    "match",
                    "+Lab.Proof",
                    "--theorem",
                    "Lab.answer",
                    "--goal-id",
                    issued_goal["goal_id"],
                    "--artifact-dir",
                    str(store_dir),
                    "--json",
                ],
                cwd=spec_dir,
                text=True,
                env=env,
            )
        )
        assert matched_by_id["outcome"] == "verified" and matched_by_id["matches_goal"] is True
        print(f"[{triple}] Standalone accept/reject, offline sources, sha256, match, goal/goal-id and cache reuse passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("assets", nargs="?", type=Path, default=None)
    verify(parser.parse_args().assets)
