#!/usr/bin/env python3
"""Cross-platform end-to-end verification of a packaged Leck release archive."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from dist import detect_target, package  # noqa: E402


def verify(assets_dir: Path | None) -> None:
    triple, exe, fmt = detect_target()
    version = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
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
        bin_dir = pkg_dir / "bin"
        leck_bin = bin_dir / f"leck{exe}"
        worker_bin = bin_dir / f"leck-worker{exe}"
        if platform.system() != "Windows":
            os.chmod(leck_bin, 0o755)
            os.chmod(worker_bin, 0o755)

        env = os.environ.copy()
        env["PATH"] = str(bin_dir) + os.pathsep + env.get("PATH", "")
        env["XDG_CACHE_HOME"] = str(scratch / "cache")
        env.pop("LECK_WORKER", None)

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
        print(f"[{triple}] Packaged binaries, sha256, scoped match, goal/goal-id, refusal, and cache reuse passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("assets", nargs="?", type=Path, default=None)
    verify(parser.parse_args().assets)
