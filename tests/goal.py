"""Exercise `leck goal`, `leck goal warm`, `goal-env` snapshots, and `leck match --goal-id`."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

from integration import CLI, FIXTURE, ROOT, WORKER, binding, command


def run_goal(args, cwd, env=None, status=0):
    out = command([CLI, "goal", *args, "--json"], cwd, env=env, status=status)
    report = json.loads(out)
    expected = {0: "verified", 1: "rejected", 2: "incomplete"}[status]
    assert report["outcome"] == expected, report
    return report


def chmod_tree(path: Path, dir_mode: int, file_mode: int) -> None:
    if os.name != "posix":
        return
    for root, dirs, files in os.walk(path, topdown=False):
        for name in files:
            os.chmod(Path(root) / name, file_mode)
        for name in dirs:
            os.chmod(Path(root) / name, dir_mode)
    os.chmod(path, dir_mode)


def suite(tmp: Path) -> None:
    store = tmp / "store"
    scratch = tmp / "scratch"
    scratch.mkdir()
    sysroot = Path(command(["lean", "--print-prefix"], ROOT).strip())

    # 1. CLI help & basic Init-only goals without any Lake project.
    help_text = command([CLI, "goal", "--help"], scratch)
    assert "goal-env-dir" in help_text and "search-path" in help_text and "baseline-identity" in help_text
    match_help = command([CLI, "match", "--help"], scratch)
    assert "--goal-id" in match_help and "--expect" in match_help

    stmt = scratch / "basic.lean"
    stmt.write_text("∀ n : Nat, n + 0 = n\n", encoding="utf-8")
    first = run_goal([stmt, "--artifact-dir", store, "--toolchain-dir", sysroot], scratch)
    assert first["code"] == "issued" and first["imports"] == ["Init"] and first["explicit_imports"] == []
    assert first["goal_id"] and first["object"] and not first["goal_cache_hit"]
    assert not first["env_snapshot_hit"] and first["env_snapshot_fallback_reason"] == "unsupported_imports"
    assert first["statement_sha256"] == hashlib.sha256(stmt.read_bytes()).hexdigest()

    again = run_goal([stmt, "--artifact-dir", store, "--toolchain-dir", sysroot], scratch)
    assert again["goal_cache_hit"] is True and again["goal_id"] == first["goal_id"] and again["object"] == first["object"]

    fresh = run_goal([stmt, "--artifact-dir", store, "--toolchain-dir", sysroot, "--fresh"], scratch)
    assert fresh["goal_cache_hit"] is False and fresh["goal_id"] == first["goal_id"] and fresh["object"] == first["object"]

    # File literally named `warm` must work when addressed as `./warm`.
    warm_file = scratch / "warm"
    warm_file.write_text("False\n", encoding="utf-8")
    false_goal = run_goal(["./warm", "--artifact-dir", store, "--toolchain-dir", sysroot], scratch)
    assert false_goal["code"] == "issued" and false_goal["goal_id"] and false_goal["object"]

    # Polymorphic let, pattern matching, and recursive let rec.
    for name, body in [
        ("poly_let.lean", "let f := @id; True\n"),
        ("match_term.lean", "∀ x : Option Nat, (match x with | some n => n = n | none => True)\n"),
        ("let_rec.lean", "let rec f : List Nat → Nat\n  | [] => 0\n  | _ :: xs => (f xs).succ\n∀ xs, f xs = f xs\n"),
        ("tactic_term.lean", "(⟨1, by decide⟩ : Fin 3).val = 1\n"),
    ]:
        p = scratch / name
        p.write_text(body, encoding="utf-8")
        r = run_goal([p, "--artifact-dir", store, "--toolchain-dir", sysroot], scratch)
        assert r["code"] == "issued" and r["goal_id"] and r["object"], (name, r)

    # 2. Definite proposition errors (exit 1) vs incomplete resource/import errors (exit 2).
    for name, body in [
        ("non_prop_expr.lean", "1 + 1\n"),
        ("non_prop_type.lean", "Nat\n"),
        ("type_err.lean", "∀ n : Nat, n = True\n"),
        ("empty.lean", "   \n-- only comment\n"),
        ("header_only.lean", "import Init\n\n"),
        ("module_kw.lean", "module\nimport Init\nTrue\n"),
        ("prelude_kw.lean", "prelude\nTrue\n"),
        ("trailing_cmd.lean", "True\ntheorem smuggled : True := True.intro\n"),
    ]:
        p = scratch / name
        p.write_text(body, encoding="utf-8")
        r = run_goal([p, "--artifact-dir", store, "--toolchain-dir", sysroot], scratch, status=1)
        assert r["code"] == "goal_error" and r["reason"], (name, r)

    missing_imp = scratch / "missing_imp.lean"
    missing_imp.write_text("import NoSuchModule.DoesNotExist\n\nTrue\n", encoding="utf-8")
    r_miss = run_goal([missing_imp, "--artifact-dir", store, "--toolchain-dir", sysroot], scratch, status=2)
    assert r_miss["code"] == "import_error" and "NoSuchModule" in r_miss["reason"], r_miss

    tight = scratch / "tight.lean"
    tight.write_text(" ∧ ".join(["True"] * 80) + "\n", encoding="utf-8")
    r_hb = run_goal([tight, "--artifact-dir", store, "--toolchain-dir", sysroot, "--goal-max-heartbeats", "1"],
                    scratch, status=2)
    assert r_hb["code"] == "resource_exhausted" and "heartbeat" in r_hb["reason"].lower(), r_hb

    deep = scratch / "deep.lean"
    deep.write_text(" ∧ ".join(["True"] * 320) + "\n", encoding="utf-8")
    r_rec = run_goal([deep, "--artifact-dir", store, "--toolchain-dir", sysroot], scratch, status=2)
    assert r_rec["code"] == "resource_exhausted" and "recursion" in r_rec["reason"].lower(), r_rec
    r_rec_ok = run_goal([deep, "--artifact-dir", store, "--toolchain-dir", sysroot, "--goal-max-rec-depth", "2048"],
                        scratch, status=0)
    assert r_rec_ok["code"] == "issued" and r_rec_ok["goal_id"]

    non_utf8 = scratch / "bad_utf8.lean"
    non_utf8.write_bytes(b"\xff\xfe")
    r_utf8 = run_goal([non_utf8, "--artifact-dir", store, "--toolchain-dir", sysroot], scratch, status=2)
    assert r_utf8["code"] == "setup_error"

    # 3. Commented multi-line multi-import header, diagnostic line preservation,
    #    community .olean cache invalidation, and `leck match --goal-id`.
    lab = tmp / "lab"
    lab_store = tmp / "lab-store"
    shutil.copytree(ROOT / "examples/specification", lab, ignore=shutil.ignore_patterns(".lake", "store"))
    command(["lake", "build", "+Lab.Proof:olean"], lab)

    # First check Init goal compatibility between `match --expect` and `leck goal` in the same store.
    init_prop = tmp / "init_compat.txt"
    init_prop.write_text("¬ (0 = 1)\n", encoding="utf-8")
    via_expect = json.loads(command([CLI, "match", "+Lab.Proof", "--theorem", "Lab.refutes",
                                     "--expect", init_prop, "--artifact-dir", lab_store, "--json"], lab))
    assert via_expect["matches_goal"] is True
    via_goal = run_goal([init_prop, "--artifact-dir", lab_store, "--toolchain-dir", sysroot], scratch)
    assert via_goal["goal_cache_hit"] is True and via_goal["goal_id"] == via_expect["goal"]
    via_id = json.loads(command([CLI, "match", "+Lab.Proof", "--theorem", "Lab.refutes",
                                 "--goal-id", via_goal["goal_id"], "--artifact-dir", lab_store, "--json"], lab))
    assert via_id["matches_goal"] is True and via_id["goal"] == via_expect["goal"]

    # Mutual exclusion between --expect and --goal-id.
    bad_cli = subprocess.run([CLI, "match", "+Lab.Proof", "--theorem", "Lab.refutes",
                              "--expect", str(init_prop), "--goal-id", via_goal["goal_id"]],
                             cwd=lab, text=True, capture_output=True)
    assert bad_cli.returncode == 2 and not bad_cli.stdout

    # Scoped project goal via zero-lake `--search-path` and commented header.
    spec_goal = scratch / "spec_goal.lean"
    lf_body = "Lab.IsZero ⟨0⟩\n".encode("utf-8")
    spec_goal.write_bytes(
        b"-- leading comment\n"
        b"/- nested /- block -/\n"
        b"   comment -/\n"
        b"import Lab.Spec\n\n" + lf_body
    )
    lab_lib = lab / ".lake/build/lib/lean"
    issued_spec = run_goal([spec_goal, "--artifact-dir", lab_store, "--toolchain-dir", sysroot,
                            "--search-path", lab_lib, "--worker", WORKER], scratch)
    assert issued_spec["statement_sha256"] == hashlib.sha256(lf_body).hexdigest()
    assert issued_spec["imports"] == ["Lab.Spec"] and issued_spec["explicit_imports"] == ["Lab.Spec"]
    assert ["Lab.IsZero", "Lab.Spec"] in issued_spec["goal_references"]

    # Project discovery must work on native Windows. Shadow printenv on POSIX
    # so this also catches accidental reliance on the utility in Linux CI.
    env = os.environ.copy()
    if os.name == "posix":
        printenv = scratch / "printenv"
        printenv.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
        printenv.chmod(0o755)
        env["PATH"] = str(scratch) + os.pathsep + env["PATH"]
    discovered = run_goal([spec_goal, "--artifact-dir", tmp / "discovered-store",
                           "--toolchain-dir", lab], scratch, env=env)
    assert discovered["goal_id"] == issued_spec["goal_id"] and discovered["object"] == issued_spec["object"]

    # Check exact line numbers for errors after multi-line commented headers.
    spec_bad = scratch / "spec_bad.lean"
    spec_bad.write_text(
        "-- line 1\n"
        "import Lab.Spec\n"
        "/- line 3\n"
        "   line 4 -/\n"
        "\n"
        "∀ n : Nat,\n"
        "  n = True\n",
        encoding="utf-8",
    )
    bad_pos = run_goal([spec_bad, "--artifact-dir", lab_store, "--toolchain-dir", sysroot,
                        "--search-path", lab_lib], scratch, status=1)
    assert ":7:" in bad_pos["reason"], bad_pos["reason"]

    # CRLF normalization during parsing must not shift the UTF-8 body or
    # change the line endings included in the statement digest.
    crlf_goal = scratch / "crlf.lean"
    crlf_body = "Lab.IsZero ⟨0⟩\r\n".encode("utf-8")
    crlf_goal.write_bytes("-- example\r\n\r\nimport Lab.Spec\r\n\r\n/- λ -/ ".encode("utf-8") + crlf_body)
    crlf = run_goal([crlf_goal, "--artifact-dir", lab_store, "--toolchain-dir", sysroot,
                     "--search-path", lab_lib, "--fresh"], scratch)
    assert crlf["statement_sha256"] == hashlib.sha256(crlf_body).hexdigest()
    assert crlf["statement_sha256"] != issued_spec["statement_sha256"]
    assert crlf["object"] == issued_spec["object"]

    # Match using `--goal-id`.
    matched_spec = json.loads(command([CLI, "match", "+Lab.Proof", "--theorem", "Lab.answer",
                                       "--goal-id", issued_spec["goal_id"],
                                       "--artifact-dir", lab_store, "--json"], lab))
    assert matched_spec["matches_goal"] is True and matched_spec["code"] == "matched"

    # Mutate `Lab/Spec.lean` -> `.olean` changes -> single-goal cache MUST miss & old goal-id MUST fail context check.
    spec_src = lab / "Lab/Spec.lean"
    spec_src.write_text(spec_src.read_text(encoding="utf-8").replace("r.value = 0", "r.value + 0 = 0"), encoding="utf-8")
    command(["lake", "build", "+Lab.Proof:olean"], lab)
    reissued_spec = run_goal([spec_goal, "--artifact-dir", lab_store, "--toolchain-dir", sysroot,
                              "--search-path", lab_lib], scratch)
    assert reissued_spec["goal_cache_hit"] is False and reissued_spec["goal_id"] != issued_spec["goal_id"]

    stale_match = json.loads(command([CLI, "match", "+Lab.Proof", "--theorem", "Lab.answer",
                                      "--goal-id", issued_spec["goal_id"],
                                      "--artifact-dir", lab_store, "--json"], lab, status=2))
    assert stale_match["code"] == "context_mismatch", stale_match

    fresh_match = json.loads(command([CLI, "match", "+Lab.Proof", "--theorem", "Lab.answer",
                                      "--goal-id", reissued_spec["goal_id"],
                                      "--artifact-dir", lab_store, "--json"], lab))
    assert fresh_match["matches_goal"] is True

    # 4. Synthetic `Mathlib` snapshot lifecycle: warm, concurrent warm, read-only mount,
    #    byte-identical frozen-object SHA-256 parity, mixed/community non-snapshot, corrupt fallback.
    synth = tmp / "synth"
    (synth / "ResearchSupport").mkdir(parents=True)
    (synth / "Community").mkdir(parents=True)
    lib_dir = tmp / "synth-lib"
    (lib_dir / "ResearchSupport").mkdir(parents=True)
    (lib_dir / "Community").mkdir(parents=True)

    (synth / "Mathlib.lean").write_text(
        'import Lean\n'
        'def Mathlib.double (n : Nat) : Nat := n + n\n'
        'notation:max "dbl!" x:arg => Mathlib.double x\n'
        'macro "mathlibRecGoal" : term => `(let rec g : List Nat → Nat\n'
        '  | [] => 0\n  | _ :: xs => (g xs).succ\n  ∀ xs, g xs = g xs)\n'
        'initialize synthInit : Unit ← do\n'
        '  if let some p ← IO.getEnv "LECK_TEST_SNAP_INIT" then\n'
        '    IO.FS.withFile p .append fun h => h.putStrLn "ran"\n',
        encoding="utf-8",
    )
    (synth / "ResearchSupport" / "Defs.lean").write_text(
        "import Mathlib\ndef ResearchSupport.flag : Prop := dbl! 2 = 4\n",
        encoding="utf-8",
    )
    (synth / "Community" / "Dep.lean").write_text(
        "import Mathlib\ndef Community.prop (n : Nat) : Prop := dbl! n = n + n\n",
        encoding="utf-8",
    )
    (synth / "Submission.lean").write_text(
        "import Mathlib\n"
        "theorem Submission.poly : (let f := @id; dbl! 3 = 6 ∧ f True) := ⟨rfl, True.intro⟩\n"
        "theorem Submission.rec : mathlibRecGoal := fun _ => rfl\n",
        encoding="utf-8",
    )
    lean_exe = sysroot / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    lean_env = dict(os.environ, LEAN_PATH=str(lib_dir))
    command([lean_exe, "-o", lib_dir / "Mathlib.olean", synth / "Mathlib.lean"], synth, env=lean_env)
    command([lean_exe, "-o", lib_dir / "ResearchSupport/Defs.olean", synth / "ResearchSupport/Defs.lean"], synth, env=lean_env)
    command([lean_exe, "-o", lib_dir / "Community/Dep.olean", synth / "Community/Dep.lean"], synth, env=lean_env)
    command([lean_exe, "-o", lib_dir / "Submission.olean", synth / "Submission.lean"], synth, env=lean_env)

    base_id = hashlib.sha256((lib_dir / "Mathlib.olean").read_bytes()).hexdigest()
    env_dir = tmp / "goal-env"
    warm_store = tmp / "warm-store"

    # Concurrent warm: two simultaneous warm calls -> both succeed, one builds & one reuses.
    def do_warm(_):
        return run_goal(["warm", "--artifact-dir", warm_store, "--goal-env-dir", env_dir,
                         "--toolchain-dir", sysroot, "--base-search-path", lib_dir,
                         "--baseline-module", "Mathlib", "--baseline-identity", base_id], scratch)

    with ThreadPoolExecutor(max_workers=2) as pool:
        warm_results = list(pool.map(do_warm, range(2)))
    assert sorted(r["reused"] for r in warm_results) == [False, True], warm_results
    env_key = warm_results[0]["env_key"]
    assert warm_results[1]["env_key"] == env_key
    snap_dir = env_dir / env_key
    assert (snap_dir / "manifest.json").is_file() and (snap_dir / "snapshot.bin").is_file()

    # Mount goal-env read-only and issue unseen statements in two independent stores (snapshot vs full import).
    chmod_tree(env_dir, 0o555, 0o444)
    try:
        store_snap = tmp / "store-snap"
        store_full = tmp / "store-full"
        marker = tmp / "snap-init-marker"
        snap_env = dict(os.environ, LECK_TEST_SNAP_INIT=str(marker))

        expected_m1_obj = None
        for fname, body, thm in [
            ("m1.lean", "import Mathlib\n\nlet f := @id; dbl! 3 = 6 ∧ f True\n", "Submission.poly"),
            ("m2.lean", "import Mathlib\n\nmathlibRecGoal\n", "Submission.rec"),
        ]:
            f = scratch / fname
            f.write_text(body, encoding="utf-8")
            common = [f, "--toolchain-dir", sysroot, "--base-search-path", lib_dir,
                      "--baseline-module", "Mathlib", "--baseline-identity", base_id]
            r_snap = run_goal([*common, "--artifact-dir", store_snap, "--goal-env-dir", env_dir],
                              scratch, env=snap_env)
            r_full = run_goal([*common, "--artifact-dir", store_full, "--goal-env-dir", env_dir, "--no-goal-env"],
                              scratch)
            if fname == "m1.lean":
                expected_m1_obj = r_full["object"]
            assert r_snap["env_snapshot_hit"] is True and r_snap["goal_cache_hit"] is False, r_snap
            assert r_snap.get("env_snapshot_fallback_reason") is None
            assert r_full["env_snapshot_hit"] is False and r_full["env_snapshot_fallback_reason"] == "disabled"
            # Strict byte-identical frozen-object SHA-256 parity!
            assert r_snap["object"] == r_full["object"], (fname, r_snap, r_full)
            assert r_snap["goal_id"] == r_full["goal_id"], (fname, r_snap, r_full)
            assert r_snap["goal_references"] == r_full["goal_references"]
            assert r_snap["goal_axioms"] == r_full["goal_axioms"]
            assert r_snap["goal_levels"] == r_full["goal_levels"]
            assert (store_snap / "queries/objects" / r_snap["object"]).read_bytes() == (
                store_full / "queries/objects" / r_full["object"]
            ).read_bytes()

            # Verify both frozen goal IDs work with `leck match --goal-id` on prepared manifest!
            manifest = tmp / f"sub-{thm}.json"
            manifest.write_text(json.dumps({
                "targets": ["Submission"],
                "modules": [{
                    "name": "Submission",
                    "path": str(lib_dir / "Submission.olean"),
                    "sha256": [hashlib.sha256((lib_dir / "Submission.olean").read_bytes()).hexdigest()],
                }],
                "baseline": {
                    "modules": ["Mathlib"],
                    "search_path": [str(lib_dir)],
                    "identity": base_id,
                },
            }), encoding="utf-8")
            for st_dir, gid in [(store_snap, r_snap["goal_id"]), (store_full, r_full["goal_id"])]:
                mrep = json.loads(command([CLI, "match", "--prepared", manifest, "--theorem", thm,
                                           "--goal-id", gid, "--artifact-dir", st_dir, "--json"], ROOT))
                assert mrep["matches_goal"] is True and mrep["code"] == "matched", mrep

        # Verify [init] hook ran on snapshot load!
        assert len(marker.read_text(encoding="utf-8").splitlines()) == 2

        # Mixed imports (`Mathlib` + `ResearchSupport.Defs`) and community imports must NOT use Mathlib snapshot.
        mixed = scratch / "mixed.lean"
        mixed.write_text("import Mathlib\nimport ResearchSupport.Defs\n\nResearchSupport.flag\n", encoding="utf-8")
        r_mixed = run_goal([mixed, "--artifact-dir", tmp / "store-mixed", "--goal-env-dir", env_dir,
                            "--toolchain-dir", sysroot, "--search-path", lib_dir], scratch)
        assert r_mixed["env_snapshot_hit"] is False and r_mixed["env_snapshot_fallback_reason"] == "unsupported_imports"
        assert r_mixed["imports"] == ["Mathlib", "ResearchSupport.Defs"]

        comm = scratch / "comm.lean"
        comm.write_text("import Community.Dep\n\n∀ n, Community.prop n\n", encoding="utf-8")
        r_comm = run_goal([comm, "--artifact-dir", tmp / "store-comm", "--goal-env-dir", env_dir,
                           "--toolchain-dir", sysroot, "--search-path", lib_dir], scratch)
        assert r_comm["env_snapshot_hit"] is False and r_comm["env_snapshot_fallback_reason"] == "unsupported_imports"

        # Missing snapshot directory -> falls back cleanly to full import.
        empty_env = tmp / "empty-env"
        empty_env.mkdir()
        chmod_tree(empty_env, 0o555, 0o444)
        try:
            r_no_snap = run_goal([scratch / "m1.lean", "--artifact-dir", tmp / "store-missing-snap",
                                  "--goal-env-dir", empty_env, "--toolchain-dir", sysroot,
                                  "--base-search-path", lib_dir, "--baseline-module", "Mathlib",
                                  "--baseline-identity", base_id], scratch)
            assert r_no_snap["env_snapshot_hit"] is False
            assert r_no_snap["env_snapshot_fallback_reason"] == "snapshot_missing"
            assert r_no_snap["object"] == expected_m1_obj
        finally:
            chmod_tree(empty_env, 0o755, 0o644)
    finally:
        chmod_tree(env_dir, 0o755, 0o644)

    # Corrupt snapshot.bin (flip 1 byte) -> safely rejected by digest check and falls back to full import!
    snap_file = snap_dir / "snapshot.bin"
    raw_snap = bytearray(snap_file.read_bytes())
    raw_snap[len(raw_snap) // 2] ^= 0xFF
    snap_file.write_bytes(raw_snap)
    r_corrupt = run_goal([scratch / "m1.lean", "--artifact-dir", tmp / "store-corrupt",
                          "--goal-env-dir", env_dir, "--toolchain-dir", sysroot,
                          "--base-search-path", lib_dir, "--baseline-module", "Mathlib",
                          "--baseline-identity", base_id], scratch)
    assert r_corrupt["env_snapshot_hit"] is False
    assert r_corrupt["env_snapshot_fallback_reason"].startswith("corrupt_snapshot"), r_corrupt
    assert r_corrupt["object"] == expected_m1_obj

    print("leck goal, goal warm, snapshot parity, corrupt fallback, and match --goal-id passed", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="leck-goal-test-") as temp:
        suite(Path(temp))
