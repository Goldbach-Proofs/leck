"""Exercise the installed CLI with real Lake builds and independently checked inputs."""
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import product

ROOT = Path(__file__).resolve().parents[1]
CLI = Path(os.environ["LECK_BIN"]).resolve()
WORKER = Path(os.environ["LECK_WORKER"]).resolve()
FIXTURE = ROOT / "tests/fixtures/diamond"
MAIN = "Diamond.Main"
SHARED = "Diamond.Shared"
ALGEBRA = "Diamond.Algebra"
BOUNDS = "Diamond.Bounds"
INDEPENDENT = "Diamond.Independent"


def command(args, cwd, env=None, status=0):
    result = subprocess.run(list(map(str, args)), cwd=cwd, env=env, text=True, capture_output=True)
    assert result.returncode == status, (args, result.returncode, result.stderr, result.stdout)
    return result.stdout


def run(project, store, *args, status=0, env=None):
    data = command([CLI, "verify", "--artifact-dir", store, "--json", *args], project, env, status)
    report = json.loads(data)
    assert report["outcome"] == {0: "verified", 1: "rejected", 2: "incomplete"}[status], report
    return report


def states(report):
    return {row["name"]: row["state"] for row in report["modules"]}


def row(report, name):
    return next(r for r in report["modules"] if r["name"] == name)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def binding(project, module):
    path = project / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
    parts = [x for x in [path, Path(str(path) + ".server"), Path(str(path) + ".private")] if x.exists()]
    return {"name": module, "path": str(path), "sha256": list(map(digest, parts))}


def prepared_compiler_probe(tmp, project, store):
    """Count compiler probes without requiring a second toolchain installation."""
    prefix = tmp / "probe"
    (prefix / "bin").mkdir(parents=True)
    lean = prefix / "bin/lean"
    lean.write_text(
        '#!/bin/sh\n'
        'case "$1" in\n'
        '  --print-prefix) echo "$PROBE_PREFIX" ;;\n'
        '  --githash) echo probe >> "$PROBE_PREFIX/calls"; echo "$PROBE_HASH" ;;\n'
        '  *) exit 1 ;;\n'
        'esac\n'
    )
    lean.chmod(0o755)
    # Stop at digest validation so no worker needs to load this synthetic sysroot.
    manifest = prefix / "prepared.json"
    manifest.write_text(json.dumps({"targets": [MAIN], "modules": [
        {"name": MAIN, "path": "unused.olean", "sha256": ["invalid"]}]}))
    env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ["PATH"],
               PROBE_PREFIX=str(prefix), PROBE_HASH=command(["lean", "--githash"], project).strip())
    report = run(project, store, "--prepared", manifest, env=env, status=2)
    assert "invalid part digests" in report["reason"], report
    assert (prefix / "calls").read_text().splitlines() == ["probe"]
    env["PROBE_HASH"] = "wrong"
    report = run(project, store, "--prepared", manifest, env=env, status=2)
    assert "incompatible Lean toolchain" in report["reason"], report


def large_numeral_imports(tmp):
    """Exercise both directions of the worker stream with real compiled imports."""
    project = tmp / "large-numerals"
    shutil.copytree(FIXTURE, project)
    # Emit actual literals rather than small expressions that compute them.
    # One is reachable through an unused argument but never forced.
    high = "0x1" + "0" * 65535
    (project / "Diamond/Huge.lean").write_text(
        f"def firstNat (x _ : Nat) := x\ndef bigger : Nat := {high}2\n"
        f"def smaller : Nat := {high}1\ndef unusedNat : Nat := {high}3\n"
    )
    (project / "Diamond/UseHuge.lean").write_text(
        "import Diamond.Huge\n"
        "theorem ok : firstNat bigger unusedNat = smaller + 1 := rfl\n"
    )
    store = tmp / "huge-store"
    env = dict(os.environ, LECK_KERNEL="independent", LECK_KERNEL_STATS="1")
    args = [CLI, "verify", "+Diamond.UseHuge", "-t2", "--artifact-dir", store, "--json"]
    result = subprocess.run(args, cwd=project, text=True, capture_output=True, env=env, timeout=90)
    assert result.returncode == 0, (result.stdout, result.stderr)
    assert json.loads(result.stdout)["outcome"] == "verified"
    sizes = re.findall(r"literal_bytes=(\d+) skipped_bytes=(\d+)", result.stderr)
    assert any(int(sent) >= 65536 and int(skipped) >= 32768 for sent, skipped in sizes), result.stderr
    assert set(states(run(project, store, "+Diamond.UseHuge", env=env)).values()) == {"reused"}


def independent_expression_copies(tmp):
    """Conversion must work across separately allocated copies in two imports."""
    project = tmp / "separate-nodes"
    shutil.copytree(FIXTURE, project)
    for name in ("One", "Two"):
        (project / f"Diamond/Copy{name}.lean").write_text(
            f"def copy{name} (n : Nat) := fun m : Nat => (n + m, n + m + 1)\n"
        )
    (project / "Diamond/Compare.lean").write_text(
        "import Diamond.CopyOne\nimport Diamond.CopyTwo\n"
        "theorem sameCopy (n : Nat) : copyOne n = copyTwo n := rfl\n"
        "theorem differentFields : (copyOne 3 4).1 ≠ (copyTwo 3 4).2 := by decide +kernel\n",
        encoding="utf-8",
    )
    for kernel in ("official", "independent"):
        args = ["+Diamond.Compare", "-j2", "-t2", "--fresh"]
        if kernel == "independent":
            args.append("--no-build")
        report = run(project, tmp / f"copies-{kernel}", *args, env=dict(os.environ, LECK_KERNEL=kernel))
        assert states(report) == {
            "Diamond.CopyOne": "replayed",
            "Diamond.CopyTwo": "replayed",
            "Diamond.Compare": "replayed",
        }, report


def hybrid_replay(tmp):
    """A depth limit in the middle of a graph changes exactly one replay."""
    project = tmp / "mixed-project"
    store = tmp / "mixed-store"
    shutil.copytree(FIXTURE, project)
    src = project / "Diamond"
    (src / "Tiny.lean").write_text("def tiny : Nat := 0\n")
    (src / "Limit.lean").write_text("""import Diamond.Tiny
def deep (x : Nat) := Nat.rec (motive := fun _ => Nat) (Nat.succ x)
  (fun _ v => Nat.rec (motive := fun _ => Nat) 0 (fun k _ => Nat.succ k) v) 200
theorem deepCheck (x : Nat) : deep x = Nat.succ x := Eq.refl _
theorem hybridId (x : Nat) : x = x := Eq.refl _
""", encoding="utf-8")
    (src / "Top.lean").write_text("import Diamond.Limit\ntheorem topCheck : tiny = tiny := hybridId _\n")
    env = dict(os.environ, LECK_KERNEL="hybrid", LECK_KERNEL_MAX_REC_DEPTH="128")
    target, limit = "+Diamond.Top", "Diamond.Limit"
    cold = subprocess.run([CLI, "verify", target, "-j1", "-t4", "--artifact-dir", store,
                           "--json", "--progress", "jsonl"], cwd=project, env=env,
                          text=True, capture_output=True)
    assert cold.returncode == 0, (cold.stdout, cold.stderr)
    report = json.loads(cold.stdout)
    assert report["kernel"] == "hybrid" and report["outcome"] == "verified", report
    events = [json.loads(s.removeprefix("@leck-progress ")) for s in cold.stderr.splitlines()
              if s.startswith("@leck-progress ")]
    assert [(e["module"], e["threads"]) for e in events if e["event"] == "kernel_fallback"] == [(limit, 1)], events
    assert next(e for e in events if e["event"] == "plan")["threads"] == 4
    assert {m["name"]: (m["hybrid"]["kernel"], m["replay_count"]) for m in report["modules"]} == {
        "Diamond.Tiny": ("independent", 1), limit: ("official", 2), "Diamond.Top": ("independent", 1)
    }, report
    source = row(report, limit)["hybrid"]
    assert "LECK_KERNEL_MAX_REC_DEPTH" in source["independent_reason"], source
    opts = ["--no-build", "-j4", "-t4"]
    warm = run(project, store, target, *opts, env=env)
    for result in warm["modules"]:
        assert result["state"] == "reused" and result["replay_count"] == 0, warm
        assert result["hybrid"] == row(report, result["name"])["hybrid"], result

    # Strict policies must do their own work, even with a complete hybrid cache.
    for kernel, status in (("independent", 2), ("official", 0)):
        strict = run(project, store, target, *opts, env=dict(env, LECK_KERNEL=kernel), status=status)
        assert "kernel" not in strict and "hybrid" not in row(strict, limit), strict
        assert row(strict, limit)["replay_count"] == 1, strict
        assert row(strict, limit)["key"] != row(report, limit)["key"], strict

    # Inspect the very environment that checked the module, then the cached copy.
    goal = tmp / "expected.txt"
    for text, status, code, count in [("∀ x : Nat, x = x", 0, "matched", 2),
                                      ("False", 1, "goal_mismatch", 0)]:
        goal.write_text(text, encoding="utf-8")
        data = json.loads(command([CLI, "match", "+" + limit, "--theorem", "hybridId",
                                   "--expect", goal, "--artifact-dir", store, "--json", *opts,
                                   *(["--fresh"] if count else [])], project, env, status))
        assert data["kernel"] == "hybrid" and data["code"] == code, data
        assert row(data, limit)["hybrid"] == source and row(data, limit)["replay_count"] == count, data
        if status == 0:
            assert data["matches_goal"] and data["axioms"] == [], data

    invalid = run(project, store, "+Diamond.Tiny", "--fresh", *opts,
                  env=dict(env, LECK_KERNEL_MAX_REC_DEPTH="0"), status=2)
    result = row(invalid, "Diamond.Tiny")
    assert "positive integer" in result["reason"] and result["replay_count"] == 1, invalid


def local_definitions(tmp):
    """Replay the same open terms in both kernels with separate empty stores."""
    project = tmp / "local-definitions"
    shutil.copytree(FIXTURE, project)
    module = "Diamond.LocalDefs"
    shutil.copyfile(ROOT / "tests/fixtures/LocalDefs.lean", project / "Diamond/LocalDefs.lean")
    kernels = ("official", "independent", "hybrid")
    accepted_keys = {}
    for kernel in kernels:
        args = ["+" + module, "-j4", "-t4", "--fresh"]
        if kernel != "official":
            args.append("--no-build")
        report = run(project, tmp / kernel, *args, env=dict(os.environ, LECK_KERNEL=kernel))
        assert states(report) == {module: "replayed"}, report
        assert row(report, module)["replay_count"] == 1, report
        accepted_keys[kernel] = row(report, module)["key"]

    # Exhaustion must leave the same compiled module eligible for a real retry.
    store = tmp / "depth-retry"
    env = dict(os.environ, LECK_KERNEL="independent", LECK_KERNEL_MAX_REC_DEPTH="1")
    retry = ["+" + module, "--no-build", "-j4", "-t4"]
    failed = run(project, store, *retry, status=2, env=env)
    assert "LECK_KERNEL_MAX_REC_DEPTH" in row(failed, module)["reason"], failed
    env["LECK_KERNEL_MAX_REC_DEPTH"] = "100000"
    assert states(run(project, store, *retry, env=env)) == {module: "replayed"}
    del env["LECK_KERNEL_MAX_REC_DEPTH"]
    assert states(run(project, store, *retry, env=env)) == {module: "reused"}

    # Exercise both kernels against identical negative inputs, including
    # the store that already contains the valid module under the same name.
    valid = binding(project, module)
    cases = ["selectedField", "wrappedFirst", "wrappedBase", "projectedCall",
             "liveIndex", "wideArithmetic", "productBranch"]
    command(["lean", "--run", ROOT / "tests/fixtures/ConversionFailures.lean",
             valid["path"], tmp, *cases], project)
    for case in cases:
        bad = tmp / f"{case}.olean"
        target = dict(valid, path=str(bad), sha256=[digest(bad)])
        manifest = tmp / f"{case}.json"
        manifest.write_text(json.dumps({"targets": [module], "modules": [target]}))
        for kernel in kernels:
            cache = tmp / kernel
            rejected = run(project, cache, "--prepared", manifest, "-j4", "-t4",
                           env=dict(os.environ, LECK_KERNEL=kernel), status=1)
            result = row(rejected, module)
            assert result["state"] == "rejected" and result["replay_count"] == 1, result
            assert case in result["reason"], result
            assert result["key"] != accepted_keys[kernel], result
            assert not (cache / "records" / (result["key"] + ".leck")).exists()
        # A genuine depth limit can precede an invalid declaration. The
        # official worker must check it, reject it and publish nothing.
        if case == "productBranch":
            cache = tmp / "hybrid"
            refused = run(project, cache, "--prepared", manifest, "-j1", "-t1",
                          env=dict(os.environ, LECK_KERNEL="hybrid", LECK_KERNEL_MAX_REC_DEPTH="1"),
                          status=1)
            result = row(refused, module)
            assert result["hybrid"]["kernel"] == "official" and result["replay_count"] == 2, result
            assert case in result["reason"], result
            assert not (cache / "records" / (result["key"] + ".leck")).exists()
    for kernel in kernels:
        warm = run(project, tmp / kernel, *retry, env=dict(os.environ, LECK_KERNEL=kernel))
        assert states(warm) == {module: "reused"}, warm
        assert row(warm, module)["key"] == accepted_keys[kernel], warm


def main(tmp):
    project, store = tmp / "project", tmp / "store"
    shutil.copytree(FIXTURE, project)
    command([CLI, "--version"], tmp)
    subcommands = ("verify", "goal", "inspect", "match")
    help_text = command([CLI, "--help"], project)
    assert all(name in help_text for name in subcommands)
    env = dict(os.environ, XDG_CACHE_HOME=str(tmp / "implicit-cache"))
    for args in ([], ["+" + MAIN], ["Diamond/Main.lean"], ["--jobs", "1"], ["--prepared", "input.json"]):
        result = subprocess.run([CLI, *args], cwd=project, env=env, text=True, capture_output=True)
        assert result.returncode == 2 and "Usage:" in result.stderr, (args, result)
        assert not result.stdout
        if not args:
            assert all(name in result.stderr for name in subcommands)
    assert not (tmp / "implicit-cache" / "leck").exists()
    cold = run(project, store, "+" + MAIN, "-j2", "-t2")
    assert states(cold) == dict.fromkeys([SHARED, ALGEBRA, BOUNDS, MAIN], "replayed"), cold
    for module in (SHARED, ALGEBRA, BOUNDS, MAIN):
        command(["lake", "env", "leanchecker", "--silent", module], project)
    a, b, parent = (row(cold, n) for n in (ALGEBRA, BOUNDS, MAIN))
    assert max(a["started_us"], b["started_us"]) < min(a["finished_us"], b["finished_us"])
    assert parent["started_us"] >= max(a["finished_us"], b["finished_us"])
    print("cold diamond matches Lean's independent checker; both branch jobs overlap", flush=True)

    # Verify --progress jsonl streams structured events on stderr while keeping stdout pure JSON
    prog_store = tmp / "store-progress"
    prog_res = subprocess.run(
        [CLI, "verify", "--artifact-dir", prog_store, "--json", "--progress", "jsonl", "+" + MAIN, "-j2", "-t1"],
        cwd=project,
        env={**os.environ, "LECK_PROGRESS_PLAN": "1"},
        text=True,
        capture_output=True,
    )
    assert prog_res.returncode == 0, (prog_res.returncode, prog_res.stderr, prog_res.stdout)
    prog_report = json.loads(prog_res.stdout)
    assert prog_report["outcome"] == "verified", prog_report
    prog_events = [
        json.loads(line[len("@leck-progress "):])
        for line in prog_res.stderr.splitlines()
        if line.startswith("@leck-progress ")
    ]
    plan = prog_events[0]
    assert plan["event"] == "plan" and plan["total"] == 4, prog_events
    assert plan["kernel"] == "official" and plan["plan_schema"] == 1, plan
    assert {m["name"] for m in plan["modules"]} == {SHARED, ALGEBRA, BOUNDS, MAIN}, plan
    assert {m["name"] for m in plan["modules"] if m["target"]} == {MAIN}, plan
    assert {m["name"]: m["key"] for m in plan["modules"]} == {
        m["name"]: m["key"] for m in prog_report["modules"]
    }, plan
    assert set(plan["baseline"]) == {"identity", "modules"}, plan
    started_mods = {e["module"] for e in prog_events if e.get("event") == "module_start"}
    done_evts = {e["module"]: e for e in prog_events if e.get("event") == "module_done"}
    assert started_mods == {SHARED, ALGEBRA, BOUNDS, MAIN}, prog_events
    assert set(done_evts.keys()) == {SHARED, ALGEBRA, BOUNDS, MAIN}, prog_events
    for mod_name, ev in done_evts.items():
        assert ev["state"] == "replayed", ev
        assert ev.get("restore_ms") is not None and ev.get("replay_ms") is not None and ev.get("save_ms") is not None, ev
        assert ev.get("declarations", 0) >= 1 and ev.get("olean_bytes", 0) > 0, ev
    # Warm run with --fresh: deps emit reused, target emits module_start + replayed
    warm_res = subprocess.run(
        [CLI, "verify", "--artifact-dir", prog_store, "--json", "--progress", "jsonl", "--fresh", "+" + MAIN, "-j2", "-t1"],
        cwd=project,
        text=True,
        capture_output=True,
    )
    assert warm_res.returncode == 0, (warm_res.returncode, warm_res.stderr, warm_res.stdout)
    warm_events = [
        json.loads(line[len("@leck-progress "):])
        for line in warm_res.stderr.splitlines()
        if line.startswith("@leck-progress ")
    ]
    warm_done = {e["module"]: e["state"] for e in warm_events if e.get("event") == "module_done"}
    assert warm_done == {SHARED: "reused", ALGEBRA: "reused", BOUNDS: "reused", MAIN: "replayed"}, warm_events
    print("progress jsonl streaming verified (cold + warm/fresh)", flush=True)

    out = tmp / "main.leck"
    hot = run(project, store, "Diamond/Main.lean", "--no-build", "-o", out, "-t4")
    assert set(states(hot).values()) == {"reused"} and all(r["replay_count"] == 0 for r in hot["modules"])
    assert json.loads(out.read_bytes())["key"] == row(cold, MAIN)["key"]
    whole = run(project, store)
    assert set(whole["targets"]) == {SHARED, ALGEBRA, BOUNDS, MAIN, INDEPENDENT}
    assert row(whole, INDEPENDENT)["state"] == "replayed"
    fresh = run(project, store, "+" + MAIN, "--fresh")
    assert row(fresh, MAIN)["replay_count"] == 1 and sum(r["replay_count"] for r in fresh["modules"]) == 1

    other = tmp / "other-checkout"
    shutil.copytree(FIXTURE, other)
    moved = run(other, store, "+" + MAIN)
    assert set(states(moved).values()) == {"reused"}, moved
    exported = tmp / "transferred"
    shutil.copytree(store / "objects", exported / "objects")
    shutil.copytree(store / "records", exported / "records")
    assert set(states(run(other, exported, "+" + MAIN)).values()) == {"reused"}
    changed = other / "Diamond/Algebra.lean"
    changed.write_text(changed.read_text() + "\ntheorem extraAlgebra : True := True.intro\n")
    stale = run(other, store, "+" + MAIN, "--no-build", status=2)
    assert "Algebra" in stale["reason"], stale
    partial = run(other, store, "+" + MAIN)
    assert states(partial) == {SHARED: "reused", ALGEBRA: "replayed", BOUNDS: "reused", MAIN: "replayed"}
    print("fresh, moved, transferred, stale and selective invalidation cases passed", flush=True)

    rec = json.loads(out.read_bytes())
    object_file = store / "objects" / rec["object"]
    for damage in ("bad bytes", "missing object", "bad record"):
        if damage == "bad bytes":
            content = bytearray(object_file.read_bytes())
            content[-1] ^= 1
            object_file.write_bytes(content)
        elif damage == "missing object":
            object_file.unlink()
        else:
            (store / "records" / (rec["key"] + ".leck")).write_text("{")
        repaired = run(project, store, "+" + MAIN)
        assert "unusable record" in row(repaired, MAIN)["reason"], repaired
        rec = json.loads((store / "records" / (rec["key"] + ".leck")).read_bytes())
        object_file = store / "objects" / rec["object"]
        assert digest(object_file) == rec["object"]
    shared = tmp / "simultaneous"
    with ThreadPoolExecutor(2) as pool:
        reports = list(pool.map(lambda _: run(project, shared, "+" + MAIN, "--no-build"), range(2)))
    assert all(sum(row(r, m)["replay_count"] for r in reports) == 1 for m in states(cold))
    print("damaged stores recover; simultaneous processes replay each module once", flush=True)

    if os.name == "posix":
        prepared_compiler_probe(tmp, project, store)
    manifest = tmp / "prepared.json"
    inp = {"targets": [MAIN], "modules": [binding(project, name) for name in states(cold)]}
    manifest.write_text(json.dumps(inp))
    assert set(states(run(project, store, "--prepared", manifest)).values()) == {"reused"}
    inp["modules"][0]["path"] = os.path.relpath(inp["modules"][0]["path"], manifest.parent)
    manifest.write_text(json.dumps(inp))
    assert set(states(run(project, store, "--prepared", manifest)).values()) == {"reused"}
    inp["modules"][0]["sha256"] = ["0" * 64]
    manifest.write_text(json.dumps(inp))
    assert "digest mismatch" in run(project, store, "--prepared", manifest, status=2)["reason"]
    inp["modules"].pop(0)
    manifest.write_text(json.dumps(inp))
    assert "missing prepared binding" in run(project, store, "--prepared", manifest, status=2)["reason"]

    target = binding(project, INDEPENDENT)
    bad = tmp / "invalid.olean"
    command(["lean", "--run", ROOT / "tests/fixtures/MakeRejected.lean", target["path"], bad], project)
    target.update(path=str(bad), sha256=[digest(bad)])
    manifest.write_text(json.dumps({"targets": [INDEPENDENT], "modules": [target]}))
    old_output = out.read_bytes()
    for jobs, threads in product((1, 2, 4), repeat=2):
        rejected = run(project, store, "--prepared", manifest, "-j", jobs, "-t", threads, "-o", out, status=1)
        assert row(rejected, INDEPENDENT)["state"] == "rejected" and out.read_bytes() == old_output
        assert not (store / "records" / (row(rejected, INDEPENDENT)["key"] + ".leck")).exists()

    child = "Diamond.Consumer"
    (project / "Diamond/Consumer.lean").write_text("import Diamond.Independent\nexample : True := Diamond.independent\n")
    command(["lake", "build", "+" + child + ":olean"], project)
    manifest.write_text(json.dumps({"targets": [child], "modules": [target, binding(project, child)]}))
    blocked = run(project, store, "--prepared", manifest, "-j2", status=1)
    assert states(blocked) == {INDEPENDENT: "rejected", child: "blocked"}
    assert row(blocked, child)["replay_count"] == 0

    # The same target must run the current host policy every time, including on a warm store.
    env = dict(os.environ, LECK_WORKER=str(ROOT / "tests/policy-worker.sh"),
               LECK_TEST_LIB=str(ROOT / ".lake/build/lib/lean"), LECK_TEST_ROOT=str(ROOT),
               LECK_DEFAULT_WORKER=str(WORKER), EXAMPLE_THEOREM="Diamond.independent", EXAMPLE_GOAL="True")
    accepted = run(project, store, "+" + INDEPENDENT, env=env)
    assert row(accepted, INDEPENDENT)["policy"]["goal"] == "True"
    assert row(accepted, INDEPENDENT)["module_policy"] == {"id":"example.module/v1","state":"passed"}
    env["EXAMPLE_GOAL"] = "False"
    rejected = run(project, store, "+" + INDEPENDENT, env=env, status=1)
    assert "does not prove False" in row(rejected, INDEPENDENT)["reason"]
    assert row(rejected, INDEPENDENT)["module_policy"] == {"id":"example.module/v1","state":"rejected"}
    print("prepared bindings, kernel rejection and per-request host judgments passed", flush=True)

    (project / "Diamond/Broken.lean").write_text("theorem broken : False := by trivial\n")
    assert states(run(project, store, "+" + MAIN))[MAIN] == "reused"
    assert "Broken" in run(project, store, status=2)["reason"]
    assert "Unknown" in run(project, store, "+Unknown", status=2)["reason"]
    assert "Missing.lean" in run(project, store, "Missing.lean", status=2)["reason"]
    assert "explicit" in run(project, store, "-o", out, status=2)["reason"]
    assert "positive" in run(project, store, "-j0", status=2)["reason"]

    split = tmp / "split"
    shutil.copytree(ROOT / "tests/fixtures/split", split)
    checked = run(split, store, "-j2", "-t2")
    assert set(states(checked).values()) == {"replayed"}, checked
    assert set(states(run(split, store, "--no-build")).values()) == {"reused"}
    leaf = binding(split, "Split.All")
    ordinary = tmp / "ordinary.olean"
    command(["lean", "--run", ROOT / "tests/fixtures/OrdinaryImport.lean", leaf["path"], ordinary], split)
    leaf.update(path=str(ordinary), sha256=[digest(Path(str(ordinary) + s)) for s in ("", ".server", ".private")])
    manifest.write_text(json.dumps({"targets": ["Split.All"], "modules": [leaf, binding(split, "Split.Base")]}))
    assert states(run(split, store, "--prepared", manifest, status=1))["Split.All"] == "rejected"

    overlap = tmp / "overlap"
    source = overlap / "Overlap"
    source.mkdir(parents=True)
    shutil.copyfile(FIXTURE / "lean-toolchain", overlap / "lean-toolchain")
    (overlap / "lakefile.toml").write_text('name="overlap"\n[[lean_lib]]\nname="Overlap"\nglobs=["Overlap.+"]\n')
    (source / "Left.lean").write_text("theorem sharedTheorem : True := True.intro\n")
    (source / "Right.lean").write_text("axiom Alternative.assumption : True\ntheorem sharedTheorem : True := Alternative.assumption\n")
    (source / "Join.lean").write_text("import Overlap.Left\nimport Overlap.Right\ntheorem result : True := sharedTheorem\n")
    def inspected(module, name):
        return json.loads(command([CLI, "inspect", "+" + module, "--theorem", name,
                                   "--artifact-dir", store, "--json"], overlap))["axioms"]
    assert inspected("Overlap.Left", "sharedTheorem") == []
    assert inspected("Overlap.Right", "sharedTheorem") == ["Alternative.assumption"]
    assert inspected("Overlap.Join", "result") == ["Alternative.assumption"]
    (source / "Reverse.lean").write_text("import Overlap.Right\nimport Overlap.Left\ntheorem reverseResult : True := sharedTheorem\n")
    assert inspected("Overlap.Reverse", "reverseResult") == []
    probe = ROOT / "tests/fixtures/Provenance.lean"
    env = dict(env, LECK_TEST_POLICY=str(probe))
    conflict = run(overlap, store, "+Overlap.Join", env=env)
    join = row(conflict, "Overlap.Join")
    assert join["replay_count"] == 1, join
    search = command(["lake", "env", "printenv", "LEAN_PATH"], overlap).strip()
    external = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean") + os.pathsep + search)
    golden = json.loads(command(["lean", "--run", probe, "reference"], overlap, external))
    assert join["policy"] == golden, (join, golden)
    (source / "Left.lean").write_text("axiom sharedTheorem : True\n")
    fallback = row(run(overlap, store, "+Overlap.Join", env=env), "Overlap.Join")
    assert fallback["replay_count"] == 2 and "rechecked import closure" in fallback["reason"], fallback
    golden = json.loads(command(["lean", "--run", probe, "reference"], overlap, external))
    assert fallback["policy"] == golden, (fallback, golden)

    interrupted = tmp / "interrupted"
    marker = tmp / "lock-held"
    env = dict(os.environ, LECK_WORKER=str(ROOT / "tests/interrupted-worker.py"),
               LECK_DEFAULT_WORKER=str(WORKER), LECK_TEST_STARTED=str(marker))
    proc = subprocess.Popen([CLI, "verify", "+" + MAIN, "--artifact-dir", interrupted], cwd=project,
                            env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        deadline = time.monotonic() + 40
        while not marker.exists() and time.monotonic() < deadline:
            if proc.poll() is not None:
                raise RuntimeError(proc.communicate())
            time.sleep(0.03)
        assert marker.exists()
    finally:
        proc.kill()
        proc.wait(timeout=10)
    pid = marker.read_text()
    child_stat = Path("/proc") / pid / "stat"
    if sys.platform.startswith("linux"):
        deadline = time.monotonic() + 5
        while child_stat.exists() and time.monotonic() < deadline:
            try:
                if child_stat.read_text().split(") ")[1][0] == "Z":
                    break
            except FileNotFoundError:
                break
            time.sleep(0.03)
        else:
            assert not child_stat.exists(), "kernel worker survived its coordinator"
    assert not list((interrupted / "records").iterdir())
    assert set(states(run(project, interrupted, "+" + MAIN)).values()) == {"replayed"}
    print("split import visibility and interrupted writer recovery passed", flush=True)
    large_numeral_imports(tmp)
    print("large imported numerals and replay reuse passed", flush=True)
    independent_expression_copies(tmp)
    print("separately compiled copies agree across kernels", flush=True)
    local_definitions(tmp)
    print("symbolic and demanded local definitions agree across kernels", flush=True)
    hybrid_replay(tmp)
    print("hybrid replay is opt-in, scoped, and recorded across cache hits", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="leck-regression-") as scratch:
        main(Path(scratch))
