"""Check parallel verdicts against a serial oracle and force cross-process cache contention."""
import fcntl
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from integration import ALGEBRA, BOUNDS, CLI, FIXTURE, MAIN, ROOT, SHARED, WORKER, binding, command, row

sys.path.insert(0, str(ROOT / "scripts"))
from benchmark import peak_overlap, source, write_base


def gate_worker():
    real = os.environ["LECK_GATE_REAL"]
    if sys.argv[1:] != ["serve"]:
        os.execv(real, [real, *sys.argv[1:]])
    child = subprocess.Popen([real, "serve"], stdin=subprocess.PIPE)
    directory = Path(os.environ["LECK_GATE_DIR"])
    try:
        for line in sys.stdin.buffer:
            query = json.loads(line).get("query", {})
            if query.get("theoremName") == "Diamond.algebra":
                (directory / "paused").touch()
                deadline = time.monotonic() + 60
                while not (directory / "release").exists():
                    if time.monotonic() >= deadline:
                        raise TimeoutError("query barrier timed out")
                    time.sleep(0.02)
            child.stdin.write(line)
            child.stdin.flush()
    finally:
        child.stdin.close()
        child.wait()
    return child.returncode


def semantic(report):
    fields = ["outcome", "module_outcome", "stage", "code", "type", "axioms", "goal", "goal_source",
              "goal_axioms", "goal_references", "matches_goal", "goal_policy", "policy"]
    return ({f: report.get(f) for f in fields}, [(m["name"], m["key"]) for m in report["modules"]])


def wait_until(predicate, child):
    deadline = time.monotonic() + 25
    while not predicate():
        assert child.poll() is None, child.communicate()
        if time.monotonic() >= deadline:
            raise TimeoutError("child did not reach the cache barrier")
        time.sleep(0.02)


def combined_replay(project):
    write_base(project)
    branches = ["Bench.North", "Bench.East", "Bench.South", "Bench.West"]
    depth = 9
    for name in branches:
        file = project / (name.replace(".", "/") + ".lean")
        file.write_text(source(32, depth, name.split(".")[1]))
    total = sum(n % 17 for n in range(2 ** depth))
    goal = " ∧ ".join([f"Bench.treeSum {depth} 0 = {total}"] * len(branches))
    proof = ", ".join(name + "0" for name in branches)
    (project / "Bench/Final.lean").write_text("".join(f"import {name}\n" for name in branches)
        + f"theorem Bench.result : {goal} := ⟨{proof}⟩\n")
    (project / "goal").write_text(goal)
    command(["lake", "build", "+Bench.Final:olean"], project)
    command(["lake", "env", "leanchecker", "--silent", "Bench.Final"], project)
    def verify(jobs, threads, cache):
        return json.loads(command([CLI, "match", "+Bench.Final", "--context", "+Bench.Base", "--theorem",
            "Bench.result", "--expect", "goal", "--fresh", "--no-build", "--artifact-dir", cache,
            "-j", jobs, "-t", threads, "--json"], project))
    serial = verify(1, 1, "serial")
    parallel = verify(4, 4, "parallel")
    warm = verify(4, 4, "parallel")
    assert serial["matches_goal"] and semantic(serial) == semantic(parallel) == semantic(warm)
    assert [sum(m["replay_count"] for m in r["modules"]) for r in (serial, parallel, warm)] == [6, 6, 1]
    active = [row(parallel, name) for name in branches]
    jobs = peak_overlap((m["started_us"], m["finished_us"]) for m in active)
    tasks = [peak_overlap((s["startNs"], s["stopNs"]) for s in m["spans"]) for m in active]
    assert 2 <= jobs <= 4 and all(1 <= t <= 4 for t in tasks) and max(tasks) >= 2, (jobs, tasks)
    print(f"combined 4 × 4 replay: {jobs} overlapping modules, kernel task peaks {tasks}; serial witness agrees", flush=True)


def suite(tmp):
    project = tmp / "project"
    shutil.copytree(FIXTURE, project, ignore=shutil.ignore_patterns(".lake"))
    main = project / "Diamond/Main.lean"
    with main.open("a") as out:
        out.write("\naxiom Diamond.premise : True\ntheorem Diamond.assumed : True := Diamond.premise\n")
    command(["lake", "build", "+" + MAIN + ":olean"], project)
    command(["lake", "env", "leanchecker", "--silent", MAIN], project)
    graph = [binding(project, n) for n in (SHARED, ALGEBRA, BOUNDS, MAIN)]
    (tmp / "graph.json").write_text(json.dumps(dict(targets=[MAIN], modules=graph)))
    valid = "(7 + 0 = 7) ∧ 0 ≤ (7 : Nat)"
    policy = tmp / "allow.json"
    policy.write_text('{"allow":[]}')
    named = dict(os.environ, LECK_WORKER=str(ROOT / "tests/policy-worker.sh"), LECK_TEST_ROOT=str(ROOT),
                 LECK_TEST_LIB=str(ROOT / ".lake/build/lib/lean"), LECK_DEFAULT_WORKER=str(WORKER),
                 LECK_TEST_POLICY=str(ROOT / "examples/AxiomPolicy.lean"))
    oracle = {}
    for jobs in (1, 2, 4):
        for threads in (1, 2, 4):
            store = tmp / f"matrix-{jobs}-{threads}"
            def check(label, theorem, goal, wanted, *extra, env=None):
                expected = tmp / "expected"
                expected.write_text(goal)
                args = [CLI, "match", "--prepared", tmp / "graph.json", "--theorem", theorem,
                        "--expect", expected, "--artifact-dir", store, "--json", "-j", jobs, "-t", threads, *extra]
                report = json.loads(command(args, project, env, wanted))
                result = semantic(report)
                assert result == oracle.setdefault(label, result), (label, jobs, threads, result)
                return report
            cold = check("witness", "Diamond.result", valid, 0)
            hot = check("witness", "Diamond.result", valid, 0)
            fresh = check("witness", "Diamond.result", valid, 0, "--fresh")
            assert [sum(m["replay_count"] for m in r["modules"]) for r in (cold, hot, fresh)] == [4, 0, 1]
            assert row(fresh, MAIN)["replay_count"] == 1 and hot["audit"]["visited"] == 0
            assert all(m["lock_wait_ms"] == 0 for m in hot["modules"])
            assert "audit_lock_wait" in cold["query_ms"] and cold["matches_goal"] is True
            assert check("mismatch", "Diamond.result", "False", 1)["code"] == "goal_mismatch"
            assert check("owner", "Diamond.algebra", "True", 1)["code"] == "wrong_owner"
            refused = check("policy", "Diamond.assumed", "True", 1, "--policy-input", policy, env=named)
            assert refused["matches_goal"] and refused["axioms"] == ["Diamond.premise"]
            assert refused["goal_policy"]["state"] == "rejected"
    print("3 × 3 jobs/threads settings agree on replay keys, witnesses, ownership, axioms and policy refusals", flush=True)

    # Hold both cold CLI requests at the single shared dependency. Once released, exactly one replays it.
    store = tmp / "shared-store"
    (store / "locks").mkdir(parents=True)
    key = row(cold, SHARED)["key"]
    processes = []
    def start(target, env=None, op="verify", fresh=True):
        module, theorem, goal = target
        manifest = tmp / (module + ".json")
        manifest.write_text(json.dumps(dict(targets=[module], modules=[b for b in graph if b["name"] in (module, SHARED)])))
        path = tmp / (module + ".goal")
        path.write_text(goal)
        args = [CLI, op, "--prepared", manifest, "--artifact-dir", store, "--json"]
        if fresh:
            args.append("--fresh")
        if op == "match":
            args.extend(["--theorem", theorem, "--expect", path])
        child = subprocess.Popen(args, cwd=project, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        processes.append(child)
        return child
    def finish(child, timeout=25):
        stdout, stderr = child.communicate(timeout=timeout)
        assert child.returncode == 0, (stdout, stderr)
        return json.loads(stdout)
    def waiting(child):
        return any("->" in line and str(child.pid) in line.split() for line in Path("/proc/locks").read_text().splitlines())
    a = (ALGEBRA, "Diamond.algebra", "7 + 0 = 7")
    b = (BOUNDS, "Diamond.bounds", "0 ≤ (7 : Nat)")
    wrapper = tmp / "gate"
    wrapper.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, str(Path(__file__).resolve())]) + ' "$@"\n')
    wrapper.chmod(0o755)
    gated = dict(os.environ, LECK_WORKER=str(wrapper), LECK_GATE_REAL=str(WORKER), LECK_GATE_DIR=str(tmp))
    try:
        with (store / "locks" / key).open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            left, right = start(a), start(b)
            for child in (left, right):
                wait_until(lambda: waiting(child), child)
            time.sleep(0.04)  # Both are known to be waiting. Make the millisecond counter observable.
            fcntl.flock(lock, fcntl.LOCK_UN)
            first = [finish(child) for child in (left, right)]
            deps = [row(r, SHARED) for r in first]
            assert sorted(m["replay_count"] for m in deps) == [0, 1]
            assert all(m["lock_wait_ms"] >= 25 for m in deps)
            fcntl.flock(lock, fcntl.LOCK_EX)
            assert all(m["replay_count"] == 0 for m in finish(start(a, fresh=False))["modules"])

        slow = start(a, gated, "match")
        wait_until((tmp / "paused").exists, slow)
        fast = finish(start(b, op="match"))
        assert fast["matches_goal"] and slow.poll() is None
        (tmp / "release").touch()
        resumed = finish(slow)
        assert resumed["matches_goal"]
        for case, previous in [(a, resumed), (b, fast)]:
            again = finish(start(case, op="match"))
            assert semantic(again) == semantic(previous) and again["audit"]["visited"] == 0
    finally:
        (tmp / "release").touch()
        for child in processes:
            if child.poll() is None:
                child.kill()
                child.wait()
    print("cold producers deduplicate, hot reads bypass a held key and independent audits complete concurrently", flush=True)


if __name__ == "__main__":
    if "LECK_GATE_REAL" in os.environ and len(sys.argv) > 1:
        sys.exit(gate_worker())
    with tempfile.TemporaryDirectory() as directory:
        suite(Path(directory))
        combined_replay(Path(directory) / "combined")
