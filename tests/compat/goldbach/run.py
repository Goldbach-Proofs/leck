"""Offline comparison with the pinned project checker. All writes go into the scratch directory."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import time

from fixtures import CHECKER_SHA256, COMMUNITY, FAMILY, MIXED, effective_proposition, generate, sha

def measured(argv, env, cwd, log, allowed):
    start = time.monotonic()
    mem = log.with_suffix(log.suffix + ".rss")
    result = subprocess.run(["/usr/bin/time", "-f", "%M", "-o", str(mem), *map(str, argv)],
                            cwd=cwd, env=env, capture_output=True, text=True)
    log.write_text(result.stdout)
    log.with_suffix(log.suffix + ".stderr").write_text(result.stderr)
    info = {"exit": result.returncode, "seconds": round(time.monotonic() - start, 3),
            "rss_kib": int(mem.read_text().splitlines()[-1])}
    if result.returncode not in allowed:
        raise RuntimeError(f"{argv} returned {result.returncode}: {result.stderr[-1000:]} {result.stdout[-1500:]}")
    return result.stdout, info


def environment(args):
    roots = [args.project / ".lake/build/lib/lean", args.scratch / "lib", args.worker.parent]
    roots += sorted((args.project / ".lake/packages").glob("*/.lake/build/lib/lean"))
    # A Lean package is selected by its root. Prefer the freshly compiled fixture copies.
    path = os.pathsep.join(map(str, [roots[1], roots[0], *roots[2:]]))
    env = dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1", TMPDIR=str(args.scratch / "tmp"))
    return env, roots


def setup(args, env, roots):
    scratch, project = args.scratch, args.project
    cases = generate(project, args.catalogue, scratch)
    src, lib = scratch / "src", scratch / "lib"
    names = [*reversed(COMMUNITY), MIXED, *dict.fromkeys(c[1] for c in cases if c[1] != MIXED)]
    for name in names:
        file = Path(name.replace(".", "/"))
        dest = (lib / file).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        source = (src / file).with_suffix(".lean")
        # Recompile the fixture sources from the immutable input. A second phase
        # reads the exact same private copies as the reference checker.
        subprocess.run(["lean", "-j1", "--tstack=65536", "--root=" + str(src), "-o", dest, source],
                       cwd=src, env=env, check=True)
    baseline_files = [project / n for n in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")]
    for root in [*roots[3:], roots[0] / "ResearchSupport"]:
        baseline_files.extend(p for p in root.rglob("*.olean*") if p.name.endswith((".olean", ".olean.server", ".olean.private")))
    foundation = hashlib.sha256()
    for p in sorted(baseline_files):
        foundation.update(str(p.relative_to(project)).encode() + b"\0" + bytes.fromhex(sha(p)))
    baseline = {"modules": ["Mathlib", "ResearchSupport.Defs"], "identity": foundation.hexdigest(),
                "search_path": list(map(str, [roots[0], *roots[3:]]))}
    names_by_root = {}
    grh = {}
    for head in ("Lib", "New", "Main", "Statements"):
        paths = (roots[0] / head).rglob("*.olean") if (roots[0] / head).is_dir() else [(roots[0] / head).with_suffix(".olean")]
        for p in paths:
            name = ".".join(p.relative_to(roots[0]).with_suffix("").parts)
            grh[name] = p
    assert len(grh) == 803, len(grh)
    for n in names:
        names_by_root[n] = (lib / n.replace(".", "/")).with_suffix(".olean")
    def bindings(paths):
        return [{"name": n, "path": str(p), "sha256": [sha(p)]} for n, p in paths.items()]
    grh_bindings = bindings(grh)
    candidates = {e["name"]: e for e in bindings(names_by_root)}
    for label, name, _, _ in cases:
        deps = [candidates[name]]
        if label == "assembly":
            deps.extend(candidates[FAMILY + n] for n in ("TwoPremises", "ChildB", "ChildC"))
        if label == "mixed":
            deps.extend(candidates[n] for n in COMMUNITY)
        if label in ("grh", "mixed"):
            deps.extend(grh_bindings)
        (scratch / "fixtures" / (label + ".json")).write_text(json.dumps(
            {"targets": [name], "modules": deps, "baseline": baseline}))


def compare(args, env):
    spec = importlib.util.spec_from_file_location("pinned_manifest", args.manifest)
    manifest = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(manifest)
    scratch = args.scratch
    wrapper = scratch / "policy-worker"
    wrapper.write_text("#!/bin/sh\nset -eu\ncase \"$1\" in\ncapabilities|serve) export LEAN_PATH="
                       + shlex.quote(env["LEAN_PATH"]) + "\nexec " + shlex.quote(str(args.policy_worker.resolve()))
                       + ' "$@" ;;\n*) exec ' + shlex.quote(str(args.worker)) + ' "$@" ;;\nesac\n')
    wrapper.chmod(0o755)
    rows = json.loads((scratch / "fixtures/cases.json").read_text())
    # The host admits the immutable definitions root before issuing statements against it.
    if args.phase != "reference":
        measured([args.policy_worker, "validate-foundation"], env, scratch,
                 scratch / "logs" / (args.phase + ".foundation"), {0})
    results = []
    for label, name, kind, accepted in rows:
        if args.phase == "small" and label in ("grh", "mixed"):
            continue
        if args.phase not in ("small", "reference") and label != args.phase:
            continue
        stmt = scratch / "fixtures" / (label + ".stmt")
        checker = args.project / ".lake/build/bin/checklemma"
        mode = []
        if args.reference_cache and label in ("grh", "mixed"):
            mode = ["--check-with-grh" if label == "grh" else "--check-with-mixed"]
        log = scratch / "logs" / (label + ".gold")
        expected = {0} if accepted else {1}
        if args.reference_log_dir:
            prior = args.reference_log_dir
            golden = (prior / (label + ".out")).read_text()
            reference = json.loads((prior / (label + ".json")).read_bytes())
            assert reference.get("fallback", reference)["exit"] in expected and golden.strip(), label
        else:
            golden, reference = measured([checker, *mode, name, stmt, kind], env, scratch, log, expected | {4})
        if not args.reference_log_dir and reference["exit"] == 4:
            reference["cache_fallback"] = True
            fallback_log = scratch / "logs" / (label + ".gold.full")
            golden, fallback = measured([checker, name, stmt, kind], env, scratch, fallback_log, expected)
            reference["fallback"] = fallback
        if args.phase == "reference":
            out = scratch / "logs/reference"
            out.mkdir(exist_ok=True)
            (out / (label + ".out")).write_text(golden)
            (out / (label + ".json")).write_text(json.dumps(reference))
            continue
        original = stmt.read_text()
        effective = scratch / "fixtures" / (label + ".expect")
        if kind != "reduce":
            effective.write_text(effective_proposition(kind, original))
        policy_input = scratch / "fixtures" / (label + ".request.json")
        policy_input.write_text(json.dumps({"kind": kind, "statement": original}))
        runs = []
        for attempt in range(4 if label in ("grh", "mixed") else 2 if accepted else 1):
            paired = None
            if args.pair_reference and attempt:
                pair_log = scratch / "logs" / f"{label}.reference.{attempt}"
                pair_output, paired = measured([checker, *mode, name, stmt, kind], env, scratch,
                                               pair_log, expected | {4})
                if paired["exit"] == 4:
                    fast_path = paired
                    pair_output, full = measured([checker, name, stmt, kind], env, scratch,
                                                 pair_log.with_suffix(".full." + str(attempt)), expected)
                    paired = dict(exit=full["exit"], seconds=round(fast_path["seconds"] + full["seconds"], 3),
                                  rss_kib=max(fast_path["rss_kib"], full["rss_kib"]), cache_fallback=True,
                                  fast_path=fast_path, fallback=full)
                    pair_log.write_text(pair_output)
                assert pair_output == golden, f"{label}: reference result changed between runs"
            log = scratch / "logs" / f"{label}.leck.{attempt}.json"
            prepared = scratch / "fixtures" / (label + ".json")
            if kind == "reduce":
                requests = scratch / "fixtures" / (label + ".jsonl")
                requests.write_text(json.dumps(dict(id=label, op="match", manifest=prepared.name,
                    theorem=name, expect=stmt.name, policy_input=json.loads(policy_input.read_text()),
                    inspect_premises_with="goldbach.premises/v1")) + "\n")
                argv = [args.judge, "--requests", requests, "--authority", prepared, scratch / "store"]
            else:
                argv = [args.cli, "match", "--theorem", name, "--expect", effective, "--policy-input", policy_input,
                        "--prepared", prepared, "--artifact-dir", scratch / "store", "--fresh", "-j1", "-t1", "--json"]
            data, cost = measured(argv, dict(env, LECK_WORKER=str(scratch / "policy-worker")), scratch, log, expected)
            if kind == "reduce":
                setup, result = map(json.loads, data.splitlines())
                assert setup["issued_imports"] == 0 and result["id"] == label
                reply = result["report"]
                inspection = reply["inspection"]
                assert inspection["inspector"] == "goldbach.premises/v1" and inspection["theorem"] == name
                cost["reference_goal"] = inspection["reference"]
                if inspection["state"] == "inspected":
                    effective.write_text(" → ".join(f"({p})" for p in [*inspection["value"], original]))
            else:
                reply = json.loads(data)
            assert reply["module_outcome"] == "verified", reply
            cost["original_sha256"] = sha(stmt)
            if reply.get("stage") != "inspection":
                assert reply["schema_version"] == 2 and reply["goal_policy"]["id"] == "goldbach.fixture/v1", reply
                assert reply["goal_source"]["text"] == effective.read_text(), label
                cost["effective_sha256"] = sha(effective)
                cost["frozen_goal"] = reply["goal"]
            if paired:
                cost["paired_reference"] = paired
            target = next(m for m in reply["modules"] if m["name"] == name)
            assert target["replay_count"] == 1, target
            if accepted:
                proof = (scratch / "src" / (name.replace(".", "/") + ".lean")).read_bytes()
                def read(n):
                    local = scratch / "src" / (n.replace(".", "/") + ".lean")
                    if local.exists():
                        return local.read_bytes()
                    return manifest.trusted_source(args.project, n).read_bytes()
                assert reply["matches_goal"] and reply["code"] == "matched" and reply["goal_policy"]["state"] == "passed", reply
                start = time.monotonic_ns()
                expected_manifest = manifest.build_manifest(golden, name, proof, read, kind)
                reference_ns = time.monotonic_ns() - start
                start = time.monotonic_ns()
                actual_manifest = manifest.build_manifest("\n".join(reply["policy"]), name, proof, read, kind)
                cost["manifest_ms"] = {"reference": round(reference_ns / 1e6, 3),
                                       "candidate": round((time.monotonic_ns() - start) / 1e6, 3)}
                assert expected_manifest == actual_manifest, label
                reference_axioms = re.search(r"; axioms \[([^\]]*)\]", golden).group(1)
                assert sorted(filter(None, map(str.strip, reference_axioms.split(",")))) == sorted(reply["axioms"])
                if kind == "reduce":
                    assert actual_manifest["children"] == reply["inspection"]["value"]
                    assert 2 <= len(actual_manifest["children"]) <= 4
                cost["manifest_sha256"] = hashlib.sha256(json.dumps(actual_manifest, sort_keys=True).encode()).hexdigest()
            else:
                def reject(text):
                    return re.search(r"REJECTED \(([^)]+)\)", text).group(1)
                actual = "statement" if reply["code"] == "goal_mismatch" else reject(reply["reason"])
                assert reject(golden) == actual, (golden, reply)
                cost["class"] = reject(golden)
            deps = [m for m in reply["modules"] if m["name"] != name]
            cost.update(dependencies=len(deps), replayed_imports=sum(m["replay_count"] for m in deps),
                        target_replays=target["replay_count"], audit=reply.get("audit"), code=reply["code"],
                        goal_cache_hit=reply.get("goal_cache_hit"), axioms=reply.get("axioms"),
                        timings_ms=reply.get("timings_ms"), query_ms=reply.get("query_ms"))
            if label in ("grh", "mixed"):
                assert len(deps) == (803 if label == "grh" else 805), (label, len(deps))
            if attempt >= 1:
                assert all(m["state"] == "reused" and m["replay_count"] == 0 for m in deps), label
                assert reply["audit"]["visited"] == 0 and reply["goal_cache_hit"], label
            if label == "mixed":
                assert {m["name"] for m in deps} >= {"Main", *COMMUNITY}
            runs.append(cost)
        results.append({"case": label, "accepted": accepted, "reference": reference, "leck": runs})
        print(json.dumps(results[-1]), flush=True)
        (scratch / "logs" / (args.phase + ".results.json")).write_text(json.dumps(results, indent=2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=["setup", "reference", "small", "grh", "mixed"])
    for n in ("project", "catalogue", "manifest", "scratch", "cli", "worker"):
        p.add_argument("--" + n, type=Path, required=True)
    p.add_argument("--reference-cache", action="store_true", help="use the reference checker's /replay-in view")
    p.add_argument("--pair-reference", action="store_true",
                   help="run the reference in a fresh process before each hot repeat")
    p.add_argument("--reference-log-dir", type=Path,
                   help="compare against previously measured .out and .json files from the same immutable inputs")
    p.add_argument("--policy-worker", type=Path, required=True, help="native executable built by build-policy.sh")
    p.add_argument("--judge", type=Path, help="Rust judge example built from the same revision (source-only reductions)")
    args = p.parse_args()
    args.judge = (args.judge or args.cli.parent / "examples/judge").resolve()
    for n in ("project", "catalogue", "manifest", "scratch", "cli", "worker"):
        setattr(args, n, getattr(args, n).resolve())
    assert sha(args.project / "CheckLemma.lean") == CHECKER_SHA256
    for sub in ("logs", "tmp"):
        (args.scratch / sub).mkdir(parents=True, exist_ok=True)
    env, roots = environment(args)
    if args.phase == "setup":
        setup(args, env, roots)
    else:
        compare(args, env)


if __name__ == "__main__":
    main()
