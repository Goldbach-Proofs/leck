"""Measure incomplete import snapshots against the same precompiled mixed proof."""
import argparse
import gzip
import json
from pathlib import Path

from compare_sessions import clone_seed, measure, signature
from fixtures import COMMUNITY, MIXED


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pin_manifest(mixed, roots):
    """Change only what the controller pins. Every request keeps the full manifest."""
    omit = {MIXED} | (set(COMMUNITY) - set(roots))
    modules = [b for b in mixed["modules"] if b["name"] not in omit]
    return {**mixed, "targets": ["Main", *roots], "modules": modules}


def check_report(row):
    report = row["report"]
    require(report["schema_version"] == 2 and report["module_outcome"] == "verified"
            and report["outcome"] == "verified" and report["code"] == "matched"
            and report["matches_goal"] and report["module"] == report["theorem"] == MIXED,
            "mixed judgment failed")
    require(report["goal_policy"]["id"] == "goldbach.fixture/v1"
            and report["goal_policy"]["state"] == "passed"
            and report["policy"][-1].startswith("ACCEPTED (check):"), "fixture policy failed")
    *deps, target = report["modules"]
    require(len(deps) == 805 and target["name"] == MIXED
            and target["state"] == "replayed" and target["replay_count"] == 1,
            "expected 805 imports and one fresh target replay")
    require(all(m["state"] == "reused" and m["replay_count"] == 0 for m in deps),
            "expected a warm store including both community modules")
    return dict(signature=signature(report), pinned_imports=row["pinned_imports"],
                prepare_ms=report["timings_ms"]["prepare"], dispatch_ms=target["started_us"]/1000,
                target_ms=target["duration_ms"], kernel_ms=target.get("replay_ms"),
                query_ms=report["query_ms"], target_replays=target["replay_count"],
                dependency_replays=sum(m["replay_count"] for m in deps))


def archived_first_requests(results):
    """Check the historical signatures and compare just the first request of each arm."""
    with gzip.open(results / "resident-receipts.json.gz", "rt", encoding="utf-8") as f:
        archive = json.load(f)
    costs = json.loads((results / "resident-imports.json").read_bytes())["mixed"]
    first = {}
    for trial in archive["trials"]:
        mode = trial["mode"]
        if trial["experiment"] != "mixed-trials" or mode not in ("pinned", "fallback"):
            continue
        require(mode not in first, f"duplicate archived trial: {mode}")
        sample = trial["samples"][0]
        report = archive["receipts"][sample["signature"]].copy()
        report["policy"] = [archive["policy_lines"][key] for key in report["policy_lines"]]
        deps = archive["dependency_views"][report["dependency_view"]]
        report["modules"] = [dict(name=n, key=k) for n, k in [*deps, report["target"]]]
        require(signature(report) == sample["signature"] and report["code"] == "matched"
                and report["module"] == MIXED and len(deps) == 805, "invalid archived receipt")
        require(sample["target_replays"] == 1 and sample["dependency_replays"] == 0,
                "unexpected archived replay counts")
        cost = costs["mixed-trials/" + mode]
        require(cost["receipt_ms"][0] == sample["wall_ms"]
                and cost["pinned_dependencies"][0] == sample["pinned_imports"],
                "timing archives disagree")
        first[mode] = dict(sample, issued_imports=trial["setup"]["issued_imports"],
                           setup_wall_ms=cost["setup_ms"])
    require(set(first) == {"pinned", "fallback"}, "missing archived trial")
    require(first["pinned"]["signature"] == first["fallback"]["signature"],
            "judgment or ordered module keys differ")
    return first


def run(args):
    scratch, work = args.scratch.resolve(), args.work.resolve()
    manifest = scratch / "fixtures/mixed.json"
    mixed = json.loads(manifest.read_bytes())
    names = [m["name"] for m in mixed["modules"]]
    require(mixed["targets"] == [MIXED] and len(names) == len(set(names)) == 806
            and {MIXED, "Main", *COMMUNITY} <= set(names), "unexpected mixed fixture")
    work.mkdir(parents=True, exist_ok=False)
    # Either community root can be pinned alone. Include both controls to
    # separate the identity of a missing import from the number of imports.
    configs = [("ordinary", 0, "--authority", manifest)]
    for roots in ([], COMMUNITY[:1], COMMUNITY[1:], COMMUNITY):
        pin = pin_manifest(mixed, roots)
        size = len(pin["modules"])
        mode = "grh" if not roots else "full" if roots == COMMUNITY else roots[0].split(".")[-1]
        path = work / f"imports-{mode}.json"
        path.write_text(json.dumps(pin))
        configs.append((mode, size, "--pin-imports", path))

    goal = scratch / "fixtures/mixed.expect"
    statement = goal.read_text(encoding="utf-8")
    request = dict(op="match", manifest=str(manifest), theorem=MIXED, expect=str(goal),
                   policy_input=json.loads((scratch / "fixtures/mixed.request.json").read_bytes()))
    batch = work / "requests.jsonl"
    batch.write_text("".join(json.dumps(dict(request, id=str(i))) + "\n" for i in range(args.count)))
    expected = None
    trials = []
    for i in range(args.rounds):
        start = i % len(configs)
        for mode, size, option, path in configs[start:] + configs[:start]:
            directory = work / f"{i+1}-{mode}"
            directory.mkdir()
            store = directory / "store"
            clone_seed(scratch / "store", store)
            command = [args.judge.resolve(), "--toolchain-dir", args.project.resolve(),
                       option, path, "--requests", batch, store]
            rows, cost = measure(command, scratch / "policy-worker", directory, count=args.count)
            require(len(rows) == args.count + 1 and rows[0]["issued_imports"] == size,
                    f"unexpected setup or request count in {directory}")
            samples = []
            for j, row in enumerate(rows[1:]):
                require(row["id"] == str(j), "request order changed")
                sample = check_report(row)
                require(row["report"]["goal_source"]["text"] == statement,
                        "effective proposition changed")
                require({m["name"] for m in row["report"]["modules"]} == set(names),
                        "unexpected import closure")
                used = sample["pinned_imports"]
                require(0 <= used <= size and (size != 805 or used == 805),
                        f"unexpected pin usage in {directory}")
                sample["path"] = ("ordinary" if not size else "fallback" if not used
                                  else "full" if used == 805 else "partial")
                if expected is None:
                    expected = sample["signature"]
                require(sample["signature"] == expected, "judgment or ordered module keys differ")
                samples.append(sample)
            trials.append(dict(round=i+1, mode=mode, issued_imports=size, samples=samples, **cost))
            (work / "summary.json").write_text(json.dumps(trials, indent=2) + "\n")
            print(f"round {i+1} {mode} issued={size} pinned={samples[0]['pinned_imports']} "
                  f"setup={cost['setup_wall_ms']} ms first={cost['receipt_ms'][0]} ms "
                  f"batch={cost['total_wall_ms']} ms", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("archive", help="inspect the bundled historical first receipts")
    bench = commands.add_parser("run", help="measure a single judge build with five import sets")
    for name in ("project", "scratch", "judge", "work"):
        bench.add_argument("--" + name, type=Path, required=True)
    bench.add_argument("--rounds", type=int, default=5)
    bench.add_argument("--count", type=int, default=5)
    args = parser.parse_args()
    if args.mode == "archive":
        print(json.dumps(archived_first_requests(Path(__file__).parent / "results"), indent=2))
    elif args.rounds < 1 or args.count < 1:
        parser.error("--rounds and --count must be positive")
    else:
        run(args)


if __name__ == "__main__":
    main()
