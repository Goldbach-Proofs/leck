"""Compare two resident drivers on the same ten compiled GRH submissions and seed store."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import time


def clone_seed(seed, directory):
    # Leck publishes both objects and records by atomic replacement. Each trial gets its
    # own directories and locks. Run this experiment on the same filesystem as the seed.
    for part in ("records", "objects", "queries/records", "queries/objects"):
        shutil.copytree(seed / part, directory / part, copy_function=os.link)


def signature(report):
    fields = {key: report[key] for key in ("outcome", "code", "module", "theorem", "type", "axioms",
                                           "goal", "goal_references", "goal_axioms", "matches_goal", "policy")}
    fields["module_keys"] = [(module["name"], module["key"]) for module in report["modules"]]
    return hashlib.sha256(json.dumps(fields, sort_keys=True).encode()).hexdigest()


def measure(command, worker, directory, count=10, observe=None):
    times = directory / "time.txt"
    stderr = directory / "stderr.txt"
    output = directory / "reports.jsonl"
    start = previous = time.monotonic_ns()
    intervals = []
    observations = []
    with output.open("wb") as log, stderr.open("wb") as errors:
        with subprocess.Popen(["/usr/bin/time", "-f", "%e %M", "-o", str(times), *map(str, command)],
                              stdout=subprocess.PIPE, stderr=errors,
                              env=dict(os.environ, FIXTURE_KIND="check", LECK_WORKER=str(worker))) as run:
            for line in run.stdout:
                now = time.monotonic_ns()
                intervals.append(round((now - previous) / 1e6, 3))
                previous = now
                if observe is not None:
                    observations.append(observe(run.pid))
                log.write(line)
            if run.wait():
                raise RuntimeError(f"judge failed; see {stderr}")
    end_ms = round((time.monotonic_ns() - start) / 1e6, 3)
    reports = [json.loads(line) for line in output.read_bytes().splitlines()]
    assert len(reports) == len(intervals) == count + 1
    cost = dict(setup_wall_ms=intervals[0], receipt_ms=intervals[1:],
                total_wall_ms=end_ms, peak_rss_kib=int(times.read_text().split()[1]))
    if observe is not None:
        cost["workers"] = observations
    return reports, cost


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("scratch", "seed", "work", "baseline-judge", "judge", "baseline-worker", "worker"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--pairs", type=int, default=3)
    parser.add_argument("--warm", action="store_true", help="restore the verified prefix during setup")
    args = parser.parse_args()
    if args.pairs < 1:
        parser.error("--pairs must be positive")
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    scratch, seed = args.scratch.resolve(), args.seed.resolve()
    grh = json.loads((scratch / "fixtures/grh.json").read_bytes())
    # Issue only the dependency roots. No submission file is opened by the pinning step.
    roots = {**grh, "targets": ["Main"],
             "modules": [b for b in grh["modules"] if b["name"] != grh["targets"][0]]}
    assert len(roots["modules"]) == 803
    pinned = work / "imports.json"
    pinned.write_text(json.dumps(roots))
    submissions = []
    for i in range(10):
        manifest = scratch / "resident" / f"{i}.json"
        target = json.loads(manifest.read_bytes())["targets"][0]
        submissions.extend([manifest, target])

    expected = {}
    trials = []
    for pair in range(args.pairs):
        for mode in (("baseline", "pinned") if pair % 2 == 0 else ("pinned", "baseline")):
            directory = work / f"{pair + 1}-{mode}"
            directory.mkdir()
            store = directory / "store"
            clone_seed(seed, store)
            command = ([args.baseline_judge.resolve()] if mode == "baseline" else
                       [args.judge.resolve(), "--warm-imports" if args.warm else "--pin-imports", pinned])
            command.extend([store, scratch / "fixtures/grh.stmt", *submissions])
            worker = args.baseline_worker if mode == "baseline" else args.worker
            rows, cost = measure(command, worker.resolve(), directory)
            if mode == "pinned":
                assert rows[0]["issued_imports"] == 803
                if args.warm:
                    assert rows[0]["warmed_prefix"] == 803
                    cost["warm_ms"] = rows[0]["warm_ms"]
            details = []
            for i, row in enumerate(rows[1:]):
                report = row["report"]
                modules = report["modules"]
                target = modules[-1]
                assert report["code"] == "matched" and report["policy"][-1].startswith("ACCEPTED")
                assert len(modules) == 804 and target["replay_count"] == 1
                assert sum(m["replay_count"] for m in modules) == 1
                assert not (seed / "records" / (target["key"] + ".leck")).exists()
                assert report["audit"]["visited"] > 0 and report["audit"]["cached"] > 0
                if mode == "pinned":
                    assert row["pinned_imports"] == 803
                identity = signature(report)
                assert expected.setdefault(i, identity) == identity, f"changed judgment for {target['name']}"
                details.append(dict(name=target["name"], signature=identity, library_ms=row["elapsed_ms"],
                                    prepare_ms=report["timings_ms"]["prepare"], target_ms=target["duration_ms"],
                                    dispatch_ms=target["started_us"]/1000, query_ms=report["query_ms"],
                                    audit=report["audit"]))
            trials.append(dict(pair=pair+1, mode=mode, judgments=details, **cost))
            print(f"{mode} {pair+1}: setup {cost['setup_wall_ms']} ms, "
                  f"median receipt {statistics.median(cost['receipt_ms']):.1f} ms", flush=True)
            (work / "summary.json").write_text(json.dumps(trials, indent=2) + "\n")


if __name__ == "__main__":
    main()
