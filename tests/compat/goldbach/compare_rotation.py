"""Time 32 different full-GRH submissions across a worker replacement on Linux."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from compare_sessions import clone_seed, measure, signature
from fixtures import sha


def compile_manifests(directory, scratch):
    template = json.loads((scratch / "fixtures/grh.json").read_bytes())
    deps = [m for m in template["modules"] if m["name"] != template["targets"][0]]
    src = directory / "src"
    directory.mkdir()
    for index in range(32):
        name = f"Conjectures.Cuts.ResidentLong{index+1:02}"
        source = src / (name.replace(".", "/") + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(f"import Mathlib\nimport Main\n\ntheorem {name} : RiemannHypothesis := riemannHypothesis\n")
        dest = source.with_suffix(".olean")
        subprocess.run(["lean", "-j1", "--tstack=65536", "--root=" + str(src), "-o", dest, source],
                       cwd=src, env=dict(os.environ, LEAN_NUM_THREADS="1"), check=True)
        target = dict(name=name, path=str(dest), sha256=[sha(dest)])
        (directory / f"{index}.json").write_text(json.dumps(dict(
            targets=[name], baseline=template["baseline"], modules=[target, *deps])))


def children(pid):
    try:
        return Path(f"/proc/{pid}/task/{pid}/children").read_text().split()
    except (FileNotFoundError, ProcessLookupError):
        return []


def worker_observer():
    generations = {}
    def observe(time_pid):
        for judge in children(time_pid):
            for pid in children(judge):
                try:
                    path = Path("/proc") / pid
                    if (path / "cmdline").read_bytes().rstrip(b"\0").split(b"\0")[-1] != b"serve":
                        continue
                    rss = next(int(line.split()[1]) for line in (path / "status").read_text().splitlines()
                               if line.startswith("VmRSS:"))
                    return dict(generation=generations.setdefault(pid, len(generations) + 1), rss_kib=rss)
                except (FileNotFoundError, ProcessLookupError):
                    continue
        # The driver can release a worker immediately after its last report.
        return None
    return observe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("scratch", "seed", "imports", "work", "judge", "worker"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--manifests", type=Path, help="use an existing directory of 32 compiled fixtures")
    args = parser.parse_args()
    scratch, work, seed = (p.resolve() for p in (args.scratch, args.work, args.seed))
    work.mkdir(parents=True, exist_ok=False)
    if args.manifests:
        manifests = args.manifests.resolve()
    else:
        manifests = work / "manifests"
        compile_manifests(manifests, scratch)
    submissions = []
    for i in range(32):
        manifest = manifests / f"{i}.json"
        submissions.extend([manifest, json.loads(manifest.read_bytes())["targets"][0]])

    expected, trials = {}, []
    for limit in (16, 64):
        directory = work / str(limit)
        directory.mkdir()
        store = directory / "store"
        clone_seed(seed, store)
        cmd = [args.judge.resolve(), "--warm-imports", args.imports.resolve(), "--max-requests", str(limit),
               store, scratch / "fixtures/grh.stmt", *submissions]
        rows, cost = measure(cmd, args.worker.resolve(), directory, 32, worker_observer())
        assert rows[0]["issued_imports"] == rows[0]["warmed_prefix"] == 803
        checks = []
        for row in rows[1:]:
            report = row["report"]
            modules = report["modules"]
            target = modules[-1]
            assert report["code"] == "matched" and report["policy"][-1].startswith("ACCEPTED")
            assert len(modules) == 804 and row["pinned_imports"] == 803
            assert target["replay_count"] == sum(m["replay_count"] for m in modules) == 1
            assert not (seed / "records" / (target["key"] + ".leck")).exists()
            assert report["audit"]["visited"] > 0 and report["audit"]["cached"] > 0
            digest = signature(report)
            assert expected.setdefault(target["name"], digest) == digest
            checks.append(dict(name=target["name"], signature=digest))
        assert len(expected) == 32
        observed = cost["workers"][1:]
        assert observed[0]["generation"] == 1
        assert observed[16]["generation"] == 1 + 16//limit
        for i, sample in enumerate(observed, 1):
            if sample is None:
                assert i in (limit, 32)
            else:
                assert sample["generation"] == 1 + (i-1)//limit
        trials.append(dict(limit=limit, checks=checks, **cost))
        (work / "summary.json").write_text(json.dumps(trials, indent=2) + "\n")
        print(f"limit {limit}: request 1 {cost['receipt_ms'][0]} ms, request 17 {cost['receipt_ms'][16]} ms", flush=True)


if __name__ == "__main__":
    main()
