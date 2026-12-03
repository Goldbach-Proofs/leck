"""Measure ten distinct submissions sharing the full GRH closure in one native session."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from fixtures import sha

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("scratch","project","judge","worker","store"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--pin-imports", action="store_true", help="exercise the v0.3 JSON Lines consumer with a verified Main snapshot")
    args = parser.parse_args()
    scratch = args.scratch.resolve()
    project = args.project.resolve()
    template = json.loads((scratch / "fixtures/grh.json").read_bytes())
    original = template["targets"][0]
    imports = [b for b in template["modules"] if b["name"] != original]
    assert len(imports) == 803
    directory = scratch / "resident"
    directory.mkdir(exist_ok=True)
    roots = [project / ".lake/build/lib/lean", scratch / "lib",
             *sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1",
               LECK_WORKER=str(args.worker.resolve()), FIXTURE_KIND="check")
    expected = scratch / "fixtures/grh.stmt"
    command = [str(args.judge.resolve()), str(args.store.resolve()), str(expected)]
    requests = []
    for index in range(10):
        name = "Conjectures.Cuts.Resident" + chr(ord("A")+index)
        source = directory / (name.replace(".", "/") + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("import Mathlib\nimport Main\n\ntheorem " + name +
                          " : RiemannHypothesis := riemannHypothesis\n")
        dest = source.with_suffix(".olean")
        subprocess.run(["lean","-j1","--tstack=65536","--root="+str(directory),"-o",dest,source],
                       cwd=directory, env=env, check=True)
        manifest = directory / (str(index) + ".json")
        manifest.write_text(json.dumps(dict(targets=[name], baseline=template["baseline"],
            modules=[dict(name=name,path=str(dest),sha256=[sha(dest)]), *imports])))
        command.extend([str(manifest),name])
        requests.append(dict(id=str(index + 1), op="match", manifest=manifest.name, theorem=name,
                             expect=str(expected), policy_input={"kind": "check"}))
    if args.pin_imports:
        pin = directory / "imports.json"
        pin.write_text(json.dumps(dict(targets=["Main"], modules=imports, baseline=template["baseline"])))
        batch = directory / "requests.jsonl"
        batch.write_text("".join(json.dumps(row) + "\n" for row in requests))
        command = [str(args.judge.resolve()), "--pin-imports", str(pin), str(args.store.resolve()), "--requests", str(batch)]
    log = directory / "judgments.jsonl"
    with log.open("w") as out:
        subprocess.run(["/usr/bin/time","-f","%e %M","-o",str(directory/"time.txt"),*command],
                       stdout=out,cwd=directory,env=env,check=True)
    rows=[json.loads(line) for line in log.read_text().splitlines()]
    assert len(rows)==11
    for r in rows[1:]:
        proof=r["report"]
        if args.pin_imports:
            assert r["pinned_imports"] == 803 and proof["schema_version"] == 2
            assert proof["goal_policy"] == {"id": "goldbach.fixture/v1", "state": "passed"}
        assert proof["matches_goal"] and proof["code"]=="matched" and proof["policy"][-1].startswith("ACCEPTED")
        assert sum(m["replay_count"] for m in proof["modules"])==1
        assert proof["modules"][-1]["replay_count"]==1 and len(proof["modules"])==804
        assert proof["audit"]["cached"]>0
    print(json.dumps({"setup_ms":rows[0]["setup_ms"],"elapsed_ms":[r["elapsed_ms"] for r in rows[1:]],
                      "wall_seconds_and_rss_kib":(directory/"time.txt").read_text().strip()}),flush=True)

if __name__=="__main__":
    main()
