"""Run with python3 -m unittest discover -s tests/compat/goldbach -p test_compare_mixed.py."""
import gzip
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import compare_mixed as bench

RESULTS = Path(__file__).parent / "results"


class MixedComparison(unittest.TestCase):
    def test_first_receipts(self):
        first = bench.archived_first_requests(RESULTS)
        self.assertEqual(first["fallback"]["issued_imports"], 803)
        self.assertEqual(first["fallback"]["pinned_imports"], 0)
        self.assertEqual(first["pinned"]["pinned_imports"], 805)

    def test_identical_inputs_and_rotated_coverage(self):
        # Use archived semantic fields and simulate only the modern judge envelope.
        with gzip.open(RESULTS / "resident-receipts.json.gz", "rt") as f:
            archive = json.load(f)
        first = bench.archived_first_requests(RESULTS)
        receipt = archive["receipts"][first["pinned"]["signature"]].copy()
        deps = archive["dependency_views"][receipt.pop("dependency_view")]
        receipt["policy"] = [archive["policy_lines"][k] for k in receipt.pop("policy_lines")]
        modules = [dict(name=n, key=k, state="reused", replay_count=0) for n, k in deps]
        name, key = receipt.pop("target")
        modules.append(dict(name=name, key=key, state="replayed", replay_count=1,
                            duration_ms=1, started_us=20))
        receipt.update(modules=modules, schema_version=2, module_outcome="verified",
                       goal_policy=dict(id="goldbach.fixture/v1", state="passed"),
                       goal_source=dict(text="fixture goal"), timings_ms=dict(prepare=1), query_ms={})
        mixed = dict(targets=[name], modules=[dict(name=m["name"]) for m in modules])
        configurations = []

        def measure(command, worker, directory, count):
            option, path = command[3:5]
            pin = json.loads(path.read_bytes())
            size = 0
            if option == "--pin-imports":
                bound = {m["name"] for m in pin["modules"]}
                self.assertNotIn(name, bound)
                self.assertTrue(set(pin["targets"]) <= bound)
                size = len(bound)
            else:
                self.assertEqual(option, "--authority")
                self.assertEqual(pin, mixed)
            configurations.append((size, tuple(pin["targets"])))
            rows = [dict(issued_imports=size)]
            batch = command[command.index("--requests") + 1]
            for line in batch.read_text().splitlines():
                request = json.loads(line)
                self.assertEqual(json.loads(Path(request["manifest"]).read_bytes()), mixed)
                self.assertEqual(request["theorem"], name)
                self.assertEqual(Path(request["expect"]).read_text(), "fixture goal")
                self.assertEqual(request["policy_input"], {"kind": "check"})
                rows.append(dict(id=request["id"], pinned_imports=size if size == 805 else 0,
                                 report=receipt))
            return rows, dict(setup_wall_ms=0, total_wall_ms=count, receipt_ms=[1]*count)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixtures = root / "fixtures"
            fixtures.mkdir()
            (fixtures / "mixed.json").write_text(json.dumps(mixed))
            (fixtures / "mixed.expect").write_text("fixture goal")
            (fixtures / "mixed.request.json").write_text('{"kind":"check"}')
            for part in ("records", "objects", "queries/records", "queries/objects"):
                (root / "store" / part).mkdir(parents=True)
            args = SimpleNamespace(scratch=root, project=root, judge=root / "judge",
                                   work=root / "bench", rounds=5, count=2)
            with patch.object(bench, "measure", measure), patch("builtins.print"):
                bench.run(args)
            for offset in range(5):
                self.assertEqual(set(configurations[offset::5]), {
                    (0, (name,)), (803, ("Main",)), (804, ("Main", bench.COMMUNITY[0])),
                    (804, ("Main", bench.COMMUNITY[1])), (805, ("Main", *bench.COMMUNITY)),
                })
            summary = json.loads((args.work / "summary.json").read_bytes())
            self.assertEqual(len(summary), 25)
            for trial in summary:
                self.assertEqual(len(trial["samples"]), 2)
                for sample in trial["samples"]:
                    self.assertEqual(sample["signature"], first["pinned"]["signature"])
                    if trial["issued_imports"] in (803, 804):
                        self.assertEqual(sample["path"], "fallback")

        modules[0]["replay_count"] = 1
        with self.assertRaisesRegex(ValueError, "warm store"):
            bench.check_report(dict(report=receipt, pinned_imports=0))
