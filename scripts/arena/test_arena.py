"""Tests for the verdict and measurement paths, without downloading Arena."""
import hashlib
import io
import tarfile
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest.mock import patch

from inputs import Case, select, unpack
from measure import agrees, cachegrind_instructions, instructions, measure
from run import summary


class ArenaTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.path = self.root / "case.ndjson"
        self.path.write_bytes(b"abc")
        self.case = Case("example", "reject", 3, hashlib.sha256(b"abc").hexdigest(), 5)

    def test_pinned_coverage(self):
        cases = select("all")
        self.assertEqual(Counter(c.expected for c in cases), {"accept": 150, "reject": 98, "either": 30})
        self.assertEqual(Counter(c.suite for c in cases),
                         {"small": 238, "mathlib": 2, "core": 33, "cedar": 1, "cslib": 1,
                          "con-leche": 1, "navier-stokes-euler": 1, "reachability": 1})

    def test_verdict_requires_a_decision(self):
        for code in (0, 1, 2, 3, -9, 124, 137):
            self.assertEqual(agrees("reject", code), code == 1)
            self.assertEqual(agrees("accept", code), code == 0)
            self.assertEqual(agrees("either", code), code in (0, 1))

    def test_archive_requires_all_pinned_regular_files_exactly_once(self):
        archive = self.root / "tests.tar.gz"
        for i, entries in enumerate([[], [tarfile.SYMTYPE], [tarfile.REGTYPE] * 2, [tarfile.REGTYPE]]):
            with tarfile.open(archive, "w:gz") as tar:
                for kind in entries:
                    info = tarfile.TarInfo(self.case.member)
                    info.type = kind
                    info.size = 3
                    tar.addfile(info, io.BytesIO(b"abc"))
            dest = self.root / str(i)
            if i < 3:
                with self.assertRaises(ValueError):
                    unpack(archive, dest, [self.case])
            else:
                unpack(archive, dest, [self.case])
                self.case.check(dest / "example.ndjson")

    def test_corrupt_input_never_runs(self):
        self.path.write_bytes(b"xyz")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            measure(self.case, self.path, Path("missing"), False)

    def test_perf_json(self):
        for raw in ("<not supported>", "0", "NaN", "inf"):
            self.path.write_text('{"event":"instructions","counter-value":"' + raw + '"}')
            self.assertIsNone(instructions(self.path))
        self.path.write_text('{"event":"task-clock","counter-value":"5.1"}\n'
                             '{"event":"instructions:u","counter-value":"12000000000.000000"}\n')
        self.assertEqual(instructions(self.path), 12_000_000_000)

    @patch("measure.invoke")
    def test_measurement_units_and_exit_status(self, invoke):
        def fake(command, timeout):
            outputs = [Path(command[i + 1]) for i, arg in enumerate(command) if arg == "-o"]
            outputs[0].write_text('{"event":"instructions","counter-value":12000000000}')
            outputs[1].write_text("1048576 9 0.1 1")
            return 1, "expected rejection", 3.25

        invoke.side_effect = fake
        row = measure(self.case, self.path, Path("checker"), True)
        self.assertTrue(row["passed"])
        self.assertEqual(row["max_rss_bytes"], 2**30)
        self.assertEqual(row["arena_seconds"], 2.0)
        self.assertEqual(row["wall_seconds"], 3.25)
        self.assertIn("2.00 | 12.00 | 1,024.00 | 3.25", summary("example", [row]))

    @patch("measure.invoke", return_value=(1, "perf failed", 1.0))
    def test_wrapper_error_is_not_a_rejection(self, _invoke):
        row = measure(self.case, self.path, Path("checker"), True)
        self.assertFalse(row["passed"])
        self.assertIsNone(row["arena_seconds"])

    def test_software_estimate_keeps_native_peak_and_has_its_own_label(self):
        self.path.write_text("events: Ir\nsummary: 309930977428\n")
        count = cachegrind_instructions(self.path)
        row = dict(name="mathlib", passed=True, instructions=None, arena_seconds=None,
                   wall_seconds=35, max_rss_bytes=2**30, estimated_instructions=count)
        text = summary("mathlib", [row])
        self.assertIn("51.66 s (software estimate) · 1.00 GiB peak RSS", text)
        self.assertIn("| `mathlib` | — | — | 1,024.00 | 35.00 |", text)

    def test_cachegrind_requires_an_unambiguous_instruction_count(self):
        for report in ("summary: 1", "events: Dr\nsummary: 1", "events: Ir\nsummary: 0",
                       "events: Ir\nsummary:", "events: Ir\nsummary: 1 2"):
            self.path.write_text(report)
            with self.subTest(report=report), self.assertRaises(ValueError):
                cachegrind_instructions(self.path)
