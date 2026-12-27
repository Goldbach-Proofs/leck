"""No Lean installation or network access required."""
import unittest

from replay_boundaries import estimate, intervals


def fixture():
    return dict(schema_version=2, module="T", targets=["T"], outcome="verified",
                module_outcome="verified", modules=[
                    dict(name="T"),
                    dict(name="A", state="replayed", replay_count=1,
                         started_us=5000, finished_us=15000, duration_ms=10),
                    dict(name="B", state="reused", replay_count=0),
                    dict(name="C", state="replayed", replay_count=1,
                         started_us=0, finished_us=5000, duration_ms=5)])


class BoundaryTests(unittest.TestCase):
    def test_select_only_replayed_imports(self):
        self.assertEqual(intervals(fixture()), [5, 10])

    def test_reject_bad_reports(self):
        for patch in ({"finished_us": 1}, {"started_us": 4999}, {"name": "C"},
                      {"duration_ms": -1}, {"replay_count": 2}):
            report = fixture()
            report["modules"][1].update(patch)
            with self.assertRaises(ValueError):
                intervals(report)
        with self.assertRaises(ValueError):
            intervals(dict(fixture(), targets=["T", "A"]))

    def test_no_wait_and_full_wait(self):
        self.assertEqual(estimate([10], 0, 0)["expected_loss_ms"], 5)
        self.assertEqual(estimate([10], 5, 11)["expected_wait_ms"], 0)
        r = estimate([10], 20, 0)
        self.assertEqual((r["expected_loss_ms"], r["expected_wait_ms"]), (0, 5))
        for args in (([], 1, 0), ([0], 0, 1), ([1], -1, 0), ([1], 2, float("nan"))):
            with self.assertRaises(ValueError):
                estimate(*args)

    def test_integral_against_direct_simulation(self):
        # Equal time cells in each interval, sampled at their midpoints.
        for age, grace in [(0, 2), (2, 3), (1, 10), (10, 1)]:
            loss = wait = done = 0
            durations = [1, 4, 7]
            for d in durations:
                for i in range(d):
                    elapsed = i + 0.5
                    extra = min(grace, d - elapsed) if elapsed >= age else 0
                    wait += extra
                    if elapsed + extra == d:
                        done += 1
                    else:
                        loss += elapsed + extra
            r = estimate(durations, grace, age)
            self.assertAlmostEqual(r["expected_loss_ms"], loss / sum(durations))
            self.assertAlmostEqual(r["expected_wait_ms"], wait / sum(durations))
            self.assertAlmostEqual(r["completion_probability"], done / sum(durations))


if __name__ == "__main__":
    unittest.main()
