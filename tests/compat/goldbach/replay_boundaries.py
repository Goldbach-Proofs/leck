"""Estimate interrupted work at module boundaries in a serial Leck JSON report.

Use a verified single-target, single-worker report. Exclude the fresh target
and reused imports. Sample one interruption uniformly over the summed wall
durations of the replayed dependencies. A module that reaches its end is
assumed reusable. Otherwise the entire unfinished interval is discarded,
including any time spent waiting in vain. There are no restart, restore,
memory or contention costs in this model. This is a sensitivity analysis
of the report, not a measurement of process suspension or memory reclaimed.

Example:
  python3 replay_boundaries.py logs/grh.leck.0.json --grace-ms 5000 --age-ms 5000
"""
import argparse
import json
import math
from pathlib import Path


def intervals(report):
    """Return duration_ms for non-overlapping replayed imports in start order."""
    if (report["schema_version"] != 2 or report["module_outcome"] != "verified"
            or report["outcome"] != "verified" or report["targets"] != [report["module"]]):
        raise ValueError("expected a verified single-target report")
    modules = report["modules"]
    names = {m["name"] for m in modules}
    if len(names) != len(modules) or report["module"] not in names:
        raise ValueError("duplicate modules or missing target")
    spans = []
    for m in modules:
        if m["name"] == report["module"]:
            continue
        if m["state"] == "reused" and m["replay_count"] == 0:
            continue
        if m["state"] != "replayed" or m["replay_count"] != 1:
            raise ValueError("expected each import to be reused or replayed once")
        start, end, duration = m["started_us"], m["finished_us"], m["duration_ms"]
        if any(type(v) is not int or v < 0 for v in (start, end, duration)) or end < start:
            raise ValueError("invalid module timing")
        spans.append((start, end, duration))
    spans.sort()
    if any(a[1] > b[0] for a, b in zip(spans, spans[1:])):
        raise ValueError("overlapping replays, use a single-worker report")
    if not any(d for _, _, d in spans):
        raise ValueError("no positive replayed import durations")
    return [d for _, _, d in spans]


def estimate(durations, grace_ms, age_ms):
    """Wait up to grace_ms only if the current module has run for age_ms."""
    if not durations or any(not math.isfinite(d) or d < 0 for d in durations):
        raise ValueError("expected finite nonnegative durations")
    if any(not math.isfinite(d) or d < 0 for d in (grace_ms, age_ms)):
        raise ValueError("invalid grace or age")
    total = sum(durations)
    if total <= 0:
        raise ValueError("no active time")
    immediate = sum(d * d / 2 for d in durations) / total
    wait = saved = finished = 0.0
    for d in durations:
        # Integrate over intervention ages in [0,d). In the eligible suffix
        # of length u, only the final b milliseconds lead to a completion.
        # Failed waits consume the entire grace and add to discarded work.
        u = max(0, d - age_ms)
        b = min(u, grace_ms)
        wait += b * (u - b / 2)
        saved += b * (age_ms + b / 2)
        finished += b
    return dict(imports=len(durations), active_ms=total, grace_ms=grace_ms,
                age_ms=age_ms, immediate_loss_ms=immediate,
                expected_loss_ms=immediate - saved / total,
                expected_wait_ms=wait / total, completion_probability=finished / total)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("report", type=Path)
    p.add_argument("--grace-ms", type=int, required=True)
    p.add_argument("--age-ms", type=int, default=0)
    args = p.parse_args()
    try:
        times = intervals(json.loads(args.report.read_bytes()))
        print(json.dumps(estimate(times, args.grace_ms, args.age_ms), indent=2, allow_nan=False))
    except (OSError, KeyError, TypeError, ValueError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
