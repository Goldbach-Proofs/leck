#!/usr/bin/env python3
"""Measure fresh, single-module kernel replay with warm imports on Linux."""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

PIN = "leanprover/lean4:v4.36.0"


def source(count, depth, theorem_prefix="sample"):
    header = """import Bench.Base

namespace Bench
"""
    leaves = 2 ** depth
    proofs = []
    for i in range(count):
        expected = sum(x % 17 for x in range(i * leaves, (i + 1) * leaves))
        proofs.append(f"theorem {theorem_prefix}{i} : treeSum {depth} {i} = {expected} := rfl")
    return header + "\n".join(proofs) + "\nend Bench\n"


def write_base(root):
    (root / "Bench").mkdir(parents=True)
    (root / "lakefile.toml").write_text('name = "benchmark"\n[[lean_lib]]\nname = "Bench"\nglobs = ["Bench.+"]\n')
    (root / "lean-toolchain").write_text(PIN + "\n")
    (root / "Bench/Base.lean").write_text("namespace Bench\ndef treeSum : Nat → Nat → Nat\n"
        "  | 0, a => a % 17\n  | n+1, a => treeSum n (a*2) + treeSum n (a*2+1)\nend Bench\n")


def peak_overlap(intervals):
    events = sorted((t, delta) for a, b in intervals for t, delta in ((a, 1), (b, -1)) if a < b)
    active = peak = 0
    for _, delta in events:
        active += delta
        peak = max(peak, active)
    return peak


def measure(binary, project, cache, threads, log):
    argv = ["/usr/bin/time", "-f", "%M", "-o", str(log), binary, "verify", "+Bench.Proofs",
            "--fresh", "--no-build", "-j1", "-t", str(threads), "--json", "--artifact-dir", str(cache)]
    proc = subprocess.run(argv, cwd=project, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr + proc.stdout)
    rep = json.loads(proc.stdout)
    module = next(m for m in rep["modules"] if m["name"] == "Bench.Proofs")
    assert module["state"] == "replayed" and sum(m["replay_count"] for m in rep["modules"]) == 1
    spans = module["spans"]
    start = min(s["startNs"] for s in spans)
    trace = [[(s["startNs"] - start) / 1e6, (s["stopNs"] - start) / 1e6] for s in spans]
    peak = peak_overlap(trace)
    assert 1 <= peak <= threads, (peak, threads)
    return {"threads": threads, "kernel_ms": max(t[1] for t in trace), "peak_threads": peak,
            "rss_kib": int(log.read_text().strip()), "wall_ms": rep["timings_ms"]["total"], "trace_ms": trace}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", default="leck")
    p.add_argument("--proofs", type=int, default=32)
    p.add_argument("--depth", type=int, default=10)
    p.add_argument("--runs", type=int, default=3)
    p.add_argument("--output", type=Path)
    p.add_argument("--require-overlap", action="store_true",
                   help="fail if four-thread replay never overlaps independent kernel tasks")
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="leck-benchmark-") as d:
        root = Path(d)
        write_base(root)
        (root / "Bench/Proofs.lean").write_text(source(args.proofs, args.depth))
        cache = root / "store"
        subprocess.run(["lake", "build", "+Bench.Proofs:olean"], cwd=root, check=True)
        subprocess.run([args.binary, "verify", "+Bench.Base", "--artifact-dir", str(cache)], cwd=root, check=True)
        measurements = []
        for i in range(args.runs):
            for threads in ((1, 4) if i % 2 == 0 else (4, 1)):
                measurements.append(measure(args.binary, root, cache, threads, root / "rss"))
        data = {"proofs": args.proofs, "depth": args.depth, "toolchain": PIN,
                "cpu_count": os.cpu_count(), "runs": measurements}
        if args.output:
            args.output.write_text(json.dumps(data, indent=2) + "\n")
        if args.require_overlap and not any(r["peak_threads"] > 1 for r in measurements if r["threads"] == 4):
            raise SystemExit("four-thread replay did not overlap independent kernel tasks")
        for threads in (1, 4):
            rows = [r for r in measurements if r["threads"] == threads]
            print(f'{threads} thread(s): median kernel {median(r["kernel_ms"] for r in rows):.1f} ms, '
                  f'peak RSS {max(r["rss_kib"] for r in rows)} KiB, '
                  f'maximum overlap {max(r["peak_threads"] for r in rows)}')


if __name__ == "__main__":
    main()
