"""Run the pinned exports, writing per-case JSON and a GitHub job summary."""
import argparse
import json
import os
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from inputs import LOCK, select, unpack
from measure import INSTRUCTIONS_PER_SECOND, estimate, has_pmu, measure


def fmt(value, unit=1):
    return f"{value / unit:,.2f}" if value is not None else "—"


def summary(suite: str, rows: list[dict]) -> str:
    passed = sum(r["passed"] for r in rows)
    lines = [
        f"## Lean Kernel Arena · {suite}",
        f"**{passed}/{len(rows)} checks passed** · `leck-kernel -j 4` · one fresh process per export",
        "",
        "| Export | Arena seconds | Instructions (G) | Peak RSS (MiB) | Wall (s) |",
        "|---|---:|---:|---:|---:|",
    ]
    order = sorted(rows, key=lambda r: (r["name"] != "mathlib", -r["wall_seconds"]))
    for row in order[:10]:
        lines.append(f"| `{row['name']}` | {fmt(row['arena_seconds'])} | "
                     f"{fmt(row['instructions'], 1e9)} | {fmt(row['max_rss_bytes'], 2**20)} | "
                     f"{fmt(row['wall_seconds'])} |")
    if order and order[0]["name"] == "mathlib":
        item = order[0]
        if item["passed"] and item["max_rss_bytes"]:
            if item["arena_seconds"]:
                score = f"{fmt(item['arena_seconds'])} Arena seconds"
            else:
                score = f"{fmt(item['estimated_instructions'], INSTRUCTIONS_PER_SECOND)} s (software estimate)"
            lines.insert(1, f"**Mathlib · {score} · {fmt(item['max_rss_bytes'], 2**30)} GiB peak RSS**\n")
    lines += ["", "Arena seconds = retired instructions / 6,000,000,000. "
              "Peak RSS is from GNU time during the native run. The JSON report includes every case."]
    for row in rows:
        if row.get("estimated_instructions"):
            estimate = row["estimated_instructions"] / INSTRUCTIONS_PER_SECOND
            lines += ["", f"**{row['name']} · software estimate: {estimate:.2f} s** "
                      f"({fmt(row['estimated_instructions'], 1e9)} G user instructions). "
                      "The runner has no hardware count. Cachegrind ran separately. "
                      "This estimate is not a hardware score."]
        if not row["passed"]:
            lines.append(f"- `{row['name']}` failed. Expected {row['expected']}, exit {row['exit_code']}. See the JSON diagnostic.")
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite")
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--exports", type=Path, help="path to lka.py's _build/tests")
    parser.add_argument("--archive", type=Path, help="Arena small test tarball")
    parser.add_argument("--report", type=Path, default=Path("arena.json"))
    parser.add_argument("--estimate", action="store_true", help="count Mathlib in Cachegrind if perf is unavailable")
    args = parser.parse_args()
    cases = select(args.suite)
    if not args.binary.is_file():
        parser.error(f"checker not found: {args.binary}")
    if not args.exports and any(c.suite != "small" or not args.archive for c in cases):
        parser.error("--exports is required for cases outside a supplied small archive")
    use_perf = has_pmu()
    print(f"perf hardware counters: {use_perf}", flush=True)
    report = dict(arena_revision=LOCK.read_text().splitlines()[0].split()[-1],
                  commit=os.getenv("GITHUB_SHA"), jobs=4, instructions_per_second=INSTRUCTIONS_PER_SECOND,
                  hardware_counters=use_perf, results=[])
    rows = report["results"]
    with TemporaryDirectory() as directory:
        if args.archive:
            unpack(args.archive, Path(directory), cases)
        for case in cases:
            folder = Path(directory) if args.archive and case.suite == "small" else args.exports
            path = folder / f"{case.name}.ndjson"
            row = measure(case, path, args.binary, use_perf)
            rows.append(row)
            if not row["passed"]:
                print(f"{case.name} failed: {row['diagnostic']!r}", file=sys.stderr)
            if case.name == "mathlib" and row["passed"]:
                print(f"Native Mathlib: {row}", flush=True)
                if not row["instructions"] and args.estimate:
                    try:
                        row["estimated_instructions"] = estimate(case, path, args.binary)
                    except (ValueError, RuntimeError, OSError) as error:
                        print(error, file=sys.stderr)
                if not row["max_rss_bytes"] or not (row["instructions"] or row.get("estimated_instructions")):
                    row["passed"] = False
                    row["diagnostic"] = "missing Mathlib performance metrics"
                    print(row["diagnostic"], file=sys.stderr)

    args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    markdown = summary(args.suite, rows)
    print(markdown)
    if dest := os.getenv("GITHUB_STEP_SUMMARY"):
        with open(dest, "a", encoding="utf-8") as file:
            file.write(markdown)
    return 0 if all(r["passed"] for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())
