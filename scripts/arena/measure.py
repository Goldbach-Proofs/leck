"""Measure one fresh checker process, including startup and export decoding."""
import json
import os
import shutil
import signal
import subprocess
import tempfile
import time
from pathlib import Path

from inputs import Case


# Lean Kernel Arena, lka.py::cmd_build_site. This is an instruction rate, not a clock rate.
INSTRUCTIONS_PER_SECOND = 6_000_000_000


def invoke(command: list[str], timeout: int) -> tuple[int, str, float]:
    start = time.monotonic()
    with tempfile.TemporaryFile() as log:
        with subprocess.Popen(command, stdout=log, stderr=log, start_new_session=True,
                              env=dict(os.environ, LC_ALL="C")) as proc:
            try:
                code = proc.wait(timeout)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                return 124, f"timeout after {timeout}s", time.monotonic() - start
        elapsed = time.monotonic() - start
        log.seek(max(0, log.tell() - 2048))
        return code, log.read().decode("utf-8", "replace").strip(), elapsed


def instructions(path: Path) -> int | None:
    if path.exists():
        for line in path.read_text().splitlines():
            try:
                data = json.loads(line)
                if data["event"].split(":")[0] == "instructions":
                    value = int(float(data["counter-value"]))
                    return value if value > 0 else None
            except (ValueError, KeyError, TypeError, OverflowError):
                continue
    return None


def counters(output: Path) -> list[str]:
    return ["perf", "stat", "-j", "-o", str(output), "-e", "task-clock", "-e", "instructions", "--"]


def has_pmu() -> bool:
    if not shutil.which("perf"):
        return False
    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory) / "probe"
        code, _, _ = invoke([*counters(output), "/usr/bin/true"], 10)
        return code == 0 and instructions(output) is not None


def agrees(expected: str, code: int) -> bool:
    return code in {"accept": (0,), "reject": (1,), "either": (0, 1)}[expected]


def measure(case: Case, path: Path, binary: Path, use_perf: bool) -> dict:
    case.check(path)
    with tempfile.TemporaryDirectory() as directory:
        clock = Path(directory) / "clock"
        events = Path(directory) / "events"
        command = [str(binary.resolve()), "-j", "4", str(path)]
        prefix = counters(events) if use_perf else []
        code, diagnostic, wall = invoke([
            *prefix, "/usr/bin/time", "-q", "-o", str(clock), "-f", "%M %U %S %x", "--", *command
        ], case.timeout)
        # A failed wrapper must never count as a successful rejection.
        rss = user = system = None
        ok = False
        if code in (0, 1) and clock.is_file():
            fields = clock.read_text().split()
            if len(fields) == 4 and fields[-1] == str(code):
                rss = int(fields[0]) * 1024
                user, system = map(float, fields[1:3])
                ok = agrees(case.expected, code)
        count = instructions(events)
        row = dict(name=case.name, sha256=case.sha256, expected=case.expected, exit_code=code,
                   passed=ok, wall_seconds=wall, user_seconds=user, system_seconds=system,
                   max_rss_bytes=rss, instructions=count,
                   arena_seconds=count / INSTRUCTIONS_PER_SECOND if count else None)
        if not ok:
            row["diagnostic"] = diagnostic or "missing or invalid GNU time output"
        return row


def cachegrind_instructions(path: Path) -> int:
    """Only the Ir event measures instructions. Never mistake a cache statistic for it."""
    lines = path.read_text(errors="replace").splitlines()
    events = [line.split()[1:] for line in lines if line.startswith("events:")]
    totals = [line.split()[1:] for line in lines if line.startswith("summary:")]
    if events != [["Ir"]] or len(totals) != 1 or len(totals[0]) != 1:
        raise ValueError("expected a single Cachegrind instruction count")
    count = int(totals[0][0])
    if count <= 0:
        raise ValueError("missing Cachegrind instructions")
    return count


def estimate(case: Case, path: Path, binary: Path) -> int:
    """Count user instructions in a separate run when the VM has no hardware PMU."""
    print("No hardware count. Running Cachegrind separately for a software estimate.", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory) / "cachegrind"
        code, log, _ = invoke([
            "valgrind", "--tool=cachegrind", "--cache-sim=no", "--branch-sim=no",
            f"--cachegrind-out-file={output}", str(binary.resolve()), "-j", "4", str(path)
        ], case.timeout)
        if code == 0 and output.is_file():
            return cachegrind_instructions(output)
        raise RuntimeError(f"Cachegrind failed (exit {code}): {log!r}")
