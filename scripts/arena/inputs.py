"""Pin Leck's regression cases to the contents of one published Arena round."""
import argparse
import hashlib
import json
import re
import tarfile
from dataclasses import dataclass
from pathlib import Path


LOCK = Path(__file__).with_name("tests.tsv")


@dataclass(frozen=True)
class Case:
    name: str
    expected: str
    size: int
    sha256: str
    timeout: int

    @property
    def suite(self) -> str:
        if self.expected != "either" and self.size <= 10 * 1024 * 1024:
            return "small"
        if self.name in ("init", "mathlib"):
            return "mathlib"
        if self.name.startswith(("corner-cases/", "perf/")) or self.name == "std":
            return "core"
        return self.name

    @property
    def member(self) -> str:
        prefix = {"accept": "good", "reject": "bad"}[self.expected]
        return f"{prefix}/{self.name}.ndjson"

    def check(self, path: Path) -> None:
        if not path.is_file() or path.stat().st_size != self.size:
            raise ValueError(f"{self.name}: missing export or incorrect size")
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while block := stream.read(1024 * 1024):
                digest.update(block)
        if digest.hexdigest() != self.sha256:
            raise ValueError(f"{self.name}: SHA-256 mismatch")


def pin(results: Path) -> None:
    data = json.loads(results.read_bytes())
    revision = data["meta"]["git_revision"]
    if not re.fullmatch("[a-f0-9]{40}", revision):
        raise ValueError("invalid Arena revision")
    rows = [f"# leanprover/lean-kernel-arena {revision}", "# name\toutcome\tbytes\tsha256\ttimeout_s"]
    for t in sorted(data["tests"], key=lambda test: test["name"]):
        rows.append(f"{t['name']}\t{t['outcome']}\t{t['size']}\t{t['sha256']}\t{t.get('timeout', 120)}")
    text = "\n".join(rows) + "\n"
    parse(text)
    LOCK.write_text(text, encoding="utf-8", newline="\n")


def parse(text: str) -> dict[str, Case]:
    cases = {}
    for line in text.splitlines():
        if line.startswith("#"):
            continue
        name, outcome, size, digest, timeout = line.split("\t")
        case = Case(name, outcome, int(size), digest, int(timeout))
        if (not re.fullmatch(r"[A-Za-z0-9_-][A-Za-z0-9_./-]*", name)
                or ".." in name or name in cases or outcome not in ("accept", "reject", "either")
                or not re.fullmatch("[a-f0-9]{64}", digest) or min(case.size, case.timeout) < 1):
            raise ValueError(f"bad or duplicate Arena case: {name!r}")
        cases[name] = case
    if not cases:
        raise ValueError("empty Arena manifest")
    return cases


def select(suite: str) -> list[Case]:
    cases = parse(LOCK.read_text(encoding="utf-8")).values()
    selected = [c for c in cases if c.suite == suite or suite == "all"]
    if not selected:
        raise ValueError(f"empty or unknown suite: {suite}")
    return selected


def unpack(archive: Path, dest: Path, cases: list[Case]) -> None:
    # The live archive is re-packed frequently. Check every pinned payload, not gzip metadata.
    wanted = {case.member: case for case in cases if case.suite == "small"}
    seen = set()
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            case = wanted.get(member.name)
            if case is None:
                continue
            if member.name in seen or not member.isreg() or member.size != case.size:
                raise ValueError(f"{member.name}: invalid or duplicate archive entry")
            seen.add(member.name)
            # No tar paths, links or permissions are restored.
            path = dest / f"{case.name}.ndjson"
            path.parent.mkdir(exist_ok=True, parents=True)
            with tar.extractfile(member) as src, path.open("xb") as out:
                out.write(src.read())
    if missing := wanted.keys() - seen:
        raise ValueError(f"missing Arena exports: {sorted(missing)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--pin", type=Path, metavar="RESULTS_JSON")
    cmd.add_argument("--list", metavar="SUITE")
    cmd.add_argument("--revision", action="store_true")
    args = parser.parse_args()
    if args.pin:
        pin(args.pin)
    elif args.revision:
        print(LOCK.read_text(encoding="utf-8").splitlines()[0].split()[-1])
    else:
        for item in select(args.list):
            print(item.name)
