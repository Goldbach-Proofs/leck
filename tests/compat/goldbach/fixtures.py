"""Materialize offline compatibility inputs from a pinned, already built project."""
import hashlib
import json
from pathlib import Path

CHECKER_SHA256 = "bb384ada2062a38b813dda5fea8ae971d1768e5450d78e04fc85202c964f9dfe"
MIXED = "Conjectures.Goldbach.CubicSharedWindowResidueMass"
COMMUNITY = ["Conjectures.Goldbach.GrhWindowsWindow", "Conjectures.Goldbach.ExplicitPsiSubTheta"]
P = "∀ k : ℕ, 0 + k = k"
A = "∀ n : ℕ, n = 0"
B = "∀ n : ℕ, n + 0 = n"
C = "∀ n : ℕ, n = n"
FAMILY = "Conjectures.Cuts."
CASES = [
    ("prove", "AddZero", "check", B, f": ({B}) := fun _ => rfl", True),
    ("wrong-goal", "AddZero", "check", A, None, False),
    ("refute", "Counterexample", "refute", A, f": ¬ ({A}) := by\n  intro h\n  have bad := h 1\n  omega", True),
    ("wrong-refutation", "Trivial", "refute", A, ": True := True.intro", False),
    ("cut", "TwoPremises", "reduce", P, f" : ({C}) → ({B}) → ({P}) := by\n  intro _ _ n\n  exact Nat.zero_add n", True),
    ("bad-cut", "BadCut", "reduce", P, f"(h : True) : ({P}) := Nat.zero_add", False),
    ("child-b", "ChildB", "check", B, f": ({B}) := fun _ => rfl", True),
    ("child-c", "ChildC", "check", C, f": ({C}) := fun _ => rfl", True),
    ("assembly", "Assembled", "check", P, f": ({P}) := {FAMILY}TwoPremises {FAMILY}ChildC {FAMILY}ChildB", True),
    ("grh", "Riemann", "check", "RiemannHypothesis", ": RiemannHypothesis := riemannHypothesis", True),
]


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def generate(project, catalogue, scratch):
    project, scratch = Path(project), Path(scratch)
    if sha(project / "CheckLemma.lean") != CHECKER_SHA256:
        raise ValueError("checker differs from the pinned fixture")
    lib, src = scratch / "lib", scratch / "src"
    lib.mkdir(parents=True, exist_ok=True)
    src.mkdir(parents=True, exist_ok=True)
    original = (project / "CheckLemma.lean").read_text()
    entry = "unsafe def main (args : List String)"
    assert original.count(entry) == 1
    (src / "GoldRef.lean").write_text(original.replace(entry, "unsafe def goldenMain (args : List String)"))
    manifests = scratch / "fixtures"
    manifests.mkdir(exist_ok=True)
    cases = []
    for label, leaf, kind, stmt, body, expected in CASES:
        name = FAMILY + leaf
        if body is not None:
            path = src / (name.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            imports = ["Mathlib"]
            if label == "grh":
                imports.append("Main")
            if label == "assembly":
                imports.extend(FAMILY + n for n in ("TwoPremises", "ChildB", "ChildC"))
            path.write_text("".join(f"import {m}\n" for m in imports) + f"\ntheorem {name} {body}\n")
        (manifests / (label + ".stmt")).write_text(stmt)
        cases.append([label, name, kind, expected])
    gaps = json.loads(Path(catalogue).read_bytes())["gaps"]
    gap = next(g for g in gaps if g["id"] == "L-goldbach-cubic-shared-window-residue-mass")
    stmt = gap["statement"].encode()
    assert hashlib.sha256(stmt).hexdigest().startswith("14cebfb5e0b1735f")
    (manifests / "mixed.stmt").write_bytes(stmt)
    for n in [*COMMUNITY, MIXED]:
        source = n.replace(".", "/") + ".lean"
        (src / source).parent.mkdir(parents=True, exist_ok=True)
        (src / source).write_bytes((project / source).read_bytes())
    cases.append(["mixed", MIXED, "check", True])
    (manifests / "cases.json").write_text(json.dumps(cases, indent=2))
    return cases
