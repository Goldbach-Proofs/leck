"""Materialize offline compatibility inputs from a pinned, already built project."""
import hashlib
import json
from pathlib import Path

CHECKER_SHA256 = "bb384ada2062a38b813dda5fea8ae971d1768e5450d78e04fc85202c964f9dfe"
MIXED = "Conjectures.Goldbach.CubicSharedWindowResidueMass"
COMMUNITY = ["Conjectures.Goldbach.GrhWindowsWindow", "Conjectures.Goldbach.ExplicitPsiSubTheta"]
MIXED_STATEMENT_SHA256 = "14cebfb5e0b1735f18a6233ceb015b3da845f4708209a8fe40225311d7338aa8"
SOURCE_SHA256 = {
    MIXED: "37fc99e179eded31d820931eb749f15169a307700f72f43fd4d86fa3cf9d2501",
    COMMUNITY[0]: "240efd696f890fe3a80b29ce68e0b95a2b966d8c956f71a3676a298cce735818",
    COMMUNITY[1]: "267da0c2af6ea1d25ce67c7a239d083464207a379e735a621a51b3269cafa3a5",
}
P = "∀ k : ℕ, 0 + k = k"
A = "∀ n : ℕ, n = 0"
B = "∀ n : ℕ, n + 0 = n"
C = "∀ n : ℕ, n = n"
D = "∀ n : ℕ, n * 1 = n"
E = "∀ n : ℕ, n ≤ n + 1"
FAMILY = "Conjectures.Cuts."
CASES = [
    ("prove", "AddZero", "check", B, f": ({B}) := fun _ => rfl", True),
    ("wrong-goal", "AddZero", "check", A, None, False),
    ("refute", "Counterexample", "refute", A, f": ¬ ({A}) := by\n  intro h\n  have bad := h 1\n  omega", True),
    ("wrong-refutation", "Trivial", "refute", A, ": True := True.intro", False),
    ("cut", "TwoPremises", "reduce", P, f" : ({C}) → ({B}) → ({P}) := by\n  intro _ _ n\n  exact Nat.zero_add n", True),
    ("bad-cut", "BadCut", "reduce", P, f"(h : True) : ({P}) := Nat.zero_add", False),
    ("cut-reversed", "Reordered", "reduce", P, f": ({B}) → ({C}) → ({P}) := fun _ _ => Nat.zero_add", True),
    ("cut-three", "ThreePremises", "reduce", P, f": ({C}) → ({D}) → ({B}) → ({P}) := fun _ _ _ => Nat.zero_add", True),
    ("cut-four", "FourPremises", "reduce", P, f": ({E}) → ({C}) → ({D}) → ({B}) → ({P}) := fun _ _ _ _ => Nat.zero_add", True),
    ("cut-duplicate", "Repeated", "reduce", P, f": ({C}) → ({C}) → ({P}) := fun _ _ => Nat.zero_add", False),
    ("cut-defeq", "ChangedConclusion", "reduce", P,
     f": ({C}) → ({B}) → (∀ k : ℕ, 0 + (k + 0) = k) := fun _ _ n => Nat.zero_add n", False),
    ("child-b", "ChildB", "check", B, f": ({B}) := fun _ => rfl", True),
    ("child-c", "ChildC", "check", C, f": ({C}) := fun _ => rfl", True),
    ("assembly", "Assembled", "check", P, f": ({P}) := {FAMILY}TwoPremises {FAMILY}ChildC {FAMILY}ChildB", True),
    ("grh", "Riemann", "check", "RiemannHypothesis", ": RiemannHypothesis := riemannHypothesis", True),
]


def effective_proposition(kind, statement):
    if kind == "check":
        return statement
    if kind == "refute":
        return f"¬ ({statement})"
    raise ValueError(f"missing effective proposition for {kind}")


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
    if hashlib.sha256(stmt).hexdigest() != MIXED_STATEMENT_SHA256:
        raise ValueError("mixed fixture statement differs from the pinned catalogue")
    (manifests / "mixed.stmt").write_bytes(stmt)
    for n, digest in SOURCE_SHA256.items():
        source = n.replace(".", "/") + ".lean"
        contents = (project / source).read_bytes()
        if hashlib.sha256(contents).hexdigest() != digest:
            raise ValueError(f"mixed fixture source differs from the pinned project: {n}")
        (src / source).parent.mkdir(parents=True, exist_ok=True)
        (src / source).write_bytes(contents)
    cases.append(["mixed", MIXED, "check", True])
    (manifests / "cases.json").write_text(json.dumps(cases, indent=2))
    return cases
