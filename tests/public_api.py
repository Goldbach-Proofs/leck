"""Exercise the documented project, strict receipts and the JSON Lines embedding example."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from integration import CLI, ROOT, WORKER, command


def context_imports(tmp):
    """A wider target basis must not leak into the issued specification."""
    lab = tmp / "prefix"
    shutil.copytree(ROOT / "examples/specification", lab, ignore=shutil.ignore_patterns(".lake", "store"))
    proof = lab / "Lab/Proof.lean"
    original = proof.read_text()
    for extra, shared in [("", True), ("import Lean.Data.Json\n", False)]:
        proof.write_text(extra + original)
        proc = subprocess.run(
            [CLI, "match", "+Lab.Proof", "--theorem", "Lab.answer", "--context", "+Lab.Spec",
             "--expect", "expected.txt", "--artifact-dir", "store", "--json"],
            cwd=lab, text=True, capture_output=True, env=dict(os.environ, LECK_TRACE_QUERY="1"),
        )
        assert proc.returncode == 0 and json.loads(proc.stdout)["matches_goal"], proc
        assert f"specification import prefix shared={str(shared).lower()}" in proc.stderr, proc.stderr


def suite(tmp):
    lab = tmp / "lab"
    store = tmp / "store"
    shutil.copytree(ROOT / "examples/specification", lab, ignore=shutil.ignore_patterns(".lake", "store"))
    shared = ["--artifact-dir", store, "--json"]

    def match(theorem, goal, *args, status=0, env=None):
        return json.loads(command([CLI, "match", "+Lab.Proof", "--theorem", theorem, "--expect", goal,
                                   *shared, *args], lab, env, status))

    for cmd in ["inspect", "match"]:
        help_text = command([CLI, cmd, "--help"], lab)
        assert "MANIFEST" in help_text and "exactly one target" in help_text
        proc = subprocess.run([CLI, cmd, "--theorem", "Lab.answer", *(["--expect", "expected.txt"] if cmd == "match" else [])],
                              cwd=lab, text=True, capture_output=True)
        assert proc.returncode == 2 and "required" in proc.stderr and not proc.stdout, proc

    issued = match("Lab.answer", "expected.txt", "--context", "+Lab.Spec")
    assert issued["matches_goal"] and issued["module_outcome"] == "verified" and issued["schema_version"] == 2, issued
    assert ["Lab.IsZero", "Lab.Spec"] in issued["goal_references"]
    assert issued["goal_source"]["text"] == (lab / "expected.txt").read_bytes().decode("utf-8")
    assert issued["goal_source"]["context"]["module"] == "Lab.Spec"
    assert issued["goal_source"]["context"]["key"] == next(m["key"] for m in issued["modules"] if m["name"] == "Lab.Spec")
    assert issued["goal_policy"] == {"id": None, "state": "not_configured"}
    again = match("Lab.answer", "expected.txt", "--context", "+Lab.Spec", "--no-build")
    assert again["goal"] == issued["goal"] and again["goal_cache_hit"]
    assert match("Lab.answer", "expected.txt", status=2)["module_outcome"] is None
    for ctx in ["+Lab.Proof", "+Lab.Missing"]:
        refusal = match("Lab.answer", "expected.txt", "--context", ctx, status=2)
        assert refusal["code"] == "context_error" and refusal["module_outcome"] == "verified"

    assertion = lab / "p.txt"
    assertion.write_text("0 = 1")
    mismatch = match("Lab.refutes", assertion, status=1)
    assert mismatch["matches_goal"] is False and mismatch["module_outcome"] == "verified"
    assertion.write_text("¬ (0 = 1)")
    assert match("Lab.refutes", assertion)["matches_goal"]

    command(["python3", "prepare.py"], lab)
    plural = json.loads((lab / "proof.json").read_bytes())
    plural["targets"].append("Lab.Spec")
    (lab / "many.json").write_text(json.dumps(plural))
    refused = json.loads(command([CLI, "inspect", "--prepared", "many.json", "--theorem", "Lab.answer", *shared],
                                  lab, status=2))
    assert refused["code"] == "setup_error" and "one explicit target" in refused["reason"]
    assert json.loads(command([CLI, "verify", "--prepared", "many.json", *shared], lab))["outcome"] == "verified"

    # Verify the readme's split between import scope and independently supplied policy decisions.
    proof = lab / "Lab/Proof.lean"
    poly = "∀ (α : Type u) (β : Type v), Nonempty α → Nonempty β → Nonempty α"
    proof.write_text(proof.read_text() + "\naxiom Lab.hypothesis : True\ntheorem Lab.assumed : True := Lab.hypothesis\n"
                     + f"theorem Lab.reordered.{{v,u}} : {poly} := fun _ _ h _ => h\n")
    env = dict(os.environ, LECK_WORKER=str(ROOT / "tests/policy-worker.sh"), LECK_TEST_ROOT=str(ROOT),
               LECK_TEST_LIB=str(ROOT / ".lake/build/lib/lean"), LECK_DEFAULT_WORKER=str(WORKER),
               LECK_TEST_POLICY=str(ROOT / "examples/AxiomPolicy.lean"))
    policy = lab / "policy.json"
    assertion.write_text("True")
    policy.write_text('{"allow":[]}')
    issuer_env = dict(env, LECK_TEST_POLICY=str(ROOT / "tests/fixtures/IssuerPolicy.lean"))
    issuer = match("Lab.assumed", assertion, "--policy-input", policy, env=issuer_env)
    assert issuer["matches_goal"] and issuer["goal_policy"] == {"id": "test.issuer/v1", "state": "passed"}
    poly_goal = lab / "universes.txt"
    poly_goal.write_text(poly.replace("Type u", "Type x").replace("Type v", "Type y"))
    aligned = match("Lab.reordered", poly_goal, "--policy-input", policy, env=issuer_env)
    assert aligned["matches_goal"] and aligned["policy"] == ["y", "x"], aligned
    rejected = match("Lab.assumed", assertion, "--policy-input", policy, env=env, status=1)
    assert rejected["module_outcome"] == "verified" and rejected["matches_goal"] and "policy" not in rejected
    assert rejected["goal_policy"] == {"id": "example.axiom-allowlist/v1", "state": "rejected"}
    policy.write_text('{"allow":["Lab.hypothesis"]}')
    passed = match("Lab.assumed", assertion, "--policy-input", policy, env=env)
    assert passed["goal_policy"]["state"] == "passed" and passed["policy"]["allowed"] == ["Lab.hypothesis"]
    with proof.open("a") as f:
        f.write("\ntheorem Lab.conditional : True → False → True := fun _ _ => Lab.hypothesis\n")
    command(["lake", "build", "+Lab.Proof:olean"], lab)
    command(["python3", "prepare.py"], lab)
    candidate = dict(id="conditional", op="match", manifest="proof.json", theorem="Lab.conditional",
                     expect=assertion.name, policy_input={"allow": ["Lab.hypothesis"]},
                     inspect_premises_with="example.propositional-premises/v1")
    def derive(record, status, worker_env=env):
        requests = lab / "derive.jsonl"
        requests.write_text(json.dumps(record) + "\n")
        result = command([CLI.parent / "examples/judge", "--requests", requests, store], lab, worker_env, status)
        return json.loads(result.splitlines()[-1])["report"]
    extracted = derive(candidate, 0)
    assert extracted["inspection"]["value"] == ["True", "False"] and extracted["matches_goal"]
    assert extracted["goal_source"]["text"] == "(True) → (False) → (True)"
    commented = lab / "commented.txt"
    commented.write_text("True -- published conclusion")
    recomposed = derive(dict(candidate, expect=commented.name), 0)
    assert recomposed["matches_goal"] and recomposed["goal_source"]["text"].endswith("-- published conclusion\n)")
    assert extracted["inspection"]["reference"] != extracted["goal"] and extracted["axioms"] == ["Lab.hypothesis"]
    assert sum(m["replay_count"] for m in extracted["modules"]) == 1
    veto = derive(dict(candidate, policy_input={"allow": []}), 1)
    assert veto["matches_goal"] and veto["code"] == "host_policy"
    assert derive(dict(candidate, theorem="Lab.assumed", expect="expected.txt", context="Lab.Spec"), 1)["code"] == "host_inspection"
    assert derive(dict(candidate, theorem="True.intro"), 1)["code"] == "wrong_owner"
    assert derive(dict(candidate, inspect_premises_with="other/v1"), 2)["code"] == "request_error"
    assert derive(candidate, 2, os.environ)["code"] == "request_error"
    policy.write_text("{}")
    interrupted = match("Lab.assumed", assertion, "--policy-input", policy, env=env, status=2)
    assert interrupted["goal_policy"]["state"] == "incomplete" and interrupted["matches_goal"]
    assertion.write_text("False")
    failed = match("Lab.assumed", assertion, "--policy-input", policy, env=env, status=1)
    assert failed["goal_policy"]["state"] == "not_run" and failed["matches_goal"] is False

    command(["python3", "prepare.py"], lab)
    judge = CLI.parent / "examples/judge"
    def batch(path, status):
        result = command([judge, "--toolchain-dir", lab, "--pin-imports", lab / "library.json", "--max-requests", "2", store,
                          "--requests", path], tmp, status=status)
        return list(map(json.loads, result.splitlines()))
    rows = batch(lab / "requests.jsonl", 0)
    assert rows[0]["issued_imports"] == 1 and [r["id"] for r in rows[1:]] == ["library", "facts", "reading"]
    assert rows[-1]["report"]["matches_goal"] and rows[-1]["pinned_imports"] == 1
    requests = lab / "mixed.jsonl"
    good = json.loads((lab / "requests.jsonl").read_text().splitlines()[-1])
    wrong = dict(good, id="different", expect="p.txt")
    requests.write_text("\n".join(map(json.dumps, [wrong, good])) + "\n")
    rows = batch(requests, 1)
    assert [r["report"]["outcome"] for r in rows[1:]] == ["rejected", "verified"]
    requests.write_text("{invalid\n" + "\n".join(map(json.dumps, [dict(good, id="missing", manifest="absent.json"), wrong, good])) + "\n")
    rows = batch(requests, 2)
    assert [(r["id"], r["report"]["outcome"]) for r in rows[1:]] == [
        (None, "incomplete"), ("missing", "incomplete"), ("different", "rejected"), ("reading", "verified")]

    (lab / "invalid-goal.txt").write_text("MissingIssuerGoal")
    requests.write_text(json.dumps(dict(good, expect="invalid-goal.txt")) + "\n" + json.dumps(good) + "\n")
    _, failed_goal, recovered = batch(requests, 2)
    failure = failed_goal["report"]
    assert (failure["stage"], failure["code"]) == ("goal", "goal_error") and "MissingIssuerGoal" in failure["reason"]
    assert recovered["report"]["matches_goal"]

    spec = lab / "Lab/Spec.lean"
    spec.write_text(spec.read_text().replace("r.value = 0", "r.value + 0 = 0"))
    revised = match("Lab.answer", "expected.txt", "--context", "+Lab.Spec")
    assert revised["goal"] != issued["goal"] and revised["matches_goal"]
    split = tmp / "split"
    shutil.copytree(ROOT / "tests/fixtures/split", split, ignore=shutil.ignore_patterns(".lake"))
    split_goal = split / "goal.txt"
    split_goal.write_text("Split.visibleValue = 11")
    argv = [CLI, "match", "+Split.Public", "--theorem", "Split.publicFact", "--context", "+Split.Base",
            "--expect", split_goal, *shared]
    assert json.loads(command(argv, split))["matches_goal"]
    split_goal.write_text("Split.internalFact = Split.internalFact")
    assert json.loads(command(argv, split, status=2))["code"] == "context_error"

    shadow = tmp / "shadow"
    shadow.mkdir()
    shutil.copyfile(lab / "lean-toolchain", shadow / "lean-toolchain")
    (shadow / "lakefile.toml").write_text('name="shadow"\n[[lean_lib]]\nname="Scope"\nglobs=["Scope.+"]\n')
    src = shadow / "Scope"
    src.mkdir()
    (src / "Left.lean").write_text("theorem simultaneous : True := True.intro\n")
    (src / "Right.lean").write_text("axiom extra : True\ntheorem simultaneous : True := extra\n")
    (src / "Join.lean").write_text(
        "import Scope.Left\nimport Scope.Right\ntheorem witness : simultaneous = simultaneous := rfl\n")
    shadow_goal = shadow / "goal.txt"
    shadow_goal.write_text("simultaneous = simultaneous")
    argv = [CLI, "match", "+Scope.Join", "--theorem", "witness", "--expect", shadow_goal, *shared, "--context"]
    disjoint = json.loads(command([*argv, "+Scope.Left"], shadow, status=2))
    assert disjoint["module_outcome"] == "verified" and disjoint["code"] == "context_mismatch"
    assert json.loads(command([*argv, "+Scope.Right"], shadow))["matches_goal"]
    (src / "Spec.lean").write_text("import Scope.Left\ndef indirectCriterion : Prop := simultaneous = simultaneous\n")
    (src / "Join.lean").write_text("import Scope.Spec\nimport Scope.Right\ntheorem witness : indirectCriterion := rfl\n")
    shadow_goal.write_text("indirectCriterion")
    indirect = json.loads(command([*argv, "+Scope.Spec"], shadow, status=2))
    assert indirect["code"] == "context_mismatch" and "simultaneous" in indirect["reason"]

    (src / "Spec.lean").write_text('notation "True" => _root_.False\n')
    recursive = "let rec f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n\nf 2 = f 2 ∧ (True → _root_.False)"
    header = recursive.replace("\n", "\n    ")
    (src / "Join.lean").write_text(f"import Scope.Spec\ntheorem scopedRec :\n    {header} := ⟨rfl, fun h => h⟩\n"
                                  "theorem rootTrue : _root_.True := _root_.True.intro\n")
    shadow_goal.write_text(recursive)
    scoped = [CLI, "match", "+Scope.Join", "--context", "+Scope.Spec", "--expect", shadow_goal, *shared, "--theorem"]
    assert json.loads(command([*scoped, "scopedRec"], shadow))["matches_goal"]
    assert json.loads(command([*scoped, "rootTrue"], shadow, status=1))["matches_goal"] is False
    print("public specification, independent verdicts, request isolation and batch exit codes passed", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        context_imports(Path(temp))
        suite(Path(temp))
