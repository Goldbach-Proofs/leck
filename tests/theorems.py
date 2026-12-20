"""Exercise theorem provenance, frozen goals, independent axiom oracles and shared caches."""
import json
import hashlib
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

from integration import CLI, FIXTURE, WORKER, binding, command, row


def check_foundation_views(tmp, project, sysroot):
    lib = tmp / "issuer-lib"
    lib.mkdir()
    source = project / "Authority.lean"
    source.write_text(
        'import Lean\nopen Lean Elab Term Meta\nnotation "issuerGoal" => (True ∧ True)\n'
        'macro "recursiveIssuerGoal" : term => `(let rec f : List Nat → Nat\n'
        '  | [] => 0\n  | _ :: xs => f xs\n f [] = 0)\n'
        'elab "temporaryAxiomProof" : term => do\n'
        '  let ax := `GoalTest.temporaryAxiom\n'
        '  addDecl (.axiomDecl {name := ax, levelParams := [], type := mkConst ``True, isUnsafe := false})\n'
        '  let thm ← mkAuxLemma [] (mkConst ``True) (mkConst ax) (cache := false)\n'
        '  return mkConst thm\n'
        'initialize markIssuerImport : Unit ← do\n'
        '  if let some path ← IO.getEnv "LECK_TEST_ISSUER_MARKER" then\n'
        '    IO.FS.withFile path .append fun out => out.putStrLn "initialized"\n')
    module = lib / "Authority.olean"
    command(["lean", "-o", module, source], project)
    config = {"sysroot": sysroot, "basePath": [str(lib)], "foundation": ["Authority"]}
    output = tmp / "issuer.goal"
    goal = {"text": "issuerGoal", "output": str(output)}
    subprocess.run([WORKER, "goal"], input=json.dumps({**config, **goal}) + "\n",
                   text=True, cwd=project, check=True)
    expected = output.read_bytes()
    output.unlink()
    marker = tmp / "issuer-initializations"
    env = dict(os.environ, LECK_TEST_ISSUER_MARKER=str(marker))
    with subprocess.Popen([WORKER, "serve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True, env=env, cwd=project) as worker:
        def request(message, state):
            worker.stdin.write(json.dumps(message) + "\n")
            worker.stdin.flush()
            reply = json.loads(worker.stdout.readline())
            assert reply["state"] == state, reply

        try:
            request(config, "ready")
            assert not marker.exists()
            # The worker must elaborate from the files it already pinned at startup.
            module.rename(lib / "hidden.olean")
            request({"foundationGoal": goal}, "issued")
            assert output.read_bytes() == expected
            request({"foundationGoal": {**goal, "text": "(⟨1, by omega⟩ : Fin 3).val = 1"}}, "issued")
            request({"foundationGoal": {**goal, "text": "recursiveIssuerGoal"}}, "issued")
            for sort in ("Type _", "Sort _"):
                request({"foundationGoal": {**goal, "text": f"∀ (α : {sort}), α = α"}}, "issued")
            request({"foundationGoal": {**goal, "text":
                "let rec even : Nat → Bool\n  | 0 => true\n  | .succ n => odd n,\n"
                "  odd : Nat → Bool\n    | 0 => false\n    | .succ n => even n\neven 0 = true"}}, "issued")
            request({"foundationGoal": {**goal, "text":
                "(⟨0, temporaryAxiomProof⟩ : {n : Nat // True}) = ⟨0, True.intro⟩"}}, "goalError")
            request({"foundationGoal": {**goal, "text":
                "let rec f : List Nat → Nat\n  | [] => 0\n  | _ :: xs => f xs\n"
                "(⟨f [], temporaryAxiomProof⟩ : {n : Nat // True}) = ⟨0, True.intro⟩"}}, "goalError")
            request({"foundationGoal": {**goal, "text": "unknownIssuerName"}}, "goalError")
            request({"foundationGoal": {**goal, "text": "issuerGoal ∧ True"}}, "issued")
            assert marker.read_text().splitlines() == ["initialized"]
        finally:
            worker.stdin.close()
    assert worker.returncode == 0


def check_let_rec_witness(tmp, project, store):
    src = project / "Diamond"
    big = "8603383006051180146725190263245"
    stmt_oeis = (
        "letI := Classical.propDecidable\n"
        "let rec a : Nat → Nat\n"
        "  | 0 => 0\n"
        "  | 1 => 1\n"
        "  | n + 2 =>\n"
        "    let prev := a (n + 1)\n"
        "    Int.natAbs ((prev : Int) - (Nat.gcd prev (7 * (n + 1) + 6) : Int))\n"
        f"let z35 : Nat := {big}\n"
        "a z35 = 0 ∨ a z35 ≠ 0"
    )
    stmt_oeis_wrong = stmt_oeis.replace("a z35 = 0 ∨ a z35 ≠ 0", "a z35 = 0 ∧ a z35 ≠ 0")
    stmt_forall = (
        "∀ (k : Nat),\n"
        "let rec f : Nat → Nat\n"
        "  | 0 => k\n"
        "  | n + 1 => f n\n"
        f"f {big} = k ∨ f {big} ≠ k"
    )
    stmt_mutual = (
        "let rec even : Nat → Bool\n"
        "  | 0 => true\n"
        "  | n + 1 => odd n,\n"
        "  odd : Nat → Bool\n"
        "    | 0 => false\n"
        "    | n + 1 => even n\n"
        f"even {big} = true ∨ even {big} = false"
    )
    stmt_not = f"¬ ({stmt_oeis_wrong})"
    stmt_and = f"True ∧ ({stmt_oeis})"
    stmt_tampered_goal = (
        "let rec g : Nat → Nat\n"
        "  | 0 => 0\n"
        "  | n + 1 => g n + 1\n"
        "g 10 = 0 ∨ g 10 ≠ 0"
    )
    (src / "LetRec.lean").write_text(
        f"theorem LetRec.oeis :\n{stmt_oeis} := Classical.em _\n\n"
        f"theorem LetRec.forallRec :\n{stmt_forall} := fun _ => Classical.em _\n\n"
        f"theorem LetRec.mutualRec :\n{stmt_mutual} := Bool.eq_false_or_eq_true _\n\n"
        f"theorem LetRec.notRec :\n{stmt_not} := fun h => h.2 h.1\n\n"
        f"theorem LetRec.andRec :\n{stmt_and} := ⟨trivial, Classical.em _⟩\n\n"
        "theorem LetRec.tampered :\n"
        "let rec g : Nat → Nat\n"
        "  | 0 => 0\n"
        "  | n + 1 => g n\n"
        "g 10 = 0 ∨ g 10 ≠ 0 := Classical.em _\n",
        encoding="utf-8",
    )

    def run_match(thm_name, text, code=0):
        g = tmp / f"letrec-{thm_name}-{code}.txt"
        g.write_text(text + "\n", encoding="utf-8")
        data = json.loads(command(
            [CLI, "match", "+Diamond.LetRec", "--theorem", thm_name,
             "--expect", g, "--artifact-dir", store, "--json"],
            project, status=code,
        ))
        assert data["outcome"] == {0: "verified", 1: "rejected", 2: "incomplete"}[code], data
        return data

    assert run_match("LetRec.oeis", stmt_oeis)["matches_goal"] is True
    assert run_match("LetRec.forallRec", stmt_forall)["matches_goal"] is True
    assert run_match("LetRec.mutualRec", stmt_mutual)["matches_goal"] is True
    assert run_match("LetRec.notRec", stmt_not)["matches_goal"] is True
    assert run_match("LetRec.andRec", stmt_and)["matches_goal"] is True
    # Negative 1: identical let rec, mismatched conclusion must reject quickly (not maxRecDepth)
    wrong = run_match("LetRec.oeis", stmt_oeis_wrong, code=1)
    assert wrong["code"] == "goal_mismatch" and wrong["matches_goal"] is False, wrong
    # Negative 2: tampered let rec body must be rejected
    tampered = run_match("LetRec.tampered", stmt_tampered_goal, code=1)
    assert tampered["code"] == "goal_mismatch" and tampered["matches_goal"] is False, tampered


def check_incomplete_import(tmp, project, goal):
    # Three independent imports. A failed worker must not be replaced for
    # each queued import after the only theorem query has become incomplete.
    (project / "Diamond" / "CheckImports.lean").write_text(
        "import Diamond.Trust\nimport Diamond.Mutual\nimport Diamond.Extra\n"
        "theorem CheckImports.good : True := True.intro\n")
    wrapper = tmp / "broken-worker"
    marker = tmp / "worker-starts"
    wrapper.write_text(
        '#!/bin/sh\nif [ "$1" = serve ]; then\n'
        '  echo start >> "$STARTS"\n  read -r config\n  exit 86\nfi\n'
        'exec "$REAL_WORKER" "$@"\n')
    wrapper.chmod(0o755)
    env = dict(os.environ, LECK_WORKER=str(wrapper), REAL_WORKER=str(WORKER), STARTS=str(marker))
    # With warm imports the same failed handshake happens in the retained
    # target lane, after the scheduler has reported three cache hits.
    warm = tmp / "warm-dependencies"
    command([CLI, "verify", "+Diamond.CheckImports", "--artifact-dir", warm], project)
    for mode, jobs, started, cached in [
        ("inspect", 1, 1, False), ("match", 2, 2, False), ("verify", 1, 3, False),
        ("inspect", 4, 1, True), ("match", 4, 1, True),
    ]:
        marker.write_text("")
        args = [CLI, mode, "+Diamond.CheckImports", "-j", str(jobs), "--progress", "jsonl",
                "--artifact-dir", warm if cached else tmp / ("broken-" + mode), "--json"]
        if mode != "verify":
            args += ["--theorem", "CheckImports.good"]
        if mode == "match":
            args += ["--expect", goal]
        result = subprocess.run(args, cwd=project, env=env, text=True, capture_output=True)
        assert result.returncode == 2, (result.returncode, result.stderr, result.stdout)
        report = json.loads(result.stdout)
        assert report["outcome"] == "incomplete", report
        assert marker.read_text().splitlines() == ["start"] * started, report
        modules = report["modules"]
        assert len(modules) == 4, (report, result.stderr)
        states = [m["state"] for m in modules]
        if cached:
            assert states == ["reused"] * 3 + ["incomplete"], modules
            assert report["reason"] == modules[-1]["reason"], report
        else:
            assert states[-1] == "blocked" and states.count("blocked") == 4 - started, modules
        assert states.count("incomplete") == started, modules
        assert all(m.get("reason") for m in modules if m["state"] != "reused"), modules
        events = [json.loads(line.removeprefix("@leck-progress ")) for line in result.stderr.splitlines()
                  if line.startswith("@leck-progress ")]
        assert [e["total"] for e in events if e["event"] == "plan"] == [len(modules)], events
        done = [e for e in events if e["event"] == "module_done"]
        assert sorted((e["module"], e["state"], e["target"], e["reason"]) for e in done) == sorted(
            (m["name"], m["state"], m["name"] == "Diamond.CheckImports", m.get("reason")) for m in modules
        ), events
        assert sorted(e["module"] for e in events if e["event"] == "module_start") == sorted(
            m["name"] for m in modules if m["state"] == "incomplete"
        ), events
        if mode != "verify":
            assert report["code"] == "verification_failed" and "matches_goal" not in report, report


def suite(tmp):
    project, store = tmp / "project", tmp / "store"
    shutil.copytree(FIXTURE, project, ignore=shutil.ignore_patterns(".lake"))
    sysroot = subprocess.check_output(["lean", "--print-prefix"], cwd=project, text=True).strip()
    check_foundation_views(tmp, project, sysroot)
    destination = str(tmp / "issued.goal")
    messages = [{"sysroot": sysroot, "basePath": [], "foundation": []},
                {"foundationGoal": {"text": "UnknownFoundationName", "output": destination}},
                {"foundationGoal": {"text": "True", "output": destination}},
                {"foundationGoal": {"text": " ∧ ".join(["True"] * 320), "output": destination}},
                {"foundationGoal": {"text": "True", "output": str(tmp / "missing-directory" / "goal")}}]
    worker = subprocess.run([WORKER, "serve"], input="".join(json.dumps(x) + "\n" for x in messages),
                            stdout=subprocess.PIPE, text=True, cwd=project, check=True)
    replies = [json.loads(line) for line in worker.stdout.splitlines()]
    assert [reply["state"] for reply in replies] == ["ready", "goalError", "issued", "incomplete", "incomplete"]
    assert "maximum recursion depth" in replies[-2]["reason"]
    src = project / "Diamond"
    (src / "Trust.lean").write_text(
        "axiom Trust.first : True\naxiom Trust.unused : False\n"
        "theorem Trust.indirect : True := Trust.first\n")
    (src / "Mutual.lean").write_text(
        "axiom Token : Type\nmutual\n"
        "  inductive Tree where | branch : Forest → Tree\n"
        "  inductive Forest where | node : Tree → Forest | leaf : Token → Forest\nend\n"
        "theorem Mutual.usesTree (t : Tree) : t = t := rfl\n#print axioms Mutual.usesTree\n")
    (src / "Extra.lean").write_text("def unrelatedValue : Nat := 42\n")
    (src / "One.lean").write_text(
        "import Diamond.Trust\n"
        "theorem One.good : 1 + 1 = 2 := rfl\n"
        "theorem One.assumed : True := Trust.indirect\n"
        "theorem One.prime : True := True.intro\n"
        "theorem One.unfinished : True := by sorry\n"
        "theorem One.index : (⟨0, by decide⟩ : Fin 3) = 0 := rfl\n"
        "theorem One.poly.{u} : ∀ (α : Type u) (x : α), x = x := fun _ _ => rfl\n")
    (src / "Two.lean").write_text(
        "import Diamond.Extra\nimport Diamond.Trust\ntheorem Two.other : True := Trust.indirect\n"
        "theorem Two.prepare : True := True.intro\ntheorem Two.again : True := True.intro\n")
    goal = tmp / "official.txt"
    goal.write_text("Nat.succ 1 = 2\n")
    check_incomplete_import(tmp, project, goal)

    # A v0.1 worker may replay modules. A theorem query must stop at capability negotiation.
    legacy_worker = tmp / "old-worker"
    caps = json.loads(command([WORKER, "capabilities"], project))
    caps.pop("theoremQueries")
    caps.pop("goalPolicy")
    legacy_worker.write_text("#!/bin/sh\n[ \"$1\" = capabilities ] || exit 87\n"
                             "printf '%s\\n' '" + json.dumps(caps) + "'\n")
    legacy_worker.chmod(0o755)
    refused = json.loads(command([CLI, "inspect", "+Diamond.One", "--theorem", "One.good",
                                  "--artifact-dir", store, "--json"], project,
                                 dict(os.environ, LECK_WORKER=str(legacy_worker)), status=2))
    assert refused["code"] == "setup_error" and "capability" in refused["reason"]
    caps = json.loads(command([WORKER, "capabilities"], project))
    caps.pop("goalLimits")
    legacy_worker.write_text("#!/bin/sh\n[ \"$1\" = capabilities ] || exit 87\n"
                             "printf '%s\\n' '" + json.dumps(caps) + "'\n")
    refused = json.loads(command([CLI, "match", "+Diamond.One", "--theorem", "One.good", "--expect", goal,
                                  "--goal-max-rec-depth", "1024", "--artifact-dir", store, "--json"], project,
                                 dict(os.environ, LECK_WORKER=str(legacy_worker)), status=2))
    assert refused["code"] == "setup_error" and "goal elaboration limits" in refused["reason"]

    legacy = FIXTURE.parent / "v010"
    old_store = tmp / "old-store"
    metadata = json.loads((legacy / "manifest.json").read_text())
    archive = legacy / "diamond.tar.gz"
    assert hashlib.sha256(archive.read_bytes()).hexdigest() == metadata["fixture_sha256"]
    with tarfile.open(archive) as cache:
        cache.extractall(old_store, filter="data")
    initial = json.loads(command([CLI,"inspect","+Diamond.Main","--theorem","Diamond.result",
                                  "--artifact-dir",old_store,"--json"],project))
    assert initial["audit"]["visited"] > 0
    if os.environ.get("LECK_KERNEL") == "independent":
        assert all(m["state"] == "replayed" and
            m["key"] != metadata["modules"][m["name"]]["key"] for m in initial["modules"]), initial
    else:
        assert all(m["state"] == "reused" and
            m["key"] == metadata["modules"][m["name"]]["key"] for m in initial["modules"]), initial
    repeated = json.loads(command([CLI,"inspect","+Diamond.Main","--theorem","Diamond.result",
                                   "--artifact-dir",old_store,"--json"],project))
    assert repeated["audit"]["visited"] == 0 and repeated["axioms"] == initial["axioms"]

    def query(mode, target, name, *opts, code=0, cache=store):
        data = json.loads(command([CLI, mode, target, "--theorem", name, "--artifact-dir", cache,
                                   "--json", *opts], project, status=code))
        assert data["outcome"] == {0:"verified",1:"rejected",2:"incomplete"}[code], data
        return data

    first = query("match", "+Diamond.One", "One.good", "--expect", goal, "--fresh")
    assert first["matches_goal"] and first["axioms"] == [] and not first["goal_cache_hit"], first
    assert first["audit"]["visited"] > 0 and first["goal_references"], first
    moved = tmp / "same-statement.txt"
    shutil.copyfile(goal, moved)
    warm = query("match", "Diamond/One.lean", "One.good", "--expect", moved, "--no-build")
    assert warm["goal"] == first["goal"] and warm["goal_cache_hit"] and not warm["audit"]["visited"]
    assert all(m["replay_count"] == 0 for m in warm["modules"])
    limits = ["--goal-max-heartbeats", "300000", "--goal-max-rec-depth", "1024"]
    tuned = query("match", "+Diamond.One", "One.good", "--expect", goal, *limits)
    assert tuned["matches_goal"] and tuned["goal"] != first["goal"]
    assert tuned["goal_source"]["limits"] == {"maxHeartbeats": 300000, "maxRecDepth": 1024}
    tight = tmp / "tight-goal.txt"
    tight.write_text(" ∧ ".join(["True"] * 80))
    exhausted = query("match", "+Diamond.One", "One.good", "--expect", tight,
                      "--goal-max-heartbeats", "1", code=2)
    assert exhausted.get("matches_goal") is None and "heartbeat" in exhausted["reason"].lower(), exhausted
    moved.write_text("False")
    wrong = query("match", "+Diamond.One", "One.good", "--expect", moved, code=1)
    assert wrong["code"] == "goal_mismatch" and wrong["matches_goal"] is False
    assert wrong["goal"] != first["goal"] and row(wrong, "Diamond.One")["state"] == "reused"

    for value in ["Nat", "True\ntheorem smuggled : True := trivial", "Trust.indirect"]:
        moved.write_text(value)
        bad = query("match", "+Diamond.One", "One.good", "--expect", moved, code=2)
        assert bad["stage"] == "goal" and "matches_goal" not in bad and "axioms" not in bad, bad
    moved.write_bytes(b"\xff")
    assert query("match", "+Diamond.One", "One.good", "--expect", moved, code=2)["stage"] == "goal"
    for name, reason in [("Trust.indirect","wrong_owner"), ("Trust.noSuch","unknown_theorem")]:
        assert query("inspect", "+Diamond.One", name, code=1)["code"] == reason
    assert query("inspect", "+Diamond.Trust", "Trust.first", code=1)["code"] == "not_a_theorem"

    isolated = tmp / "shared"
    individually = tmp / "individual"
    query("inspect", "+Diamond.Trust", "Trust.indirect", cache=individually)
    imported = query("inspect", "+Diamond.One", "One.assumed", cache=individually)
    assert imported["axioms"] == ["Trust.first"] and imported["audit"]["shared"] > 0, imported
    assumed = query("inspect", "+Diamond.One", "One.assumed", cache=isolated)
    assert assumed["axioms"] == ["Trust.first"], assumed
    second = query("inspect", "+Diamond.Two", "Two.other", cache=isolated)
    assert second["axioms"] == assumed["axioms"] and second["audit"]["shared"] > 0, second
    # Both foundation boundaries (True and True.intro) come from a shared pack on
    # the first visit to the wider view. The next theorem must find them in that view.
    boundaries = tmp / "boundaries"
    query("inspect", "+Diamond.One", "One.prime", cache=boundaries)
    for theorem, shared in (("Two.prepare", 2), ("Two.again", 0)):
        counted = query("inspect", "+Diamond.Two", theorem, cache=boundaries)
        assert counted["axioms"] == [], counted
        assert counted["audit"] == {"visited": 1, "hits": 2, "cached": 2, "shared": shared}, counted
    # A redundant explicit import from an already pinned foundation does not alter any binding.
    (src / "FoundationPart.lean").write_text("def authorityValue : Nat := 1\n")
    (src / "Foundation.lean").write_text("import Diamond.FoundationPart\n")
    (src / "Another.lean").write_text(
        "import Diamond.FoundationPart\nimport Diamond.Trust\ntheorem Another.answer : True := Trust.indirect\n")
    command(["lake","build","+Diamond.Foundation:olean","+Diamond.Another:olean"],project)
    base_hash = hashlib.sha256(b"".join(bytes.fromhex(binding(project, m)["sha256"][0])
        for m in ("Diamond.Foundation","Diamond.FoundationPart"))).hexdigest()
    foundation = {"identity":base_hash,"modules":["Diamond.Foundation"],
                  "search_path":[str(project / ".lake/build/lib/lean")]}
    fixed = tmp / "trusted"
    for module, theorem in (("Diamond.One","One.assumed"),("Diamond.Another","Another.answer")):
        path = tmp / (module + ".json")
        path.write_text(json.dumps(dict(baseline=foundation,targets=[module],
            modules=[binding(project, m) for m in (module,"Diamond.Trust")])))
        viewed=json.loads(command([CLI,"inspect","--prepared",path,"--theorem",theorem,
                                   "--artifact-dir",fixed,"--json"],project))
        assert viewed["axioms"] == ["Trust.first"], viewed
    assert viewed["audit"]["shared"] > 0, viewed
    assert query("inspect", "+Diamond.One", "One.unfinished")["axioms"] == ["sorryAx"]
    assert query("inspect", "+Diamond.Mutual", "Mutual.usesTree")["axioms"] == ["Token"]
    # One identifier appears in the type and body. The type also references
    # a proposition ignored by reduction; the opaque body uses a separate axiom.
    (src / "Audit.lean").write_text(
        "axiom Audit.T : Type\naxiom Audit.seed : Audit.T\n"
        "axiom Audit.flag : Prop\naxiom Audit.unused : Audit.T\n"
        "noncomputable opaque Audit.hidden : Audit.T := Audit.seed\n"
        "def Audit.rel (_ : Prop) (x : Audit.T) := x = x\n"
        "theorem Audit.overlap : Audit.rel Audit.flag Audit.hidden := Eq.refl Audit.hidden\n")
    cold = query("inspect", "+Diamond.Audit", "Audit.overlap")
    warm = query("inspect", "+Diamond.Audit", "Audit.overlap", "--no-build")
    assert sorted(cold["axioms"]) == ["Audit.T", "Audit.flag", "Audit.seed"], cold
    assert warm["axioms"] == cold["axioms"] and not warm["audit"]["visited"], warm

    probe = tmp / "Axioms.lean"
    probe.write_text("import Diamond.One\n#print axioms One.assumed\n#print axioms One.unfinished\n")
    oracle = command(["lake","env","lean",probe], project)
    assert "[Trust.first]" in oracle and "[sorryAx]" in oracle, oracle
    # Traverse the mutual group from a clean state in its defining module. This queries
    # Lean directly before the compiler exports per-declaration axiom summaries.
    mutual_oracle = command(["lake","env","lean",src/"Mutual.lean"],project)
    assert "[Token]" in mutual_oracle, mutual_oracle
    moved.write_text("∀ (α : Type v) (x : α), x = x")
    assert query("match", "+Diamond.One", "One.poly", "--expect", moved)["matches_goal"]
    moved.write_text("(⟨0, by decide⟩ : Fin 3) = 0")
    assert query("match", "+Diamond.One", "One.index", "--expect", moved)["matches_goal"]
    check_let_rec_witness(tmp, project, store)

    manifest = tmp / "prepared.json"
    manifest.write_text(json.dumps({"targets":["Diamond.One"],"modules":[
        binding(project, m) for m in ("Diamond.One","Diamond.Trust")]}))
    prepared = json.loads(command([CLI,"inspect","--prepared",manifest,"--theorem","One.assumed",
                                   "--artifact-dir",isolated,"--json"],project))
    assert prepared["axioms"] == assumed["axioms"] and not prepared["audit"]["visited"]

    concurrent = tmp / "concurrent"
    def inspect(_):
        return query("inspect", "+Diamond.One", "One.assumed", "--no-build", cache=concurrent)
    with ThreadPoolExecutor(max_workers=2) as pool:
        pair = list(pool.map(inspect, range(2)))
    assert all(r["axioms"] == ["Trust.first"] for r in pair)
    for record in (concurrent / "queries/records").glob("*.leck"):
        r = json.loads(record.read_text())
        if r["module"] in {"target-audit","import-audit","owner-audit"}:
            (concurrent / "queries/objects" / r["object"]).write_bytes(b"damage")
    repaired = inspect(None)
    assert repaired["axioms"] == ["Trust.first"] and repaired["audit"]["visited"] > 0, repaired
    (src / "Trust.lean").write_text("axiom Trust.second : True\ntheorem Trust.indirect : True := Trust.second\n")
    changed = query("inspect", "+Diamond.One", "One.assumed", cache=isolated)
    assert changed["axioms"] == ["Trust.second"] and changed["audit"]["visited"] > 0, changed
    print("independent axiom oracle, target ownership, goal binding and cache recovery passed", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        suite(Path(temp))
