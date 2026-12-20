use anyhow::{Result, ensure};
use leck::{Baseline, Binding, PreparedModules};
use leck::{Inputs, Outcome, Session, SessionLimits, TargetReplay, VerifyRequest};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};

fn request(directory: &Path, store: &Path) -> VerifyRequest {
    VerifyRequest {
        inputs: Inputs::LakeProject {
            directory: directory.into(),
            target: Some("+Submission".into()),
            no_build: false,
        },
        artifact_dir: store.into(),
        jobs: 1,
        threads_per_module: 1,
        target_replay: TargetReplay::Fresh,
        output: None,
        worker: None,
    }
}

#[test]
#[ignore = "requires the pinned native worker"]
fn portable_goal_requires_the_issued_specification() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let project = tmp.path();
    fs::write(
        project.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        project.join("lakefile.toml"),
        "name=\"scope\"\n[[lean_lib]]\nname=\"Spec\"\n[[lean_lib]]\nname=\"Submission\"\n",
    )?;
    fs::write(
        project.join("Spec.lean"),
        "def criterion (n : Nat) : Prop := n = 0\n",
    )?;
    fs::write(
        project.join("Submission.lean"),
        "import Spec\ntheorem Submission.answer : criterion 0 := rfl\n",
    )?;
    let store = project.join("store");
    let candidate = request(project, &store);
    let mut spec_request = candidate.clone();
    if let Inputs::LakeProject { target, .. } = &mut spec_request.inputs {
        *target = Some("+Spec".into());
    }
    let mut issuer = Session::new(leck::SessionConfig::new(project, &store))?;
    let goal = issuer
        .verify_module(&spec_request)
        .expect("verified specification")
        .prepare_goal_in("Spec", "criterion 0")?;
    let receipt = project.join("goal.json");
    goal.save(&receipt)?;
    let mut reader = Session::new(leck::SessionConfig::new(project, &store))?;
    let restored = reader.load_goal(&receipt)?;
    assert_eq!(restored.key(), goal.key());
    {
        let mut module = reader.verify_module(&candidate).expect("initial target");
        let mut theorem = module.theorem("Submission.answer");
        // Releasing one specification must leave the shared basis mapped
        // for the next query in this very same worker.
        for _ in 0..3 {
            assert_eq!(theorem.check(&restored).matches_goal, Some(true));
        }
    }
    fs::write(
        project.join("Spec.lean"),
        "def criterion (n : Nat) : Prop := n + 0 = 0\n",
    )?;
    let mut changed_module = reader.verify_module(&candidate).expect("revised target");
    let mut theorem = changed_module.theorem("Submission.answer");
    let changed = theorem.check(&restored);
    assert_eq!(changed.module_outcome, Some(Outcome::Verified));
    assert_eq!(changed.code, "context_mismatch");
    assert_eq!(changed.matches_goal, None);
    assert_eq!(
        theorem.check_application(&restored, "Not").code,
        "context_mismatch"
    );
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker; scripts/test.sh runs this after building it"]
fn frozen_goals_with_nested_polymorphic_matches() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let term = "∀ (α : Type u) (v : Option (Option α)) (d : α), \
                (match v with | some (some x) => x | _ => d) = Option.elim v d (fun i => i.getD d)";
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"test\"\n[[lean_lib]]\nname=\"Submission\"\n",
    )?;
    fs::write(
        root.join("Submission.lean"),
        format!(
            "theorem Submission.answer : {term} := by\n  intro α v d\n  cases v with\n  | none => rfl\n  | some i => cases i <;> rfl\n"
        ),
    )?;
    let candidate = request(root, &root.join("store"));
    let receipt = root.join("expected.json");
    let mut issuer = Session::open(&candidate)?;
    issuer.reuse_goal_environment(std::num::NonZeroUsize::MIN)?;
    let goal = issuer.prepare_goal(term)?;
    assert_eq!(goal.key(), issuer.prepare_goal_fresh(term)?.key());
    // Matching two discriminants may emit a sparse cases-on helper inside the matcher.
    let sparse = "∀ a b : Sum Nat Nat, (match a, b with \
                  | .inl x, .inr y => x = y | .inr x, .inl y => x = y | _, _ => False) → True";
    assert_eq!(
        issuer.prepare_goal(sparse)?.key(),
        issuer.prepare_goal_fresh(sparse)?.key()
    );
    goal.save(&receipt)?;
    drop(issuer);

    let mut reader = Session::open(&candidate)?;
    let restored = reader.load_goal(&receipt)?;
    let wrong = reader.prepare_goal(&term.replace("Option.elim v d (fun i => i.getD d)", "d"))?;
    let mut module = reader.verify_module(&candidate).expect("verified target");
    let mut theorem = module.theorem("Submission.answer");
    let report = theorem.check(&restored);
    assert_eq!(report.matches_goal, Some(true), "{:?}", report.reason);
    assert!(
        report
            .goal_references
            .unwrap()
            .iter()
            .all(|(n, _)| !n.starts_with("Leck.expectedGoal"))
    );
    assert_eq!(theorem.check(&wrong).matches_goal, Some(false));
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker; scripts/test.sh runs this after building it"]
fn recursive_goals_and_renamed_universes_have_kernel_witnesses() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let recursive =
        "let rec f : List Nat → Nat\n  | [] => 0\n  | _ :: xs => (f xs).succ\n∀ xs, f xs = f xs";
    let poly = "∀ (α : Type x) (β : Type y), Nonempty α → Nonempty β → Nonempty α";
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"test\"\n[[lean_lib]]\nname=\"Submission\"\n",
    )?;
    let header = recursive.replace('\n', "\n    ");
    let implication = format!("True → False → (\n    {header})");
    fs::write(
        root.join("Submission.lean"),
        format!(
            "theorem Submission.recursive :\n    {header} := fun _ => rfl\n\
         theorem Submission.withPremises : {implication} := fun _ h => h.elim\n\
         theorem Submission.reversed.{{v,u}} : {} := fun _ _ a _ => a\n\
         def Submission.secondType.{{u,v}} (_ : Type u) (B : Type v) : Type v := B\n\
         theorem Submission.viaAlias.{{u,v}} : ∀ (A : Submission.secondType (Type u) (Type v))\n\
           (B : Type u), Nonempty A → Nonempty B → Nonempty A := fun _ _ a _ => a\n\
         theorem Submission.repeated.{{u,v}} : ∀ (A B : Type u) (_ : Type v),\n\
           Nonempty A → Nonempty B → Nonempty A := fun _ _ _ a _ => a\n",
            poly.replace("Type x", "Type u").replace("Type y", "Type v")
        ),
    )?;
    let req = request(root, &root.join("store"));
    let mut session = Session::open(&req)?;
    session.reuse_goal_environment(std::num::NonZeroUsize::MIN)?;
    let rec = session.prepare_goal(recursive)?;
    assert_eq!(rec.key(), session.prepare_goal_fresh(recursive)?.key());
    let wrong_rec = session.prepare_goal(&recursive.replace("= f xs", "= 0"))?;
    let chain = session.prepare_goal(&implication)?;
    let swapped = session.prepare_goal(&implication.replace("True → False", "False → True"))?;
    let expected = session.prepare_goal(poly)?;
    let wrong_poly = session.prepare_goal(&poly.replace("→ Nonempty α", "→ Nonempty β"))?;
    let non_bijection = session.prepare_goal(
        "∀ (A : Type x) (B : Type y) (_ : Type y), Nonempty A → Nonempty B → Nonempty A",
    )?;
    let mut module = session.verify_module(&req).expect("verified submission");
    let mut theorem = module.theorem("Submission.recursive");
    let report = theorem.check(&rec);
    assert_eq!(report.matches_goal, Some(true), "{:?}", report.reason);
    assert!(!report.goal_axioms.unwrap().iter().any(|s| s == "sorryAx"));
    assert!(
        report
            .goal_references
            .unwrap()
            .iter()
            .all(|(n, _)| !n.starts_with("Leck.expectedGoal"))
    );
    assert_eq!(theorem.check(&wrong_rec).matches_goal, Some(false));
    let mut cut = module.theorem("Submission.withPremises");
    assert_eq!(cut.check(&chain).matches_goal, Some(true));
    assert_eq!(cut.check(&swapped).matches_goal, Some(false));
    for name in ["Submission.reversed", "Submission.viaAlias"] {
        let mut theorem = module.theorem(name);
        let ok = theorem.check(&expected);
        assert_eq!(ok.matches_goal, Some(true), "{name}: {:?}", ok.reason);
        assert_eq!(theorem.check(&wrong_poly).matches_goal, Some(false));
    }
    assert_eq!(
        module
            .theorem("Submission.repeated")
            .check(&non_bijection)
            .matches_goal,
        Some(false)
    );
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker; scripts/test.sh runs this after building it"]
fn goal_limits_bind_cache_keys_and_portable_receipts() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    let config = |store: &str| leck::SessionConfig::new(root, root.join(store));
    let mut session = Session::new(config("first"))?;
    let ordinary = session.prepare_goal("True")?;
    assert!(
        serde_json::to_value(ordinary.source())?
            .get("limits")
            .is_none()
    );
    session.reuse_goal_environment(std::num::NonZeroUsize::MIN)?;
    let deep = vec!["True"; 320].join(" ∧ ");
    assert!(session.prepare_goal(&deep).is_err());
    let limits = leck::GoalLimits {
        max_rec_depth: Some(2048),
        ..Default::default()
    };
    session.set_goal_limits(limits)?;
    let tuned = session.prepare_goal("True")?;
    assert_ne!(ordinary.key(), tuned.key());
    assert!(session.prepare_goal("True")?.cache_hit());
    let g = session.prepare_goal(&deep)?;
    assert_eq!(g.key(), session.prepare_goal_fresh(&deep)?.key());
    let receipt = root.join("goal.json");
    g.save(&receipt)?;
    session.set_goal_limits(Default::default())?;
    assert_eq!(ordinary.key(), session.prepare_goal("True")?.key());
    assert!(session.prepare_goal(&deep).is_err());
    assert_eq!(g.key(), session.load_goal(&receipt)?.key());
    let mut other = Session::new(config("empty"))?;
    assert!(other.load_goal(&receipt).is_err());
    other.set_goal_limits(limits)?;
    assert_eq!(g.key(), other.load_goal(&receipt)?.key());
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker; scripts/test.sh runs this after building it"]
fn resident_submissions_and_frozen_goals() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let file = temp.path().join("goal.json");
    let mut requests = Vec::new();
    for (dir, proof) in [("first", "True.intro"), ("second", "Dependency.assumption")] {
        let root = temp.path().join(dir);
        fs::create_dir(&root)?;
        fs::write(
            root.join("lean-toolchain"),
            include_str!("../lean-toolchain"),
        )?;
        fs::write(
            root.join("lakefile.toml"),
            "name=\"example\"\n[[lean_lib]]\nname=\"Submission\"\n",
        )?;
        fs::write(
            root.join("Submission.lean"),
            format!(
                "axiom Dependency.assumption : True\ntheorem Submission.answer : True := {proof}\n\
                 theorem Submission.refutation : ¬ False := fun h => h\n\
                 def Submission.skip (_ : Prop) : Prop := True\n"
            ),
        )?;
        requests.push(request(&root, &temp.path().join("store")));
    }
    let mut session = Session::open(&requests[0])?;
    let goal = session.prepare_goal("True")?;
    goal.save(&file)?;
    let wrong = session.prepare_goal("False")?;
    let mut first = session.verify_module(&requests[0]).expect("first module");
    let mut theorem = first.theorem("Submission.answer");
    assert!(theorem.ty()?.contains("True"));
    assert_eq!(theorem.check(&goal).axioms.unwrap(), Vec::<String>::new());
    assert_eq!(theorem.check(&wrong).matches_goal, Some(false));
    let mut refutation = first.theorem("Submission.refutation");
    assert_eq!(refutation.check(&wrong).matches_goal, Some(false));
    let applied = refutation.check_application(&wrong, "Not");
    assert_eq!(applied.code, "matched", "{:?}", applied.reason);
    assert_eq!(applied.matches_goal, Some(true));
    assert!(applied.goal_source.is_none());
    let provenance = applied.goal_application.unwrap();
    assert_eq!(provenance.operator, "Not");
    assert_eq!(provenance.argument, wrong.key());
    assert_eq!(provenance.argument_source.text, "False");
    assert!(
        applied
            .goal_references
            .unwrap()
            .iter()
            .any(|(n, _)| n == "Not")
    );
    let bytes = serde_json::to_vec(&("leck.goal.application.v1", "Not", wrong.key()))?;
    assert_eq!(
        applied.goal.unwrap(),
        format!("{:x}", Sha256::digest(bytes))
    );
    assert_eq!(
        refutation.check_application(&goal, "Not").code,
        "goal_mismatch"
    );
    assert_eq!(
        refutation.check_application(&wrong, "Submission.skip").code,
        "invalid_goal_operator"
    );
    drop(first);
    for operator in ["True", "id", "MissingOperator"] {
        let report = session
            .verify_module(&requests[0])
            .expect("new worker")
            .theorem("Submission.refutation")
            .check_application(&wrong, operator);
        assert_eq!(report.outcome, Outcome::Incomplete);
        assert_eq!(report.matches_goal, None);
    }
    let reloaded = session.load_goal(&file)?;
    assert_eq!(goal.key(), reloaded.key());
    let mut second = session.verify_module(&requests[1]).expect("second module");
    let judged = second.theorem("Submission.answer").check(&reloaded);
    assert_eq!(judged.verification.outcome, Outcome::Verified);
    assert_eq!(judged.axioms.unwrap(), ["Dependency.assumption"]);
    let mut client = requests[0].clone();
    client.artifact_dir = temp.path().join("other-store");
    let mut other = Session::with_limits(
        &client,
        SessionLimits {
            max_requests: 1,
            max_resident_bytes: Some(1),
        },
    )?;
    let rebuilt = other.load_goal(&file)?;
    assert_eq!(rebuilt.key(), goal.key());
    assert_eq!(other.prepare_goal_fresh("True")?.key(), goal.key());
    assert!(
        other
            .verify_module(&client)
            .expect("recycled worker")
            .theorem("Submission.answer")
            .check(&rebuilt)
            .matches_goal
            .unwrap()
    );
    let mut altered: serde_json::Value = serde_json::from_slice(&fs::read(&file)?)?;
    altered["source"]["text"] = "False".into();
    fs::write(&file, serde_json::to_vec(&altered)?)?;
    ensure!(other.load_goal(&file).is_err(), "replaced frozen source");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for name in ["legacy", "missing-acknowledgment"] {
            let wrapper = temp.path().join(name);
            fs::write(&wrapper, include_bytes!("fixtures/application-protocol.py"))?;
            fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))?;
            client.worker = Some(wrapper);
            let mut old = Session::open(&client)?;
            let mut module = old.verify_module(&client).expect("verified target");
            let mut theorem = module.theorem("Submission.answer");
            assert_eq!(theorem.check(&rebuilt).matches_goal, Some(true));
            let applied = theorem.check_application(&rebuilt, "Not");
            assert_eq!(applied.outcome, Outcome::Incomplete);
            assert!(applied.matches_goal.is_none());
        }
        let wrapper = temp.path().join("worker");
        fs::write(&wrapper, include_bytes!("fixtures/interrupt-query.py"))?;
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))?;
        fs::write(temp.path().join("interrupt-next-query"), b"")?;
        client.worker = Some(wrapper);
        let mut recovering = Session::open(&client)?;
        let mut first = recovering
            .verify_module(&client)
            .expect("check before interruption");
        let interrupted = first.theorem("Submission.answer").check(&rebuilt);
        assert_eq!(interrupted.outcome, Outcome::Incomplete);
        assert!(interrupted.matches_goal.is_none());
        drop(first);
        let mut next = recovering
            .verify_module(&client)
            .expect("replacement worker");
        assert_eq!(
            next.theorem("Submission.answer")
                .check(&rebuilt)
                .matches_goal,
            Some(true)
        );
    }
    let help = Command::new(env!("CARGO_BIN_EXE_leck"))
        .args(["match", "--help"])
        .output()?;
    assert!(help.status.success() && String::from_utf8_lossy(&help.stdout).contains("--expect"));
    Ok(())
}

fn prepared(root: &Path, targets: &[&str], names: &[&str]) -> Result<VerifyRequest> {
    let mut modules = Vec::new();
    for name in names {
        let path = root
            .join(".lake/build/lib/lean")
            .join(name.replace('.', "/"))
            .with_extension("olean");
        let mut sha256 = Vec::new();
        for suffix in ["", ".server", ".private"] {
            let mut part = path.as_os_str().to_owned();
            part.push(suffix);
            if Path::new(&part).is_file() {
                sha256.push(format!("{:x}", Sha256::digest(fs::read(part)?)));
            }
        }
        modules.push(Binding {
            name: name.to_string(),
            path,
            sha256,
        });
    }
    let mut req = request(root, &root.join("store"));
    req.inputs = Inputs::PreparedModules(PreparedModules {
        targets: targets.iter().map(|s| s.to_string()).collect(),
        modules,
        baseline: Baseline::default(),
    });
    Ok(req)
}

#[test]
#[ignore = "requires the pinned native worker"]
fn foundation_operator_preserves_universes_references_and_axioms() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"ops\"\n[[lean_lib]]\nname=\"Foundation\"\n[[lean_lib]]\nname=\"Submission\"\n",
    )?;
    fs::write(
        root.join("Foundation.lean"),
        "axiom alternative : Prop\ndef Lifted (p : Prop) : Prop := p ∨ alternative\n",
    )?;
    fs::write(
        root.join("Submission.lean"),
        "import Foundation\ntheorem Submission.answer.{u} : Lifted (∀ a : Type u, a = a) := Or.inl (fun _ => rfl)\n",
    )?;
    ensure!(
        Command::new("lake")
            .args(["build", "+Submission:olean"])
            .current_dir(root)
            .status()?
            .success()
    );
    let lib = root.join(".lake/build/lib/lean");
    let mut req = prepared(root, &["Submission"], &["Submission"])?;
    let foreign = Session::open(&req)?.prepare_goal("True")?;
    if let Inputs::PreparedModules(p) = &mut req.inputs {
        p.baseline = Baseline {
            modules: vec!["Foundation".into()],
            identity: Some(format!(
                "{:x}",
                Sha256::digest(fs::read(lib.join("Foundation.olean"))?)
            )),
            search_path: vec![lib],
        };
    }
    let mut session = Session::open(&req)?;
    let argument = session.prepare_goal("∀ a : Type u, a = a")?;
    let mut module = session.verify_module(&req).expect("checked target");
    let mut theorem = module.theorem("Submission.answer");
    let applied = theorem.check_application(&argument, "Lifted");
    assert_eq!(applied.code, "matched", "{:?}", applied.reason);
    assert!(
        applied
            .goal_references
            .unwrap()
            .contains(&("Lifted".into(), "Foundation".into()))
    );
    assert!(
        applied
            .goal_axioms
            .unwrap()
            .contains(&"alternative".to_owned())
    );
    assert_eq!(
        theorem.check_application(&argument, "Not").matches_goal,
        Some(false)
    );
    assert_eq!(
        theorem.check_application(&foreign, "Lifted").outcome,
        Outcome::Incomplete
    );
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker; scripts/test.sh runs this after building it"]
fn warm_suffix_reuses_only_an_exact_pinned_prefix() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"test\"\n[[lean_lib]]\nname=\"Lib\"\nglobs=[\"Lib.+\"]\n",
    )?;
    fs::create_dir(root.join("Lib"))?;
    for (name, text) in [
        (
            "Base",
            "module\npublic axiom First : True\npublic theorem Lib.base : True := First\n",
        ),
        (
            "Mid",
            "module\npublic import Lib.Base\npublic theorem Lib.mid : True := Lib.base\n",
        ),
        ("New", "theorem newLemma : True := True.intro\n"),
        (
            "After",
            "module\npublic import Lib.Mid\npublic theorem Lib.after : True := Lib.mid\n",
        ),
        (
            "Next",
            "import Lib.After\ntheorem Lib.next : True := Lib.after\n",
        ),
        (
            "Mixed",
            "import Lib.Next\nimport Lib.After\ntheorem Lib.mixed : True := Lib.next\n",
        ),
        (
            "Top",
            "import Lib.Mixed\ntheorem Lib.top : True := Lib.mixed\n",
        ),
        (
            "Outside",
            "import Lib.New\nimport Lib.Mid\ntheorem Lib.outside : True := newLemma\n",
        ),
    ] {
        fs::write(root.join("Lib").join(name).with_extension("lean"), text)?;
    }
    let build = || -> Result<()> {
        let build = Command::new("lake")
            .args(["build", "+Lib.Outside:olean", "+Lib.Top:olean"])
            .current_dir(root)
            .output()?;
        ensure!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        Ok(())
    };
    build()?;
    let roots = prepared(root, &["Lib.Mid"], &["Lib.Base", "Lib.Mid"])?;
    let mut session = Session::open(&roots)?;
    let goal = session.prepare_goal("True")?;
    let wrong = session.prepare_goal("False")?;
    let pin = session.pin_imports(&roots).unwrap();
    // A new dependency before a pinned one is not a suffix, even when warm.
    let outside = prepared(
        root,
        &["Lib.Outside"],
        &["Lib.New", "Lib.Base", "Lib.Mid", "Lib.Outside"],
    )?;
    for _ in 0..2 {
        let module = session.verify_with_imports(&pin, &outside).unwrap();
        assert_eq!(module.pinned_imports(), 0);
        assert_eq!(module.report().modules[0].name, "Lib.New");
    }
    // A cold suffix goes through ordinary replay. Once warm, the only
    // direct imports are unpinned, but both share the same pinned prefix.
    let mixed = prepared(
        root,
        &["Lib.Mixed"],
        &["Lib.Mixed", "Lib.Next", "Lib.After", "Lib.Mid", "Lib.Base"],
    )?;
    // A cold suffix must not hide a mismatched prefix behind the private
    // snapshot, even when the submitted digest still matches the pin.
    let mut wrong_prefix = mixed.clone();
    if let Inputs::PreparedModules(p) = &mut wrong_prefix.inputs {
        assert_eq!(p.modules[4].name, "Lib.Base");
        p.modules[4].path = p.modules[3].path.clone();
    }
    assert!(
        matches!(session.verify_with_imports(&pin, &wrong_prefix), Err(r) if r.outcome == Outcome::Incomplete)
    );
    let mut cold = session.verify_with_imports(&pin, &mixed).unwrap();
    assert_eq!(cold.pinned_imports(), 0);
    let original = cold.theorem("Lib.mixed").check(&goal);
    let keys = |r: &leck::TheoremReport| {
        r.verification
            .modules
            .iter()
            .map(|m| (m.name.clone(), m.key.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(original.axioms.as_ref().unwrap(), &["First"]);
    assert_eq!(original.verification.modules[2].name, "Lib.After");
    assert_eq!(original.verification.modules[2].replay_count, 1);
    assert_eq!(original.verification.modules[3].replay_count, 1);
    drop(cold);
    let check_mixed = |session: &mut Session, input: &VerifyRequest| {
        let mut warm = session.verify_with_imports(&pin, input).unwrap();
        assert_eq!(warm.pinned_imports(), 2);
        let report = warm.theorem("Lib.mixed").check(&goal);
        assert_eq!(keys(&report), keys(&original));
        assert_eq!(report.axioms, original.axioms);
        assert_eq!(report.ty, original.ty);
        assert_eq!(report.matches_goal, Some(true));
        assert_eq!(
            report
                .verification
                .modules
                .iter()
                .map(|m| m.replay_count)
                .collect::<Vec<_>>(),
            [0, 0, 0, 0, 1]
        );
        assert_eq!(
            warm.theorem("Lib.mixed").check(&wrong).matches_goal,
            Some(false)
        );
    };
    check_mixed(&mut session, &mixed);
    // Hybrid reuse must identify the kernel for both pinned and warm imports.
    {
        let mut hybrid =
            Session::open_with_kernel(&roots, SessionLimits::default(), leck::Kernel::Hybrid)?;
        let pin = hybrid.pin_imports(&roots).unwrap();
        let cold = hybrid.verify_with_imports(&pin, &mixed).unwrap();
        assert_eq!(cold.pinned_imports(), 0);
        drop(cold);
        let warm = hybrid.verify_with_imports(&pin, &mixed).unwrap();
        assert_eq!(warm.pinned_imports(), 2);
        let modules = &warm.report().modules;
        assert_eq!(modules.len(), 5);
        for m in modules {
            assert_eq!(
                m.hybrid,
                Some(leck::HybridReplay::Independent),
                "{}",
                m.name
            );
        }
        let key = modules[3].key.as_ref().unwrap();
        let path = root.join("store/records").join(format!("{key}.leck"));
        drop(warm);
        let mut record: serde_json::Value = serde_json::from_slice(&fs::read(&path)?)?;
        record.as_object_mut().unwrap().remove("hybrid").unwrap();
        fs::write(path, serde_json::to_vec(&record)?)?;
        assert!(matches!(
            hybrid.verify_with_imports(&pin, &mixed),
            Err(r) if r.outcome == Outcome::Incomplete
                && r.reason.as_deref() == Some("cached replay policy mismatch")
        ));
    }
    // All three extra imports have warm records. Avoid launching a header
    // process per dependency for a longer chain.
    let longer = prepared(
        root,
        &["Lib.Top"],
        &[
            "Lib.Base",
            "Lib.Mid",
            "Lib.After",
            "Lib.Next",
            "Lib.Mixed",
            "Lib.Top",
        ],
    )?;
    let mut top = session.verify_with_imports(&pin, &longer).unwrap();
    assert_eq!(top.pinned_imports(), 0);
    assert_eq!(top.theorem("Lib.top").check(&goal).axioms, original.axioms);
    drop(top);
    drop(session);
    let mut session = Session::open(&roots)?;
    // A damaged suffix certificate must be repaired by ordinary dispatch.
    let damage = |index: usize| -> Result<()> {
        let key = original.verification.modules[index].key.as_ref().unwrap();
        let path = root.join("store/records").join(format!("{key}.leck"));
        let record: serde_json::Value = serde_json::from_slice(&fs::read(path)?)?;
        fs::write(
            root.join("store/objects")
                .join(record["object"].as_str().unwrap()),
            b"damaged",
        )?;
        Ok(())
    };
    damage(2)?;
    let repaired = session.verify_with_imports(&pin, &mixed).unwrap();
    assert_eq!(repaired.pinned_imports(), 0);
    assert_eq!(repaired.report().modules[2].replay_count, 1);
    drop(repaired);
    // A late miss must discard the earlier hit and use ordinary dispatch.
    drop(session); // Release the worker's certificate mapping on Windows.
    damage(3)?;
    let mut session = Session::open(&roots)?;
    let repaired = session.verify_with_imports(&pin, &mixed).unwrap();
    assert_eq!(repaired.pinned_imports(), 0);
    assert_eq!(repaired.report().modules[2].replay_count, 0);
    assert_eq!(repaired.report().modules[3].replay_count, 1);
    drop(repaired);
    let mut bad_suffix = mixed.clone();
    if let Inputs::PreparedModules(p) = &mut bad_suffix.inputs {
        assert_eq!(p.modules[2].name, "Lib.After");
        p.modules[2].sha256[2] = "0".repeat(64);
    }
    assert!(
        matches!(session.verify_with_imports(&pin, &bad_suffix), Err(r) if r.outcome == Outcome::Incomplete)
    );
    // The original files and shared certificates may disappear or be replaced after issuance.
    // A rotated worker must use the exact verified bytes owned by the handle.
    // An unused binding must not force resolution of the original prefix files.
    let extra = prepared(
        root,
        &["Lib.Mixed"],
        &[
            "Lib.Mixed",
            "Lib.Next",
            "Lib.After",
            "Lib.Mid",
            "Lib.Base",
            "Lib.New",
        ],
    )?;
    damage(0)?;
    fs::remove_file(root.join(".lake/build/lib/lean/Lib/Base.olean"))?;
    check_mixed(&mut session, &mixed);
    check_mixed(&mut session, &extra);
    fs::write(
        root.join("Lib/Base.lean"),
        "module\npublic axiom Second : True\npublic theorem Lib.base : True := Second\n",
    )?;
    build()?;
    let changed_mixed = prepared(
        root,
        &["Lib.Mixed"],
        &["Lib.Base", "Lib.Mid", "Lib.After", "Lib.Next", "Lib.Mixed"],
    )?;
    let mut changed_module = session.verify_with_imports(&pin, &changed_mixed).unwrap();
    assert_eq!(changed_module.pinned_imports(), 0);
    assert_eq!(
        changed_module
            .theorem("Lib.mixed")
            .check(&goal)
            .axioms
            .unwrap(),
        ["Second"]
    );
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker; scripts/test.sh runs this after building it"]
fn pinned_imports_are_immutable_and_follow_actual_target_imports() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"test\"\n[[lean_lib]]\nname=\"Lib\"\nglobs=[\"Lib.+\"]\n",
    )?;
    fs::create_dir(root.join("Lib"))?;
    for (name, text) in [
        (
            "Base",
            "axiom First : True\ntheorem Lib.base : True := First\n",
        ),
        ("Side", "def extraValue : Nat := 7\n"),
        (
            "Mid",
            "import Lib.Base\ntheorem Lib.mid : True := Lib.base\n",
        ),
        (
            "Use",
            "import Lib.Mid\ntheorem Lib.answer : True := Lib.mid\n",
        ),
        (
            "Both",
            "import Lib.Side\nimport Lib.Mid\ntheorem Lib.both : True := Lib.mid\n",
        ),
        ("New", "theorem newLemma : True := True.intro\n"),
        (
            "Outside",
            "import Lib.New\nimport Lib.Mid\ntheorem Lib.outside : True := newLemma\n",
        ),
    ] {
        fs::write(root.join("Lib").join(name).with_extension("lean"), text)?;
    }
    let build = || -> Result<()> {
        let build = Command::new("lake")
            .args([
                "build",
                "+Lib.Use:olean",
                "+Lib.Both:olean",
                "+Lib.Outside:olean",
            ])
            .current_dir(root)
            .output()?;
        ensure!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        Ok(())
    };
    build()?;
    let roots = prepared(
        root,
        &["Lib.Mid", "Lib.Side"],
        &["Lib.Side", "Lib.Base", "Lib.Mid"],
    )?;
    let used = prepared(root, &["Lib.Use"], &["Lib.Base", "Lib.Mid", "Lib.Use"])?;
    let both = prepared(
        root,
        &["Lib.Both"],
        &["Lib.Both", "Lib.Mid", "Lib.Side", "Lib.Base"],
    )?;
    let mut session = Session::with_limits(
        &used,
        SessionLimits {
            max_requests: 1,
            max_resident_bytes: None,
        },
    )?;
    session.reuse_goal_environment(std::num::NonZeroUsize::MIN)?;
    let goal = session.prepare_goal("True")?;
    let wrong = session.prepare_goal("False")?;
    assert_eq!(goal.key(), session.prepare_goal_fresh("True")?.key());
    assert!(session.prepare_goal("UnknownGoalDeclaration").is_err());
    assert_eq!(wrong.key(), session.prepare_goal("False")?.key());
    let pin = session.pin_imports(&roots).unwrap();
    assert_eq!(pin.report().modules.len(), 3);
    assert_eq!(session.warm_imports(&pin, 1)?, 3);
    assert!(session.warm_imports(&pin, 0).is_err());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let wrapper = root.join("count-worker");
        fs::write(
            &wrapper,
            br#"#!/bin/sh
case "$1" in
    serve) echo "$LEAN_NUM_THREADS" >> "$0.starts" ;;
    capabilities)
        echo probe >> "$0.probes"
        if [ -f "$0.caps" ]; then exec cat "$0.caps"; fi
        ;;
esac
exec "$LECK_WORKER" "$@"
"#,
        )?;
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))?;
        let mut library = roots.clone();
        library.worker = Some(wrapper.clone());
        library.jobs = 4;
        library.threads_per_module = 4;
        let mut four = Session::open(&library)?;
        let publication = root.join("publication");
        let key = four.publish_imports(&library, &publication)?;
        let starts = root.join("count-worker.starts");
        assert!(
            !starts.exists(),
            "a warm publication started a target worker"
        );
        four.reuse_goal_environment(std::num::NonZeroUsize::new(4).unwrap())?;
        let first = four.prepare_goal("True ∧ True")?;
        assert!(!first.cache_hit());
        let opened = four.open_readonly_imports(&publication.join(key.clone()), &key)?;
        four.warm_imports(&opened, 4)?;
        let mut target = used.clone();
        target.worker = Some(wrapper);
        target.jobs = 4;
        target.threads_per_module = 4;
        let probes = root.join("count-worker.probes");
        fs::write(&probes, "")?;
        let mut checked = four.verify_with_imports(&opened, &target).unwrap();
        assert_eq!(
            checked.theorem("Lib.answer").check(&goal).matches_goal,
            Some(true)
        );
        assert_eq!(fs::read_to_string(starts)?, "4\n");
        assert_eq!(fs::read_to_string(&probes)?, "probe\n");
        drop(checked);
        // A changed worker at the same path must not inherit the pinned
        // plan's capabilities or its module policy.
        let caps = root.join("count-worker.caps");
        let actual: serde_json::Value = serde_json::from_slice(
            &Command::new(target.worker.as_ref().unwrap())
                .arg("capabilities")
                .output()?
                .stdout,
        )?;
        let mut no_queries = actual.clone();
        no_queries["theoremQueries"] = 0.into();
        let mut new_policy = actual;
        new_policy["policy"] = true.into();
        new_policy["modulePolicyId"] = "different-policy".into();
        for changed in [no_queries, new_policy] {
            fs::write(&caps, serde_json::to_vec(&changed)?)?;
            for pin in [Some(&opened), None] {
                let result = match pin {
                    Some(pin) => four.verify_with_imports(pin, &target),
                    None => four.verify_module(&target),
                };
                assert!(matches!(
                    result,
                    Err(r) if r.outcome == Outcome::Incomplete
                        && r.reason.as_deref() == Some("worker capabilities changed during the session")
                ));
            }
        }
        fs::remove_file(caps)?;
        fs::write(&probes, "")?;
        // A target already in the pin forces ordinary resolution. Each request
        // must probe again, but falling back must not start a second probe.
        target.inputs = prepared(root, &["Lib.Mid"], &["Lib.Base", "Lib.Mid"])?.inputs;
        for count in 1..=2 {
            let module = four.verify_with_imports(&opened, &target).unwrap();
            assert_eq!(module.pinned_imports(), 0);
            assert_eq!(module.report().modules.last().unwrap().replay_count, 1);
            assert_eq!(fs::read_to_string(&probes)?, "probe\n".repeat(count));
        }
    }
    let archives = root.join("snapshots");
    let id = pin.publish_snapshot(&archives)?;
    assert_eq!(pin.publish_snapshot(&archives)?, id);
    let relocated = root.join("read-only-inputs");
    fs::rename(archives.join(&id), &relocated)?;
    leck::PinnedImports::validate_snapshot(&relocated, &id)?;
    assert!(
        session
            .open_readonly_imports(&relocated, &"0".repeat(64))
            .is_err()
    );
    let mut consumer = used.clone();
    consumer.artifact_dir = root.join("independent-store");
    let mut reader = Session::open(&consumer)?;
    reader.reuse_goal_environment(std::num::NonZeroUsize::MIN)?;
    let opened = reader.open_readonly_imports(&relocated, &id)?;
    for jobs in [1, 4] {
        let mut parallel = consumer.clone();
        parallel.jobs = jobs;
        let mut checked = reader.verify_with_imports(&opened, &parallel).unwrap();
        assert_eq!(checked.pinned_imports(), 2);
        let good = checked.prepare_goal("2 = 2")?;
        assert!(checked.prepare_goal("MissingInFoundation").is_err());
        assert_ne!(good.key(), wrong.key());
        let expected = checked.prepare_goal("True")?;
        let mismatch = checked.prepare_goal("False")?;
        assert_eq!(
            checked.theorem("Lib.answer").check(&expected).matches_goal,
            Some(true)
        );
        assert_eq!(
            checked.theorem("Lib.answer").check(&mismatch).matches_goal,
            Some(false)
        );
        assert_eq!(checked.report().modules.last().unwrap().replay_count, 1);
    }
    drop(opened);
    // Stop the worker before corrupting a snapshot it may still have mapped on Windows.
    drop(reader);
    let blob = fs::read_dir(relocated.join("objects"))?
        .next()
        .unwrap()?
        .path();
    let mut data = fs::read(&blob)?;
    data[0] ^= 1;
    fs::write(&blob, data)?;
    assert!(leck::PinnedImports::validate_snapshot(&relocated, &id).is_err());
    for (req, name, count) in [(&used, "Lib.answer", 2), (&both, "Lib.both", 3)] {
        let original = session
            .verify_module(req)
            .unwrap()
            .theorem(name)
            .check(&goal);
        let mut module = session.verify_with_imports(&pin, req).unwrap();
        assert_eq!(module.pinned_imports(), count);
        let fast = module.theorem(name).check(&goal);
        assert_eq!(original.axioms, fast.axioms);
        assert_eq!(original.ty, fast.ty);
        assert_eq!(fast.matches_goal, Some(true));
        let keys = |r: &leck::TheoremReport| {
            r.verification
                .modules
                .iter()
                .map(|m| (m.name.clone(), m.key.clone()))
                .collect::<Vec<_>>()
        };
        assert_eq!(keys(&original), keys(&fast));
        assert_eq!(
            fast.verification
                .modules
                .iter()
                .map(|m| m.replay_count)
                .sum::<usize>(),
            1
        );
        assert_eq!(module.theorem(name).check(&wrong).matches_goal, Some(false));
    }
    let new = prepared(
        root,
        &["Lib.Outside"],
        &["Lib.Base", "Lib.Mid", "Lib.Outside", "Lib.New"],
    )?;
    let mut outside = session.verify_with_imports(&pin, &new).unwrap();
    assert_eq!(outside.pinned_imports(), 0);
    assert_eq!(
        outside.theorem("Lib.outside").check(&goal).axioms,
        Some(vec![])
    );
    drop(outside);
    // The original files and shared certificates may disappear or be replaced after issuance.
    // A rotated worker must use the exact verified bytes owned by the handle.
    let key = pin
        .report()
        .modules
        .iter()
        .find(|m| m.name == "Lib.Base")
        .unwrap()
        .key
        .as_ref()
        .unwrap();
    let record: serde_json::Value = serde_json::from_slice(&fs::read(
        root.join("store/records").join(format!("{key}.leck")),
    )?)?;
    let shared = root
        .join("store/objects")
        .join(record["object"].as_str().unwrap());
    // Damage the same file without truncating a live worker's memory mapping.
    use std::io::Write;
    fs::File::options()
        .write(true)
        .open(&shared)?
        .write_all(b"damaged")?;
    fs::remove_file(root.join(".lake/build/lib/lean/Lib/Base.olean"))?;
    let mut restored = session.verify_with_imports(&pin, &used).unwrap();
    assert_eq!(restored.pinned_imports(), 2);
    assert_eq!(
        restored.theorem("Lib.answer").check(&goal).axioms.unwrap(),
        ["First"]
    );
    drop(restored);
    let mut shadow = used.clone();
    if let Inputs::PreparedModules(p) = &mut shadow.inputs {
        let mut binding = p.modules[0].clone();
        binding.name = "Init".into();
        p.modules.push(binding);
    }
    assert!(
        matches!(session.verify_with_imports(&pin,&shadow),Err(r) if r.outcome==Outcome::Incomplete)
    );
    let mut wrong_target = used.clone();
    if let Inputs::PreparedModules(p) = &mut wrong_target.inputs {
        p.modules
            .iter_mut()
            .find(|m| m.name == "Lib.Use")
            .unwrap()
            .sha256[0] = "0".repeat(64);
    }
    assert!(
        matches!(session.verify_with_imports(&pin,&wrong_target),Err(r) if r.outcome==Outcome::Incomplete)
    );
    let mut other_authority = used.clone();
    if let Inputs::PreparedModules(p) = &mut other_authority.inputs {
        p.baseline.identity = Some("a".repeat(64));
    }
    assert!(
        matches!(session.verify_with_imports(&pin,&other_authority),Err(r) if r.outcome==Outcome::Incomplete)
    );
    fs::write(
        root.join("Lib/Base.lean"),
        "axiom Second : True\ntheorem Lib.base : True := Second\n",
    )?;
    build()?;
    let changed = prepared(root, &["Lib.Use"], &["Lib.Use", "Lib.Mid", "Lib.Base"])?;
    let mut module = session.verify_with_imports(&pin, &changed).unwrap();
    assert_eq!(module.pinned_imports(), 0);
    assert_eq!(
        module.theorem("Lib.answer").check(&goal).axioms.unwrap(),
        ["Second"]
    );
    Ok(())
}

#[test]
#[ignore = "requires native Lean module parts and worker"]
fn pinned_views_preserve_split_visibility_and_ordered_proof_bindings() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"views\"\n[[lean_lib]]\nname=\"Split\"\nglobs=[\"Split.+\"]\n[[lean_lib]]\nname=\"Choice\"\nglobs=[\"Choice.+\"]\n",
    )?;
    fs::create_dir(root.join("Split"))?;
    fs::create_dir(root.join("Choice"))?;
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    for file in ["Base", "Public", "All"] {
        let path = Path::new("Split").join(file).with_extension("lean");
        fs::copy(fixtures.join("split").join(&path), root.join(path))?;
    }
    for (name, source) in [
        ("Left", "theorem sharedTheorem : True := True.intro\n"),
        (
            "Right",
            "axiom Alternative.assumption : True\ntheorem sharedTheorem : True := Alternative.assumption\n",
        ),
        (
            "Forward",
            "import Choice.Left\nimport Choice.Right\ntheorem forwardResult : True := sharedTheorem\n",
        ),
        (
            "Reverse",
            "import Choice.Right\nimport Choice.Left\ntheorem reverseResult : True := sharedTheorem\n",
        ),
    ] {
        fs::write(
            root.join("Choice").join(name).with_extension("lean"),
            source,
        )?;
    }
    let build = Command::new("lake")
        .args([
            "build",
            "+Split.Public:olean",
            "+Split.All:olean",
            "+Choice.Forward:olean",
            "+Choice.Reverse:olean",
        ])
        .current_dir(root)
        .output()?;
    ensure!(
        build.status.success(),
        "{}{}",
        String::from_utf8_lossy(&build.stderr),
        String::from_utf8_lossy(&build.stdout)
    );
    let roots = prepared(
        root,
        &["Split.Base", "Choice.Left", "Choice.Right"],
        &["Split.Base", "Choice.Right", "Choice.Left"],
    )?;
    let mut session = Session::open(&roots)?;
    let pin = session.pin_imports(&roots).unwrap();
    let goal = session.prepare_goal("True")?;
    // A conflicting or split import prefix still uses the target's own visibility and order.
    assert!(session.warm_imports(&pin, 1)? <= 3);
    for (name, theorem, axioms) in [
        (
            "Choice.Forward",
            "forwardResult",
            vec!["Alternative.assumption"],
        ),
        ("Choice.Reverse", "reverseResult", vec![]),
    ] {
        let req = prepared(root, &[name], &[name, "Choice.Left", "Choice.Right"])?;
        let mut m = session.verify_with_imports(&pin, &req).unwrap();
        assert_eq!(m.pinned_imports(), 2);
        let report = m.theorem(theorem).check(&goal);
        assert_eq!(report.matches_goal, Some(true));
        assert_eq!(report.axioms.unwrap(), axioms);
    }
    let public = prepared(root, &["Split.Public"], &["Split.Public", "Split.Base"])?;
    let expected = session
        .verify_module(&public)
        .unwrap()
        .theorem("Split.publicFact")
        .inspect();
    let mut module = session.verify_with_imports(&pin, &public).unwrap();
    assert_eq!(module.pinned_imports(), 1);
    let actual = module.theorem("Split.publicFact").inspect();
    assert_eq!(actual.verification.outcome, Outcome::Verified);
    assert_eq!(actual.axioms, expected.axioms);
    drop(module);
    let input = root.join(".lake/build/lib/lean/Split/All.olean");
    let changed = root.join("ordinary.olean");
    let edit = Command::new("lean")
        .arg("--run")
        .arg(fixtures.join("OrdinaryImport.lean"))
        .arg(input)
        .arg(&changed)
        .current_dir(root)
        .output()?;
    ensure!(
        edit.status.success(),
        "{}",
        String::from_utf8_lossy(&edit.stderr)
    );
    let mut rejected = prepared(root, &["Split.All"], &["Split.All", "Split.Base"])?;
    if let Inputs::PreparedModules(p) = &mut rejected.inputs {
        p.modules[0].path = changed.clone();
        p.modules[0].sha256.clear();
        for ext in ["", ".server", ".private"] {
            let mut part = changed.as_os_str().to_owned();
            part.push(ext);
            p.modules[0]
                .sha256
                .push(format!("{:x}", Sha256::digest(fs::read(part)?)));
        }
    }
    assert!(
        matches!(session.verify_with_imports(&pin,&rejected),Err(r) if r.outcome==Outcome::Rejected)
    );
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker"]
fn goal_command_issues_and_matches_by_goal_id() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let project = tmp.path();
    fs::write(
        project.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        project.join("lakefile.toml"),
        "name=\"goalid\"\n[[lean_lib]]\nname=\"Spec\"\n[[lean_lib]]\nname=\"Submission\"\n",
    )?;
    fs::write(
        project.join("Spec.lean"),
        "def ok (n : Nat) : Prop := n = 0\n",
    )?;
    fs::write(
        project.join("Submission.lean"),
        "import Spec\ntheorem Submission.answer : (let f := @id; ok 0 ∧ f True) := ⟨rfl, True.intro⟩\n",
    )?;
    let build = Command::new("lake")
        .args(["build", "+Submission:olean"])
        .current_dir(project)
        .output()?;
    ensure!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let store = project.join("store");
    let stmt = project.join("stmt.lean");
    fs::write(&stmt, "import Spec\n\nlet f := @id; ok 0 ∧ f True\n")?;
    let report = leck::check_goal(&leck::GoalCommandRequest {
        file: stmt,
        artifact_dir: store.clone(),
        goal_env_dir: None,
        toolchain_dir: Some(project.to_path_buf()),
        search_paths: vec![project.join(".lake/build/lib/lean")],
        base_search_paths: Vec::new(),
        baseline_modules: Vec::new(),
        baseline_identity: None,
        worker: None,
        limits: leck::GoalLimits::default(),
        fresh: false,
        use_goal_env: true,
    });
    assert_eq!(report.outcome, Outcome::Verified, "{:?}", report.reason);
    let goal_id = report.goal_id.expect("issued goal id");

    let req = request(project, &store);
    let matched = leck::query_theorem_with_goal_id(&req, "Submission.answer", &goal_id, None);
    assert_eq!(matched.outcome, Outcome::Verified, "{:?}", matched.reason);
    assert_eq!(matched.matches_goal, Some(true));
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker"]
fn nested_let_chain_matches_without_zeta_explosion() -> Result<()> {
    // A 24-deep doubling `let` chain expands to 2^24 (~16M) nodes if kernel `is_def_eq`
    // misses structural `Expr::eqv` (e.g. due to `Expr.letE.nondep` mismatch between
    // `axiom`-elaborated goals and `theorem`-elaborated submissions) and falls back to
    // zeta-reduction. Elaborating goals via `theorem` preserves identical `nondep` bits
    // so witness checking completes in milliseconds.
    let dir = tempfile::tempdir()?;
    let project = dir.path();
    fs::write(
        project.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        project.join("lakefile.toml"),
        "name=\"letchain\"\n[[lean_lib]]\nname=\"Submission\"\n",
    )?;
    let mut stmt = String::from("let p0 : Prop := True\n");
    for i in 1..=24 {
        stmt.push_str(&format!("let p{i} : Prop := p{} ∧ p{}\n", i - 1, i - 1));
    }
    stmt.push_str("p24 → True");
    fs::write(
        project.join("Submission.lean"),
        format!("theorem Submission.answer : ({stmt}) := fun _ => True.intro\n"),
    )?;
    let build = Command::new("lake")
        .args(["build", "+Submission:olean"])
        .current_dir(project)
        .output()?;
    ensure!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let store = project.join("store");
    let expected = project.join("expected.txt");
    fs::write(&expected, &stmt)?;
    let req = request(project, &store);
    let start = std::time::Instant::now();
    let matched = leck::query_theorem(&req, "Submission.answer", Some(&expected));
    let elapsed = start.elapsed();
    assert_eq!(matched.outcome, Outcome::Verified, "{:?}", matched.reason);
    assert_eq!(matched.matches_goal, Some(true));
    assert!(
        elapsed.as_secs() < 30,
        "witness check took too long ({elapsed:?}), likely zeta-expanding nested lets"
    );
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker"]
fn cached_proofs_are_independent_of_unimported_foundation_declarations() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"overlap\"\n[[lean_lib]]\nname=\"Ambient\"\n[[lean_lib]]\nname=\"LocalProof\"\n[[lean_lib]]\nname=\"Entry\"\n",
    )?;
    // One identical theorem and one with the same statement but a different axiom.
    for (name, witness) in [("Ambient", "remoteFact"), ("LocalProof", "localFact")] {
        fs::write(
            root.join(format!("{name}.lean")),
            format!(
                "axiom {witness} : True\ntheorem shared : True := {witness}\n\
                 theorem identical : True := True.intro\n\
                 def {name}.goal : Prop := True ∧ True\n\
                 theorem {name}.both : True ∧ True := ⟨shared, identical⟩\n"
            ),
        )?;
    }
    fs::write(
        root.join("Entry.lean"),
        "import LocalProof\ntheorem Entry.result : True ∧ True := LocalProof.both\n",
    )?;
    let build = Command::new("lake")
        .args(["build", "+Ambient:olean", "+Entry:olean"])
        .current_dir(root)
        .output()?;
    ensure!(
        build.status.success(),
        "{}{}",
        String::from_utf8_lossy(&build.stderr),
        String::from_utf8_lossy(&build.stdout)
    );
    let lib = root.join(".lake/build/lib/lean");
    let baseline = Baseline {
        modules: vec!["Ambient".into()],
        identity: Some(format!(
            "{:x}",
            Sha256::digest(fs::read(lib.join("Ambient.olean"))?)
        )),
        search_path: vec![lib],
    };
    let mut producer = prepared(root, &["LocalProof"], &["LocalProof"])?;
    let mut consumer = prepared(root, &["Entry"], &["LocalProof", "Entry"])?;
    for req in [&mut producer, &mut consumer] {
        if let Inputs::PreparedModules(p) = &mut req.inputs {
            p.baseline = baseline.clone();
        }
    }
    for kernel in [leck::Kernel::Independent, leck::Kernel::Official] {
        for eager_writer in [true, false] {
            producer.artifact_dir = root.join(format!("{kernel:?}-{eager_writer}"));
            consumer.artifact_dir = producer.artifact_dir.clone();
            let open = |req, eager: bool| -> Result<Session> {
                let mut s = Session::open_with_kernel(req, SessionLimits::default(), kernel)?;
                if eager {
                    s.reuse_goal_environment(std::num::NonZeroUsize::MIN)?;
                }
                Ok(s)
            };
            let mut writer = open(&producer, eager_writer)?;
            let key = writer.verify_module(&producer).unwrap().report().modules[0]
                .key
                .clone();
            drop(writer);
            let mut reader = open(&consumer, !eager_writer)?;
            // The statement may still refer to a foundation alias outside Entry's imports.
            let goal = reader.prepare_goal("Ambient.goal")?;
            let mut checked = reader.verify_module(&consumer).unwrap();
            let dep = &checked.report().modules[0];
            assert_eq!(dep.key, key);
            assert_eq!(dep.state, leck::State::Reused);
            assert_eq!(dep.replay_count, 0);
            let result = checked.theorem("Entry.result").check(&goal);
            assert_eq!(result.code, "matched", "{:?}", result.reason);
            assert_eq!(result.axioms.unwrap(), ["localFact"]);
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires the pinned native worker"]
fn lazy_foundation_skips_unused_modules_and_preserves_keys_and_goal_matching() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    fs::write(
        root.join("lean-toolchain"),
        include_str!("../lean-toolchain"),
    )?;
    fs::write(
        root.join("lakefile.toml"),
        "name=\"lazyf\"\n[[lean_lib]]\nname=\"Leaf\"\n[[lean_lib]]\nname=\"UsedFoundation\"\n[[lean_lib]]\nname=\"UnusedFoundation\"\n[[lean_lib]]\nname=\"Submission\"\n",
    )?;
    // A distinct transitive package root first encountered inside UsedFoundation.olean.
    fs::write(root.join("Leaf.lean"), "def Leaf.value : Nat := 1\n")?;
    fs::write(
        root.join("UsedFoundation.lean"),
        "import Leaf\ndef UsedVal : Nat := Leaf.value\n",
    )?;
    fs::write(
        root.join("UnusedFoundation.lean"),
        "def UnusedAlias : Prop := True\naxiom UnusedOpaque : Prop\ntheorem shared : True := True.intro\n",
    )?;
    fs::write(
        root.join("Submission.lean"),
        "import UsedFoundation\ntheorem shared : True := True.intro\ntheorem Submission.answer : True := by\n  let _ := UsedVal\n  exact shared\n",
    )?;
    let build = Command::new("lake")
        .args([
            "build",
            "+UsedFoundation:olean",
            "+UnusedFoundation:olean",
            "+Submission:olean",
        ])
        .current_dir(root)
        .output()?;
    ensure!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let lib = root.join(".lake/build/lib/lean");
    let mut hasher = Sha256::new();
    hasher.update(fs::read(lib.join("Leaf.olean"))?);
    hasher.update(fs::read(lib.join("UsedFoundation.olean"))?);
    hasher.update(fs::read(lib.join("UnusedFoundation.olean"))?);
    let identity = format!("{:x}", hasher.finalize());

    let mut req = prepared(root, &["Submission"], &["Submission"])?;
    if let Inputs::PreparedModules(p) = &mut req.inputs {
        p.baseline = Baseline {
            modules: vec!["UsedFoundation".into(), "UnusedFoundation".into()],
            identity: Some(identity),
            search_path: vec![lib.clone()],
        };
    }

    // 1. Lazy verification and eager (reuse_goal_environment) verification must produce identical cache keys.
    let lazy_report = leck::verify(&req);
    assert_eq!(
        lazy_report.outcome,
        Outcome::Verified,
        "{:?}",
        lazy_report.reason
    );
    let lazy_key = lazy_report.modules[0].key.clone().expect("module key");

    let mut eager_req = req.clone();
    eager_req.artifact_dir = root.join("eager-store");
    let mut eager_session = Session::open(&eager_req)?;
    eager_session.reuse_goal_environment(std::num::NonZeroUsize::new(1).unwrap())?;
    let eager_mod = eager_session
        .verify_module(&eager_req)
        .expect("eager verify");
    assert_eq!(
        eager_mod.report().modules[0].key.as_deref(),
        Some(lazy_key.as_str())
    );
    drop(eager_mod);

    // 2. Lazy session matching a goal referencing an unimported foundation module:
    //    - unfolding UnusedAlias := True still matches,
    //    - incompatible UnusedOpaque returns goal_mismatch (Rejected), NOT kernel_error (Incomplete).
    let mut lazy_session = Session::open(&req)?;
    let alias_goal = lazy_session.prepare_goal("UnusedAlias")?;
    let opaque_goal = lazy_session.prepare_goal("UnusedOpaque")?;
    let mut checked = lazy_session
        .verify_module(&req)
        .expect("lazy session verify");
    let mut thm = checked.theorem("Submission.answer");
    let matched = thm.check(&alias_goal);
    assert_eq!(matched.outcome, Outcome::Verified, "{:?}", matched.reason);
    assert_eq!(matched.code, "matched");
    let mismatched = thm.check(&opaque_goal);
    assert_eq!(
        mismatched.outcome,
        Outcome::Rejected,
        "{:?}",
        mismatched.reason
    );
    assert_eq!(mismatched.code, "goal_mismatch");
    assert_eq!(mismatched.matches_goal, Some(false));
    drop(checked);

    // 3. Verify directly against `leck-worker serve` with `lazyFoundation: true` that
    //    UnusedFoundation.olean is NEVER opened during replay after `ready`.
    let worker_bin = std::env::var_os("LECK_WORKER")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| root.join("missing"));
    let sysroot = String::from_utf8(
        Command::new("lean")
            .arg("--print-prefix")
            .current_dir(root)
            .output()?
            .stdout,
    )?
    .trim()
    .to_owned();
    let unused_olean = lib.join("UnusedFoundation.olean");
    let hidden_olean = lib.join("UnusedFoundation.olean.hidden");
    let sub_olean = lib.join("Submission.olean");
    let out_obj = root.join("lazy-out.obj");
    let mut worker_cmd = Command::new(&worker_bin);
    worker_cmd
        .arg("serve")
        .env_remove("LEAN_PATH")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped());
    #[cfg(windows)]
    {
        let mut paths = vec![std::path::PathBuf::from(&sysroot).join("bin")];
        if let Some(existing) = std::env::var_os("PATH") {
            paths.extend(std::env::split_paths(&existing));
        }
        worker_cmd.env("PATH", std::env::join_paths(paths)?);
    }
    let mut child = worker_cmd.spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = std::io::BufReader::new(child.stdout.take().unwrap());
    use std::io::{BufRead, Write};
    let send = |stdin: &mut std::process::ChildStdin,
                stdout: &mut std::io::BufReader<std::process::ChildStdout>,
                msg: serde_json::Value|
     -> Result<serde_json::Value> {
        writeln!(stdin, "{msg}")?;
        stdin.flush()?;
        let mut line = String::new();
        loop {
            line.clear();
            stdout.read_line(&mut line)?;
            let v: serde_json::Value = serde_json::from_str(&line)?;
            if v["state"] == "running" {
                continue;
            }
            return Ok(v);
        }
    };
    let ready = send(
        &mut stdin,
        &mut stdout,
        serde_json::json!({
            "sysroot": sysroot,
            "basePath": [lib],
            "foundation": ["UsedFoundation", "UnusedFoundation"],
            "lazyFoundation": true
        }),
    )?;
    assert_eq!(ready["state"], "ready", "{ready}");
    let mut hdr_cmd = Command::new(&worker_bin);
    hdr_cmd
        .arg("target-header")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped());
    #[cfg(windows)]
    {
        let mut paths = vec![std::path::PathBuf::from(&sysroot).join("bin")];
        if let Some(existing) = std::env::var_os("PATH") {
            paths.extend(std::env::split_paths(&existing));
        }
        hdr_cmd.env("PATH", std::env::join_paths(paths)?);
    }
    let mut hdr_child = hdr_cmd.spawn()?;
    {
        let mut h_in = hdr_child.stdin.take().unwrap();
        writeln!(h_in, "{}", serde_json::json!([sub_olean]))?;
    }
    let hdr_out = hdr_child.wait_with_output()?;
    ensure!(hdr_out.status.success());
    let actual_imports: serde_json::Value = serde_json::from_slice(&hdr_out.stdout)?;
    // Hide UnusedFoundation.olean AFTER startup handshake; replaying Submission must still succeed
    // because lazyFoundation only loads req.external (["UsedFoundation", "Init"]).
    fs::rename(&unused_olean, &hidden_olean)?;
    let reply = send(
        &mut stdin,
        &mut stdout,
        serde_json::json!({
            "name": "Submission",
            "parts": [sub_olean],
            "imports": actual_imports,
            "external": ["Init", "UsedFoundation"],
            "deps": [],
            "threads": 1,
            "output": out_obj,
            "target": true,
            "retain": false
        }),
    )?;
    fs::rename(&hidden_olean, &unused_olean)?;
    assert_eq!(reply["state"], "replayed", "{reply}");
    // Expanding this same worker's imports frees the old basis. A stale package
    // name in Lean's path cache would crash the next lookup before any replay.
    let warmed = send(
        &mut stdin,
        &mut stdout,
        serde_json::json!({
            "warmImports": {"external": ["Init", "UnusedFoundation"], "deps": []}
        }),
    )?;
    assert_eq!(warmed["state"], "warmed", "{warmed}");
    // The wider basis now contains `shared`. Each replay needs the narrower
    // import view. Exercise both retained and ephemeral targets, including
    // their cached delta, without restarting the worker.
    let warm = serde_json::json!({
        "warmImports": {"external": ["Init", "UnusedFoundation"], "deps": []}
    });
    for retain in [true, false, true] {
        let replay = send(
            &mut stdin,
            &mut stdout,
            serde_json::json!({
                "name": "Submission", "parts": [sub_olean], "imports": actual_imports,
                "external": ["Init", "UsedFoundation"], "deps": [], "threads": 1,
                "target": true, "retain": retain, "cached": out_obj, "output": out_obj
            }),
        )?;
        assert_eq!(replay["state"], "reused", "{replay}");
        let reply = send(&mut stdin, &mut stdout, warm.clone())?;
        assert_eq!(reply["state"], "warmed", "{reply}");
        // A warmup retires the target. Check ownership directly where Linux
        // exposes the file mappings, without a machine-specific RSS limit.
        #[cfg(target_os = "linux")]
        if let Ok(maps) = fs::read_to_string(format!("/proc/{}/maps", child.id())) {
            for file in [&sub_olean, &out_obj] {
                assert!(
                    !maps.contains(file.to_string_lossy().as_ref()),
                    "retained {file:?}"
                );
            }
        }
    }
    drop(stdin);
    assert!(child.wait()?.success());
    Ok(())
}
