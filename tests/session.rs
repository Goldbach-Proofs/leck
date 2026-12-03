use anyhow::{Result, ensure};
use leck::{Inputs, Outcome, Session, SessionLimits, TargetReplay, VerifyRequest};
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
                "axiom Dependency.assumption : True\ntheorem Submission.answer : True := {proof}\n"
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
    drop(first);
    let reloaded = session.load_goal(&file)?;
    assert_eq!(goal.key, reloaded.key);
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
    assert_eq!(rebuilt.key, goal.key);
    assert_eq!(other.prepare_goal_fresh("True")?.key, goal.key);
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
        assert_eq!(interrupted.verification.outcome, Outcome::Incomplete);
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
