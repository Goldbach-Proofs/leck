use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

const BIN: &str = env!("CARGO_BIN_EXE_leck-kernel");
const VALID: &str = include_str!("../src/input/fixtures/pair-eta.ndjson");

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

fn temp_file(tag: &str, content: &str) -> PathBuf {
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "leck-kernel-cli-{}-{id}-{tag}.ndjson",
        std::process::id()
    ));
    fs::write(&path, content).unwrap();
    path
}

fn run(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().unwrap()
}

fn code(out: &Output) -> i32 {
    out.status.code().unwrap()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn help_and_valid_replay_return_zero() {
    for flag in ["--version", "-V"] {
        let out = run(&[flag]);
        assert_eq!(code(&out), 0);
        let expected = concat!("leck-kernel ", env!("CARGO_PKG_VERSION"), "\n");
        assert_eq!(out.stdout, expected.as_bytes());
    }
    for flag in ["--help", "-h"] {
        let out = run(&[flag]);
        assert_eq!(code(&out), 0);
        assert!(String::from_utf8_lossy(&out.stdout).contains("leck-kernel"));
    }

    let path = temp_file("valid", VALID);
    let p = path.to_str().unwrap();
    for jobs in ["1", "2", "4"] {
        let out = run(&["-j", jobs, p]);
        assert_eq!(code(&out), 0, "{}", stderr(&out));
    }
    let stats = run(&["--jobs", "2", "--stats", p]);
    assert_eq!(code(&stats), 0, "{}", stderr(&stats));
    let err = stderr(&stats);
    assert!(err.contains("decoded "), "{err}");
    assert!(err.contains("checked "), "{err}");
    let _ = fs::remove_file(path);
}

#[test]
fn invalid_input_returns_one_consistently_across_jobs() {
    let bad = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Quot"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}
"#;
    let path = temp_file("invalid", bad);
    let p = path.to_str().unwrap();
    for jobs in ["1", "2", "4"] {
        let out = run(&["-j", jobs, p]);
        assert_eq!(code(&out), 1, "{}", stderr(&out));
        let err = stderr(&out);
        assert!(err.starts_with("invalid:"), "{err}");
        assert!(err.contains("wrong Quot"), "{err}");
    }
    let _ = fs::remove_file(path);
}

#[test]
fn unsupported_inputs_and_bad_cli_arguments_return_two() {
    // Missing file argument.
    let out = run(&[]);
    assert_eq!(code(&out), 2);
    assert!(stderr(&out).contains("expected a Lean export file"));

    // Invalid job counts.
    for bad_j in ["0", "257", "abc"] {
        let out = run(&["-j", bad_j, "unused.ndjson"]);
        assert_eq!(code(&out), 2);
        assert!(stderr(&out).contains("expected 1 to 256 jobs"));
    }

    // Too many positional arguments.
    let out = run(&["a.ndjson", "b.ndjson"]);
    assert_eq!(code(&out), 2);
    assert!(stderr(&out).contains("too many arguments"));

    // Unsupported export version (3.2.0) vs invalid proof (exit 2 vs exit 1).
    let newer = temp_file("v320", "{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n");
    let out = run(&[newer.to_str().unwrap()]);
    assert_eq!(code(&out), 2, "{}", stderr(&out));
    assert!(stderr(&out).starts_with("incomplete:"));
    assert!(stderr(&out).contains("expected lean4export 3.1.0"));
    let _ = fs::remove_file(newer);

    // --parse-only returns exit 2 ("parsed only") without checking.
    let valid = temp_file("parse-only", VALID);
    let out = run(&["--parse-only", valid.to_str().unwrap()]);
    assert_eq!(code(&out), 2, "{}", stderr(&out));
    assert!(stderr(&out).contains("parsed only"));
    let _ = fs::remove_file(valid);
}

#[test]
fn missing_file_is_incomplete_and_empty_file_is_invalid() {
    let missing = std::env::temp_dir().join(format!(
        "leck-kernel-nonexistent-{}.ndjson",
        std::process::id()
    ));
    let _ = fs::remove_file(&missing);
    let out = run(&[missing.to_str().unwrap()]);
    assert_eq!(code(&out), 2, "{}", stderr(&out));
    assert!(stderr(&out).starts_with("incomplete: open input:"));

    let empty = temp_file("empty", "");
    let out = run(&[empty.to_str().unwrap()]);
    assert_eq!(code(&out), 1, "{}", stderr(&out));
    assert!(stderr(&out).starts_with("invalid: empty input"));
    let _ = fs::remove_file(empty);
}

#[test]
fn depth_limit_and_bad_configuration_are_incomplete() {
    let path = temp_file("depth", VALID);
    for (depth, status, reason) in [
        ("200000", 0, ""),
        ("1", 2, "checker recursion depth 1 reached"),
        ("0", 2, "positive integer"),
        ("-1", 2, "positive integer"),
        ("4294967296", 2, "positive integer"),
    ] {
        let out = Command::new(BIN)
            .env("LECK_KERNEL_MAX_REC_DEPTH", depth)
            .args(["-j", "1"])
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(code(&out), status, "{}", stderr(&out));
        if status != 0 {
            let msg = stderr(&out);
            assert!(msg.contains("LECK_KERNEL_MAX_REC_DEPTH"), "{msg}");
            assert!(msg.contains(reason), "{msg}");
        }
    }
    let _ = fs::remove_file(path);
}

#[test]
fn bigint_budget_is_optional_and_configuration_errors_are_not_rejections() {
    let path = temp_file("budget", VALID);
    for (value, expected) in [
        ("0", 0),
        ("8", 0),
        ("-1", 2),
        ("2GiB", 2),
        ("18446744073709551615", 2),
    ] {
        let out = Command::new(BIN)
            .env("LECK_KERNEL_BIGINT_MIB", value)
            .arg(&path)
            .output()
            .unwrap();
        assert_eq!(code(&out), expected, "{}", stderr(&out));
        if expected != 0 {
            assert!(stderr(&out).contains("LECK_KERNEL_BIGINT_MIB"))
        }
    }
    let _ = fs::remove_file(path);
}
