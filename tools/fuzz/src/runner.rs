//! Persistent subprocess supervisors for the official Lean 4.36.0 oracle and isolated
//! `leck-kernel` fuzz workers, with per-case wall-clock timeouts and automatic respawn
//! on crash, hang, or panic, plus fast in-process self-differential checking.
use leck_kernel::{ErrorKind, Program, fuzz};
use serde::{Deserialize, Serialize};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread;
use std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CheckOutcome {
    Accepted {
        #[serde(default)]
        compute_calls: u64,
        #[serde(default)]
        compute_hits: u64,
        #[serde(default)]
        separated_calls: u64,
        #[serde(default)]
        separated_hits: u64,
        #[serde(default)]
        gc_collections: u64,
    },
    Rejected {
        #[serde(default)]
        stage: String,
        #[serde(default)]
        error: String,
    },
    Unsupported {
        #[serde(default)]
        error: String,
    },
    Timeout {
        timeout_ms: u64,
    },
    Crash {
        detail: String,
    },
}

impl CheckOutcome {
    pub fn is_accepted(&self) -> bool {
        matches!(self, Self::Accepted { .. })
    }
    pub fn is_crash_or_timeout(&self) -> bool {
        matches!(self, Self::Timeout { .. } | Self::Crash { .. })
    }
    pub fn short_label(&self) -> &'static str {
        match self {
            Self::Accepted { .. } => "accepted",
            Self::Rejected { .. } => "rejected",
            Self::Unsupported { .. } => "unsupported",
            Self::Timeout { .. } => "timeout",
            Self::Crash { .. } => "crash",
        }
    }
    pub fn error_text(&self) -> &str {
        match self {
            Self::Accepted { .. } => "",
            Self::Rejected { error, .. } | Self::Unsupported { error } => error,
            Self::Timeout { .. } => "timeout",
            Self::Crash { detail } => detail,
        }
    }
    /// True if `leck-kernel` rejected strictly due to its intentional pinned-prelude check.
    pub fn is_pinned_prelude_reject(&self) -> bool {
        matches!(self, Self::Rejected { error, .. } if error.contains("incompatible primitive"))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeckRunOptions {
    pub jobs: usize,
    pub disable_compute: bool,
    pub gc_threshold: Option<usize>,
    pub gc_byte_target: Option<usize>,
    pub force_large_heap_paths: bool,
}

impl Default for LeckRunOptions {
    fn default() -> Self {
        Self {
            jobs: 1,
            disable_compute: false,
            gc_threshold: None,
            gc_byte_target: None,
            force_large_heap_paths: false,
        }
    }
}

impl LeckRunOptions {
    pub fn to_fuzz_config(self) -> fuzz::Config {
        fuzz::Config {
            disable_compute: self.disable_compute,
            gc_threshold: self.gc_threshold,
            gc_byte_target: self.gc_byte_target,
            force_large_heap_paths: self.force_large_heap_paths,
        }
    }
}

/// Check NDJSON bytes directly in-process (catches Rust panics, no hard timeout kill).
pub fn check_leck_in_process(ndjson: &[u8], opts: LeckRunOptions) -> CheckOutcome {
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let prog = match Program::decode(ndjson, ndjson.len() as u64) {
            Ok(p) => p,
            Err(e) => return map_leck_error("decode", e),
        };
        match prog.check_with_fuzz(opts.jobs, opts.to_fuzz_config()) {
            Ok(stats) => CheckOutcome::Accepted {
                compute_calls: stats.compute_calls,
                compute_hits: stats.compute_hits,
                separated_calls: stats.separated_calls,
                separated_hits: stats.separated_hits,
                gc_collections: stats.gc_collections,
            },
            Err(e) => map_leck_error("check", e),
        }
    }));
    match result {
        Ok(outcome) => outcome,
        Err(payload) => {
            let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                (*s).to_string()
            } else if let Some(s) = payload.downcast_ref::<String>() {
                s.clone()
            } else {
                "non-string panic payload".to_string()
            };
            CheckOutcome::Crash {
                detail: format!("leck panic: {msg}"),
            }
        }
    }
}

fn map_leck_error(stage: &str, err: leck_kernel::Error) -> CheckOutcome {
    match err.kind() {
        ErrorKind::Invalid => CheckOutcome::Rejected {
            stage: stage.to_string(),
            error: err.to_string(),
        },
        ErrorKind::Unsupported => CheckOutcome::Unsupported {
            error: err.to_string(),
        },
        ErrorKind::Internal => CheckOutcome::Crash {
            detail: err.to_string(),
        },
    }
}

/// Persistent `--leck-worker` entrypoint executed inside the isolated worker child process.
/// Protocol:
///   PING\n -> {"status":"pong"}\n
///   QUIT\n -> exits 0
///   CHECK <len> <json_opts>\n<exact len bytes> -> JSON CheckOutcome line
pub fn run_leck_worker_loop() -> io::Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    let mut header = String::new();
    let mut buf = Vec::new();

    loop {
        header.clear();
        let n = reader.read_line(&mut header)?;
        if n == 0 {
            break;
        }
        let line = header.trim_end_matches(['\r', '\n']);
        if line.is_empty() {
            continue;
        }
        if line == "QUIT" {
            break;
        }
        if line == "PING" {
            writeln!(writer, r#"{{"status":"pong"}}"#)?;
            writer.flush()?;
            continue;
        }
        if let Some(rest) = line.strip_prefix("CHECK ") {
            let Some((len_str, opts_json)) = rest.split_once(' ') else {
                writeln!(
                    writer,
                    r#"{{"status":"crash","detail":"malformed CHECK header"}}"#
                )?;
                writer.flush()?;
                break;
            };
            let Ok(len) = len_str.parse::<usize>() else {
                writeln!(
                    writer,
                    r#"{{"status":"crash","detail":"invalid byte length"}}"#
                )?;
                writer.flush()?;
                break;
            };
            let opts: LeckRunOptions = match serde_json::from_str(opts_json) {
                Ok(o) => o,
                Err(e) => {
                    let resp = CheckOutcome::Crash {
                        detail: format!("invalid opts json: {e}"),
                    };
                    writeln!(writer, "{}", serde_json::to_string(&resp).unwrap())?;
                    writer.flush()?;
                    break;
                }
            };
            buf.resize(len, 0);
            reader.read_exact(&mut buf)?;
            let outcome = check_leck_in_process(&buf, opts);
            writeln!(writer, "{}", serde_json::to_string(&outcome).unwrap())?;
            writer.flush()?;
        } else {
            let resp = CheckOutcome::Crash {
                detail: format!("unknown worker command: {line}"),
            };
            writeln!(writer, "{}", serde_json::to_string(&resp).unwrap())?;
            writer.flush()?;
            break;
        }
    }
    Ok(())
}

struct LiveChild {
    child: Child,
    stdin: ChildStdin,
    lines_rx: Receiver<io::Result<Option<String>>>,
    handled_cases: u64,
}

impl LiveChild {
    fn spawn(exe: &Path, args: &[&str]) -> Result<Self, String> {
        let mut cmd = Command::new(exe);
        cmd.args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        let mut child = cmd
            .spawn()
            .map_err(|e| format!("failed to spawn {}: {e}", exe.display()))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "child stdin unavailable".to_string())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "child stdout unavailable".to_string())?;
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            let mut line = String::new();
            loop {
                line.clear();
                match reader.read_line(&mut line) {
                    Ok(0) => {
                        let _ = tx.send(Ok(None));
                        break;
                    }
                    Ok(_) => {
                        if tx.send(Ok(Some(line.clone()))).is_err() {
                            break;
                        }
                    }
                    Err(e) => {
                        let _ = tx.send(Err(e));
                        break;
                    }
                }
            }
        });
        Ok(Self {
            child,
            stdin,
            lines_rx: rx,
            handled_cases: 0,
        })
    }

    fn kill_and_reap(mut self) -> String {
        let _ = self.child.kill();
        match self.child.wait() {
            Ok(st) => format!("exit status {st}"),
            Err(e) => format!("wait error: {e}"),
        }
    }

    fn graceful_shutdown(mut self) {
        let _ = writeln!(self.stdin, "QUIT");
        let _ = self.stdin.flush();
        drop(self.stdin);
        let _ = self.child.wait();
    }
}

/// Persistent official Lean 4.36.0 oracle supervisor with per-case isolation,
/// hard wall-clock timeout, and automatic crash/hang respawn.
pub struct OfficialOracle {
    exe: PathBuf,
    timeout: Duration,
    recycle_every: u64,
    live: Option<LiveChild>,
    pub restarts: u64,
    pub total_cases: u64,
}

impl OfficialOracle {
    pub fn new(exe: PathBuf, timeout: Duration) -> Result<Self, String> {
        let mut oracle = Self {
            exe,
            timeout,
            recycle_every: 25_000,
            live: None,
            restarts: 0,
            total_cases: 0,
        };
        oracle.ensure_running()?;
        oracle.ping()?;
        Ok(oracle)
    }

    fn ensure_running(&mut self) -> Result<(), String> {
        if let Some(live) = &self.live
            && live.handled_cases >= self.recycle_every
            && let Some(old) = self.live.take()
        {
            old.graceful_shutdown();
        }
        if self.live.is_none() {
            let child = LiveChild::spawn(&self.exe, &[])?;
            self.live = Some(child);
        }
        Ok(())
    }

    pub fn ping(&mut self) -> Result<(), String> {
        self.ensure_running()?;
        let live = self.live.as_mut().unwrap();
        writeln!(live.stdin, "PING").map_err(|e| format!("oracle ping write: {e}"))?;
        live.stdin
            .flush()
            .map_err(|e| format!("oracle ping flush: {e}"))?;
        match live.lines_rx.recv_timeout(self.timeout) {
            Ok(Ok(Some(line))) if line.contains("pong") => Ok(()),
            other => {
                let status = self
                    .live
                    .take()
                    .map_or_else(String::new, |c| c.kill_and_reap());
                Err(format!("oracle ping failed ({other:?}; {status})"))
            }
        }
    }

    pub fn check(&mut self, ndjson: &[u8]) -> CheckOutcome {
        self.check_cmd("CASE", ndjson)
    }

    /// Re-check with Lean's `Level.normalize` applied after parsing (used strictly as a
    /// second-pass filter on `oracle=rejected, leck=accepted` to distinguish Lean 4.36.0's
    /// `LeanExport.Parse` missing `imax` normalization from genuine `leck-kernel` P0 bugs).
    pub fn check_normalized(&mut self, ndjson: &[u8]) -> CheckOutcome {
        self.check_cmd("CASE_NORM", ndjson)
    }

    fn check_cmd(&mut self, cmd: &str, ndjson: &[u8]) -> CheckOutcome {
        self.total_cases += 1;
        // Allow one transparent retry if the pipe broke right before sending a new case.
        for attempt in 0..2 {
            if let Err(e) = self.ensure_running() {
                return CheckOutcome::Crash {
                    detail: format!("oracle spawn failed: {e}"),
                };
            }
            let live = self.live.as_mut().unwrap();
            let write_res = (|| -> io::Result<()> {
                writeln!(live.stdin, "{cmd} {}", ndjson.len())?;
                live.stdin.write_all(ndjson)?;
                live.stdin.flush()
            })();
            if let Err(e) = write_res {
                let status = self
                    .live
                    .take()
                    .map_or_else(String::new, |c| c.kill_and_reap());
                self.restarts += 1;
                if attempt == 0 {
                    continue;
                }
                return CheckOutcome::Crash {
                    detail: format!("oracle write error: {e} ({status})"),
                };
            }
            match live.lines_rx.recv_timeout(self.timeout) {
                Ok(Ok(Some(line))) => {
                    live.handled_cases += 1;
                    return parse_oracle_line(&line);
                }
                Ok(Ok(None)) => {
                    let status = self
                        .live
                        .take()
                        .map_or_else(String::new, |c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Crash {
                        detail: format!("oracle exited unexpectedly ({status})"),
                    };
                }
                Ok(Err(e)) => {
                    let status = self
                        .live
                        .take()
                        .map_or_else(String::new, |c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Crash {
                        detail: format!("oracle read error: {e} ({status})"),
                    };
                }
                Err(RecvTimeoutError::Timeout) => {
                    let _ = self.live.take().map(|c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Timeout {
                        timeout_ms: self.timeout.as_millis() as u64,
                    };
                }
                Err(RecvTimeoutError::Disconnected) => {
                    let status = self
                        .live
                        .take()
                        .map_or_else(String::new, |c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Crash {
                        detail: format!("oracle reader disconnected ({status})"),
                    };
                }
            }
        }
        CheckOutcome::Crash {
            detail: "oracle retry exhausted".to_string(),
        }
    }
}

impl Drop for OfficialOracle {
    fn drop(&mut self) {
        if let Some(live) = self.live.take() {
            live.graceful_shutdown();
        }
    }
}

fn parse_oracle_line(line: &str) -> CheckOutcome {
    let Ok(v) = serde_json::from_str::<serde_json::Value>(line.trim()) else {
        return CheckOutcome::Crash {
            detail: format!("malformed oracle JSON: {}", line.trim()),
        };
    };
    match v.get("status").and_then(|s| s.as_str()) {
        Some("accepted") => CheckOutcome::Accepted {
            compute_calls: 0,
            compute_hits: 0,
            separated_calls: 0,
            separated_hits: 0,
            gc_collections: 0,
        },
        Some("rejected") => CheckOutcome::Rejected {
            stage: v
                .get("stage")
                .and_then(|s| s.as_str())
                .unwrap_or("replay")
                .to_string(),
            error: v
                .get("error")
                .and_then(|s| s.as_str())
                .unwrap_or("")
                .to_string(),
        },
        other => CheckOutcome::Crash {
            detail: format!("unexpected oracle status {other:?}: {}", line.trim()),
        },
    }
}

/// Persistent `leck-kernel` worker subprocess supervisor with hard timeout and auto-restart.
pub struct LeckWorker {
    exe: PathBuf,
    timeout: Duration,
    recycle_every: u64,
    live: Option<LiveChild>,
    pub restarts: u64,
}

impl LeckWorker {
    pub fn new(timeout: Duration) -> Result<Self, String> {
        let exe = std::env::current_exe()
            .map_err(|e| format!("cannot locate current executable for worker: {e}"))?;
        let mut w = Self {
            exe,
            timeout,
            recycle_every: 50_000,
            live: None,
            restarts: 0,
        };
        w.ensure_running()?;
        Ok(w)
    }

    fn ensure_running(&mut self) -> Result<(), String> {
        if let Some(live) = &self.live
            && live.handled_cases >= self.recycle_every
            && let Some(old) = self.live.take()
        {
            old.graceful_shutdown();
        }
        if self.live.is_none() {
            let child = LiveChild::spawn(&self.exe, &["--leck-worker"])?;
            self.live = Some(child);
        }
        Ok(())
    }

    pub fn check(&mut self, ndjson: &[u8], opts: LeckRunOptions) -> CheckOutcome {
        let opts_json = serde_json::to_string(&opts).unwrap();
        for attempt in 0..2 {
            if let Err(e) = self.ensure_running() {
                return CheckOutcome::Crash {
                    detail: format!("leck worker spawn failed: {e}"),
                };
            }
            let live = self.live.as_mut().unwrap();
            let write_res = (|| -> io::Result<()> {
                writeln!(live.stdin, "CHECK {} {}", ndjson.len(), opts_json)?;
                live.stdin.write_all(ndjson)?;
                live.stdin.flush()
            })();
            if let Err(e) = write_res {
                let status = self
                    .live
                    .take()
                    .map_or_else(String::new, |c| c.kill_and_reap());
                self.restarts += 1;
                if attempt == 0 {
                    continue;
                }
                return CheckOutcome::Crash {
                    detail: format!("leck worker write error: {e} ({status})"),
                };
            }
            match live.lines_rx.recv_timeout(self.timeout) {
                Ok(Ok(Some(line))) => {
                    live.handled_cases += 1;
                    match serde_json::from_str::<CheckOutcome>(line.trim()) {
                        Ok(o) => return o,
                        Err(e) => {
                            let status = self
                                .live
                                .take()
                                .map_or_else(String::new, |c| c.kill_and_reap());
                            self.restarts += 1;
                            return CheckOutcome::Crash {
                                detail: format!(
                                    "leck worker bad JSON ({e}; {status}): {}",
                                    line.trim()
                                ),
                            };
                        }
                    }
                }
                Ok(Ok(None)) => {
                    let status = self
                        .live
                        .take()
                        .map_or_else(String::new, |c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Crash {
                        detail: format!("leck worker exited unexpectedly ({status})"),
                    };
                }
                Ok(Err(e)) => {
                    let status = self
                        .live
                        .take()
                        .map_or_else(String::new, |c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Crash {
                        detail: format!("leck worker read error: {e} ({status})"),
                    };
                }
                Err(RecvTimeoutError::Timeout) => {
                    let _ = self.live.take().map(|c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Timeout {
                        timeout_ms: self.timeout.as_millis() as u64,
                    };
                }
                Err(RecvTimeoutError::Disconnected) => {
                    let status = self
                        .live
                        .take()
                        .map_or_else(String::new, |c| c.kill_and_reap());
                    self.restarts += 1;
                    return CheckOutcome::Crash {
                        detail: format!("leck worker disconnected ({status})"),
                    };
                }
            }
        }
        CheckOutcome::Crash {
            detail: "leck worker retry exhausted".to_string(),
        }
    }
}

impl Drop for LeckWorker {
    fn drop(&mut self) {
        if let Some(live) = self.live.take() {
            live.graceful_shutdown();
        }
    }
}
