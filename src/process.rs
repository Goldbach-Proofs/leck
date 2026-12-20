use crate::Kernel;
use crate::model::{Baseline, Span};
mod frame;
use crate::prepare::Node;
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub(crate) fn output(cmd: &mut Command, input: Option<&[u8]>) -> Result<Vec<u8>> {
    output_with_sysroot(cmd, None, input)
}

pub(crate) fn output_with_sysroot(
    cmd: &mut Command,
    sysroot: Option<&Path>,
    input: Option<&[u8]>,
) -> Result<Vec<u8>> {
    inject_lean_dll_path(cmd, sysroot);
    let mut child = cmd
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("starting {}", cmd.get_program().to_string_lossy()))?;
    if let Some(input) = input {
        let mut writer = child.stdin.take().context("missing process stdin")?;
        // Read output concurrently with writing large prepared input maps.
        return std::thread::scope(|s| {
            let writer = s.spawn(move || -> std::io::Result<()> {
                writer.write_all(input)?;
                writer.write_all(b"\n")
            });
            let result = child.wait_with_output()?;
            let wrote = writer
                .join()
                .map_err(|_| anyhow::anyhow!("input writer panicked"))?;
            let bytes = checked(result)?;
            wrote?;
            Ok(bytes)
        });
    }
    checked(child.wait_with_output()?)
}

/// Resolve and validate the pinned Lean toolchain sysroot.
/// Accepts either a direct Lean sysroot prefix (`<dir>/bin/lean`) or a project directory
/// whose Elan/PATH `lean` selects the toolchain.
pub(crate) fn resolve_sysroot(toolchain_dir: Option<&Path>) -> Result<PathBuf> {
    let lean_exe = format!("lean{}", std::env::consts::EXE_SUFFIX);
    let sysroot = if let Some(dir) = toolchain_dir {
        if dir.join("bin").join(&lean_exe).is_file() {
            dir.canonicalize()
                .with_context(|| format!("resolving toolchain sysroot {}", dir.display()))?
        } else {
            let mut cmd = Command::new("lean");
            cmd.current_dir(dir).arg("--print-prefix");
            PathBuf::from(std::str::from_utf8(&output(&mut cmd, None)?)?.trim())
        }
    } else {
        let mut cmd = Command::new("lean");
        cmd.arg("--print-prefix");
        PathBuf::from(std::str::from_utf8(&output(&mut cmd, None)?)?.trim())
    };
    let lean_bin = sysroot.join("bin").join(&lean_exe);
    let githash = output_with_sysroot(
        Command::new(&lean_bin).arg("--githash"),
        Some(&sysroot),
        None,
    )?;
    ensure!(
        std::str::from_utf8(&githash)?.trim() == LEAN_COMMIT,
        "incompatible Lean toolchain at {} (expected {LEAN_COMMIT})",
        sysroot.display()
    );
    Ok(sysroot)
}
fn checked(result: std::process::Output) -> Result<Vec<u8>> {
    if !result.status.success() {
        let err = String::from_utf8_lossy(&result.stderr);
        let out = String::from_utf8_lossy(&result.stdout);
        bail!("{}: {} {}", result.status, err.trim(), out.trim());
    }
    Ok(result.stdout)
}

pub(crate) const LEAN_COMMIT: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";

#[cfg(windows)]
fn lean_dll_dir(sysroot: Option<&Path>) -> Option<PathBuf> {
    if let Some(root) = sysroot {
        let bin = root.join("bin");
        if bin.is_dir() {
            return Some(bin);
        }
    }
    static CACHED: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    CACHED
        .get_or_init(|| {
            let out = Command::new("lean").arg("--print-prefix").output().ok()?;
            if !out.status.success() {
                return None;
            }
            let prefix = String::from_utf8_lossy(&out.stdout).trim().to_owned();
            if prefix.is_empty() {
                return None;
            }
            let bin = PathBuf::from(prefix).join("bin");
            bin.is_dir().then_some(bin)
        })
        .clone()
}

#[cfg(windows)]
fn inject_lean_dll_path(cmd: &mut Command, sysroot: Option<&Path>) {
    if let Some(bin) = lean_dll_dir(sysroot) {
        let mut paths = vec![bin];
        if let Some(existing) = std::env::var_os("PATH") {
            paths.extend(std::env::split_paths(&existing));
        }
        if let Ok(joined) = std::env::join_paths(paths) {
            cmd.env("PATH", joined);
        }
    }
}

#[cfg(not(windows))]
fn inject_lean_dll_path(_cmd: &mut Command, _sysroot: Option<&Path>) {}

#[derive(Deserialize, PartialEq, Eq)]
pub(crate) struct Capabilities {
    #[serde(default, rename = "independentKernel")]
    pub independent_kernel: u32,
    protocol: u32,
    githash: String,
    pub policy: bool,
    #[serde(default, rename = "modulePolicyId")]
    pub module_policy_id: Option<String>,
    #[serde(default, rename = "theoremQueries")]
    pub queries: u32,
    #[serde(default, rename = "goalPolicyId")]
    pub goal_policy_id: Option<String>,
    #[serde(default, rename = "theoremInspectorId")]
    pub theorem_inspector_id: Option<String>,
    #[serde(default, rename = "goalPolicy")]
    goal_policy: bool,
    #[serde(default, rename = "pinnedImports")]
    pub pinned: u32,
    #[serde(default, rename = "foundationGoals")]
    pub foundation_goals: u32,
    #[serde(default, rename = "goalApplications")]
    pub goal_applications: u32,
    #[serde(default, rename = "goalLimits")]
    pub goal_limits: u32,
    #[serde(default, rename = "goalCommand")]
    pub goal_command: u32,
    #[serde(default, rename = "goalEnvSnapshot")]
    pub goal_env_snapshot: u32,
}

pub(crate) fn worker_path(explicit: Option<&Path>) -> Result<(PathBuf, Capabilities)> {
    worker_path_with_sysroot(explicit, None)
}

pub(crate) fn worker_path_with_sysroot(
    explicit: Option<&Path>,
    sysroot: Option<&Path>,
) -> Result<(PathBuf, Capabilities)> {
    let path = if let Some(p) = explicit {
        p.to_owned()
    } else if let Some(p) = std::env::var_os("LECK_WORKER") {
        p.into()
    } else {
        std::env::current_exe()?
            .with_file_name(format!("leck-worker{}", std::env::consts::EXE_SUFFIX))
    };
    let path = path
        .canonicalize()
        .with_context(|| format!("cannot locate trusted worker {}", path.display()))?;
    let mut cap_cmd = Command::new(&path);
    cap_cmd.arg("capabilities");
    let actual: Capabilities =
        serde_json::from_slice(&output_with_sysroot(&mut cap_cmd, sysroot, None)?)?;
    ensure!(
        actual.protocol == 1 && actual.githash == LEAN_COMMIT,
        "worker protocol or toolchain does not match Leck"
    );
    if actual.queries == 2 {
        let named = |id: &Option<String>| id.as_ref().is_some_and(|s| !s.trim().is_empty());
        ensure!(
            actual.goal_policy == named(&actual.goal_policy_id)
                && actual.policy == named(&actual.module_policy_id)
                && actual
                    .theorem_inspector_id
                    .as_ref()
                    .is_none_or(|s| !s.trim().is_empty()),
            "worker capabilities disagree with named policies"
        );
    }
    Ok((path, actual))
}

#[derive(Deserialize)]
pub(crate) struct Reply {
    pub state: String,
    #[serde(skip)]
    pub replay_count: usize,
    // Only the coordinator's local Rust checker can authorize a retry.
    #[serde(skip)]
    pub replay_limit: bool,
    #[serde(default)]
    pub reason: Option<String>,
    #[serde(default)]
    pub spans: Vec<Span>,
    #[serde(default)]
    pub policy: Value,
    #[serde(flatten)]
    pub fields: std::collections::BTreeMap<String, Value>,
    #[serde(default)]
    githash: Option<String>,
}

impl Reply {
    pub(crate) fn incomplete(reason: String, replay_count: usize) -> Self {
        Self {
            state: "incomplete".into(),
            reason: Some(reason),
            replay_count,
            replay_limit: false,
            spans: Vec::new(),
            policy: Value::Null,
            fields: Default::default(),
            githash: None,
        }
    }
}

#[derive(Serialize)]
pub(crate) struct Dependency {
    pub key: String,
    pub name: String,
    pub object: PathBuf,
    pub parts: Vec<PathBuf>,
}

fn write_request(input: &mut BufWriter<impl Write>, request: &impl Serialize) -> Result<()> {
    serde_json::to_writer(&mut *input, request)?;
    input.write_all(b"\n")?;
    // The worker waits for the whole line before it can send a reply or a replay frame.
    input.flush()?;
    Ok(())
}

pub(crate) struct Worker {
    kernel: Kernel,
    threads: usize,
    child: Child,
    input: BufWriter<ChildStdin>,
    reader: BufReader<ChildStdout>,
    pub retained_external: Option<Vec<String>>,
    pub pinned_imports: bool,
}
impl Worker {
    pub(crate) fn kernel(&self) -> Kernel {
        self.kernel
    }
    pub fn resident_bytes(&self) -> Option<u64> {
        #[cfg(target_os = "linux")]
        {
            let status =
                std::fs::read_to_string(format!("/proc/{}/status", self.child.id())).ok()?;
            let line = status.lines().find_map(|s| s.strip_prefix("VmRSS:"))?;
            line.split_whitespace()
                .next()?
                .parse::<u64>()
                .ok()?
                .checked_mul(1024)
        }
        #[cfg(not(target_os = "linux"))]
        {
            None
        }
    }
    pub fn start(
        path: &Path,
        sysroot: &Path,
        baseline: &Baseline,
        threads: usize,
        kernel: Kernel,
        lazy_foundation: bool,
    ) -> Result<Self> {
        let kernel = kernel.primary();
        let mut command = Command::new(path);
        inject_lean_dll_path(&mut command, Some(sysroot));
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::process::CommandExt;
            let parent = std::process::id();
            // A worker can be deep inside kernel replay when the coordinator is killed.
            // These syscalls run in the forked child before exec, without allocation.
            unsafe {
                command.pre_exec(move || {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if libc::getppid() as u32 != parent {
                        libc::_exit(2);
                    }
                    Ok(())
                });
            }
        }
        let mut child = command
            .arg("serve")
            .env("LEAN_NUM_THREADS", threads.to_string())
            .env_remove("LEAN_PATH")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()?;
        let input = child.stdin.take().context("worker input unavailable")?;
        let reader = BufReader::new(child.stdout.take().context("worker output unavailable")?);
        let mut worker = Self {
            kernel,
            threads,
            child,
            input: BufWriter::new(input),
            reader,
            retained_external: None,
            pinned_imports: false,
        };
        let mut config = json!({"sysroot":sysroot,"basePath":baseline.search_path,"foundation":baseline.modules,
            "independent":kernel == Kernel::Independent});
        if kernel == Kernel::Independent {
            config["literalPull"] = Value::Bool(true);
        }
        if lazy_foundation {
            config["lazyFoundation"] = Value::Bool(true);
        }
        let reply = worker.request(&config)?;
        ensure!(
            reply.state == "ready" && reply.githash.as_deref() == Some(LEAN_COMMIT),
            "worker handshake failed: {}",
            reply
                .reason
                .as_deref()
                .unwrap_or("unexpected protocol response")
        );
        if kernel == Kernel::Independent {
            ensure!(
                reply
                    .fields
                    .get("independentKernel")
                    .and_then(Value::as_u64)
                    == Some(1),
                "worker did not enable independent replay"
            );
        }
        worker.pinned_imports =
            reply.fields.get("pinnedImports").and_then(Value::as_u64) == Some(1);
        Ok(worker)
    }

    pub(crate) fn request(&mut self, request: &impl Serialize) -> Result<Reply> {
        write_request(&mut self.input, request)?;
        let mut replay_count = 0;
        let mut accepted = 0;
        let mut last_spans = Vec::new();
        let mut cancelled = false;
        let mut failure = None;
        loop {
            let mut line = String::new();
            if self.reader.read_line(&mut line)? == 0 {
                let reason = format!(
                    "kernel worker exited without a result ({:?})",
                    self.child.wait()?
                );
                return Ok(Reply::incomplete(reason, replay_count));
            }
            let mut reply: Reply =
                serde_json::from_str(&line).context("invalid kernel worker reply")?;
            if reply.state == "running" {
                replay_count += 1;
                continue;
            }
            if reply.state == "kernel" {
                ensure!(
                    self.kernel == Kernel::Independent
                        && !cancelled
                        && failure.is_none()
                        && accepted + 1 == replay_count,
                    "unexpected replay frame"
                );
                match frame::replay(&mut self.reader, &mut self.input, &reply, self.threads)? {
                    frame::Receipt::Accepted(spans) => {
                        accepted += 1;
                        last_spans = spans;
                    }
                    frame::Receipt::Cancelled => cancelled = true,
                    frame::Receipt::Failed(error) => failure = Some(error),
                }
                continue;
            }
            if self.kernel == Kernel::Independent {
                if let Some(error) = failure {
                    reply.replay_limit = error.is_replay_limit() && reply.state == "incomplete";
                    reply.state = if error.kind() == leck_kernel::ErrorKind::Invalid {
                        "rejected"
                    } else {
                        "incomplete"
                    }
                    .to_owned();
                    reply.reason = Some(error.to_string());
                } else if cancelled {
                    ensure!(
                        matches!(reply.state.as_str(), "rejected" | "incomplete"),
                        "worker accepted a cancelled replay"
                    );
                } else if matches!(reply.state.as_str(), "replayed" | "reused") {
                    ensure!(
                        accepted == replay_count && (reply.state == "reused" || accepted > 0),
                        "missing independent replay receipt"
                    );
                    if reply.state == "replayed" {
                        let timing = reply
                            .spans
                            .first()
                            .context("missing module replay interval")?;
                        let start = timing.start_ns;
                        ensure!(
                            last_spans.iter().map(|s| s.count).sum::<usize>() == timing.count,
                            "declaration count mismatch"
                        );
                        reply.spans = last_spans
                            .into_iter()
                            .map(|s| Span {
                                start_ns: start.saturating_add(s.start_ns),
                                stop_ns: start.saturating_add(s.stop_ns),
                                count: s.count,
                            })
                            .collect();
                    }
                }
            }
            reply.replay_count = replay_count;
            return Ok(reply);
        }
    }

    pub fn check(
        &mut self,
        node: &Node,
        deps: &[Dependency],
        threads: usize,
        target: bool,
        output: &CheckOutput<'_>,
    ) -> Result<Reply> {
        self.retained_external = None;
        let reply = self.request(
            &json!({"name":node.name,"parts":node.parts,"imports":node.imports,
            "external":node.external,"deps":deps,"threads":threads,"target":target,
            "output":output.path,"retain":output.retain,"cached":output.cached}),
        )?;
        if self.kernel == Kernel::Independent
            && matches!(reply.state.as_str(), "reused" | "replayed")
        {
            ensure!(
                (reply.state == "reused") == output.cached.is_some(),
                "unexpected kernel cache state"
            );
        }
        if output.retain && matches!(reply.state.as_str(), "reused" | "replayed") {
            self.retained_external = reply
                .fields
                .get("extraRoots")
                .map(|v| serde_json::from_value(v.clone()))
                .transpose()?;
        }
        Ok(reply)
    }
}
pub(crate) struct CheckOutput<'a> {
    pub path: &'a Path,
    pub retain: bool,
    pub cached: Option<PathBuf>,
}
impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io;

    #[test]
    fn worker_messages_cannot_authorize_a_retry() {
        let reply: Reply = serde_json::from_value(serde_json::json!({
            "state": "incomplete", "reason": "checker recursion depth",
            "replay_limit": true, "replay_count": 1,
        }))
        .unwrap();
        assert!(!reply.replay_limit);
        assert_eq!(reply.replay_count, 0);
        assert!(!Reply::incomplete("worker exited".into(), 1).replay_limit);
    }

    #[derive(Default)]
    struct Pipe {
        bytes: Vec<u8>,
        writes: usize,
        closed: bool,
    }

    impl Write for Pipe {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            if self.closed {
                return Err(io::ErrorKind::BrokenPipe.into());
            }
            self.writes += 1;
            self.bytes.write(buf)
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn worker_requests_are_batched_and_delivered_one_line_at_a_time() -> Result<()> {
        let mut input = BufWriter::with_capacity(128, Pipe::default());
        write_request(&mut input, &json!({"name": "A\nB"}))?;
        assert_eq!(input.get_ref().bytes, b"{\"name\":\"A\\nB\"}\n");
        assert_eq!(input.get_ref().writes, 1);

        let large = json!({"deps": vec![123; 1024]});
        write_request(&mut input, &large)?;
        let expected = format!("{{\"name\":\"A\\nB\"}}\n{large}\n");
        assert_eq!(input.get_ref().bytes, expected.as_bytes());
        // Thousands of tiny JSON fragments should take only a few dozen pipe writes.
        assert!(input.get_ref().writes < 128);

        input.get_mut().closed = true;
        let err = write_request(&mut input, &json!({})).unwrap_err();
        assert_eq!(
            err.downcast::<io::Error>()?.kind(),
            io::ErrorKind::BrokenPipe
        );
        Ok(())
    }
}
