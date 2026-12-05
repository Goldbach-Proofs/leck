use crate::model::{Baseline, Span};
use crate::prepare::Node;
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub(crate) fn output(cmd: &mut Command, input: Option<&[u8]>) -> Result<Vec<u8>> {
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
fn checked(result: std::process::Output) -> Result<Vec<u8>> {
    if !result.status.success() {
        let err = String::from_utf8_lossy(&result.stderr);
        let out = String::from_utf8_lossy(&result.stdout);
        bail!("{}: {} {}", result.status, err.trim(), out.trim());
    }
    Ok(result.stdout)
}

pub(crate) const LEAN_COMMIT: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";

#[derive(Deserialize)]
pub(crate) struct Capabilities {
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
}

pub(crate) fn worker_path(explicit: Option<&Path>) -> Result<(PathBuf, Capabilities)> {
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
    let actual: Capabilities =
        serde_json::from_slice(&output(Command::new(&path).arg("capabilities"), None)?)?;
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

#[derive(Serialize)]
pub(crate) struct Dependency {
    pub key: String,
    pub name: String,
    pub object: PathBuf,
    pub parts: Vec<PathBuf>,
}

pub(crate) struct Worker {
    child: Child,
    input: ChildStdin,
    reader: BufReader<ChildStdout>,
    pub retained_external: Option<Vec<String>>,
    pub pinned_imports: bool,
}
impl Worker {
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
    pub fn start(path: &Path, sysroot: &Path, baseline: &Baseline, threads: usize) -> Result<Self> {
        let mut command = Command::new(path);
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
            child,
            input,
            reader,
            retained_external: None,
            pinned_imports: false,
        };
        let reply = worker.request(&json!({"sysroot":sysroot,"basePath":baseline.search_path,"foundation":baseline.modules}))?;
        ensure!(
            reply.state == "ready" && reply.githash.as_deref() == Some(LEAN_COMMIT),
            "worker handshake failed: {}",
            reply
                .reason
                .as_deref()
                .unwrap_or("unexpected protocol response")
        );
        worker.pinned_imports =
            reply.fields.get("pinnedImports").and_then(Value::as_u64) == Some(1);
        Ok(worker)
    }

    pub(crate) fn request(&mut self, request: &impl Serialize) -> Result<Reply> {
        serde_json::to_writer(&mut self.input, request)?;
        self.input.write_all(b"\n")?;
        self.input.flush()?;
        let mut replay_count = 0;
        loop {
            let mut line = String::new();
            if self.reader.read_line(&mut line)? == 0 {
                let reason = format!(
                    "kernel worker exited without a result ({:?})",
                    self.child.wait()?
                );
                return Ok(Reply {
                    state: "incomplete".into(),
                    reason: Some(reason),
                    replay_count,
                    spans: Vec::new(),
                    policy: Value::Null,
                    fields: Default::default(),
                    githash: None,
                });
            }
            let mut reply: Reply =
                serde_json::from_str(&line).context("invalid kernel worker reply")?;
            if reply.state == "running" {
                replay_count += 1;
                continue;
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
