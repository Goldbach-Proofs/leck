use serde::{Deserialize, Serialize};
use std::path::PathBuf;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Binding {
    pub name: String,
    pub path: PathBuf,
    /// Digests of the .olean and, for split modules, the server and private parts, in order.
    pub sha256: Vec<String>,
}

#[derive(Debug, Clone)]
pub enum Inputs {
    LakeProject {
        directory: PathBuf,
        target: Option<String>,
        no_build: bool,
    },
    PreparedModules(PreparedModules),
}

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PreparedModules {
    pub targets: Vec<String>,
    pub modules: Vec<Binding>,
    #[serde(default)]
    pub baseline: Baseline,
}

impl PreparedModules {
    /// Read a controller-owned manifest. Resolve artifact paths relative to that file.
    pub fn read(path: &std::path::Path) -> anyhow::Result<Self> {
        use anyhow::Context;
        let file =
            std::fs::File::open(path).with_context(|| format!("reading {}", path.display()))?;
        let mut input: Self = serde_json::from_reader(std::io::BufReader::new(file))?;
        let absolute = path.canonicalize()?;
        let directory = absolute
            .parent()
            .context("manifest has no parent directory")?;
        for binding in &mut input.modules {
            binding.path = directory.join(&binding.path);
        }
        for root in &mut input.baseline.search_path {
            *root = directory.join(&*root);
        }
        Ok(input)
    }
}

/// The host owns these immutable directories. Identity is its independently established
/// SHA-256 digest of the complete trusted foundation, including its transitive inputs.
#[derive(Default, Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Baseline {
    #[serde(default)]
    pub modules: Vec<String>,
    #[serde(default)]
    pub search_path: Vec<PathBuf>,
    #[serde(default)]
    pub identity: Option<String>,
}

#[derive(Clone, Debug)]
pub struct VerifyRequest {
    pub inputs: Inputs,
    pub artifact_dir: PathBuf,
    pub jobs: usize,
    pub threads_per_module: usize,
    pub target_replay: TargetReplay,
    pub output: Option<PathBuf>,
    /// An explicitly trusted worker, optionally built with a host policy.
    pub worker: Option<PathBuf>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetReplay {
    Reuse,
    Fresh,
}

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Outcome {
    Verified,
    Rejected,
    Incomplete,
}

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum State {
    Reused,
    Replayed,
    Rejected,
    Incomplete,
    Blocked,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Span {
    pub start_ns: u64,
    pub stop_ns: u64,
    pub count: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PolicyState {
    NotConfigured,
    NotRun,
    Passed,
    Rejected,
    Incomplete,
    /// A legacy module worker did not distinguish a kernel refusal from a policy refusal.
    Unknown,
}

#[derive(Clone, Debug, Serialize)]
pub struct PolicyResult {
    pub id: Option<String>,
    pub state: PolicyState,
}

/// Provenance of a module under the opt-in hybrid policy, including cache hits.
/// The kernel here checked this module. Dependencies have their own provenance.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kernel", rename_all = "lowercase")]
pub enum HybridReplay {
    Independent,
    Official { independent_reason: String },
}

#[derive(Clone, Debug, Serialize)]
pub struct ModuleReport {
    pub name: String,
    pub state: State,
    pub replay_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hybrid: Option<HybridReplay>,
    pub duration_ms: u64,
    /// Milliseconds waiting for this module's cache key, across lookup and publication.
    pub lock_wait_ms: u64,
    /// Monotonic offsets from the start of module scheduling, including cache and worker I/O.
    pub started_us: u64,
    pub finished_us: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub declarations: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub restore_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub read_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub replay_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub save_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub worker_rss_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub key: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub spans: Vec<Span>,
    #[serde(skip_serializing_if = "serde_json::Value::is_null")]
    pub policy: serde_json::Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub module_policy: Option<PolicyResult>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct Timings {
    pub build: u64,
    pub prepare: u64,
    pub verify: u64,
    pub total: u64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Report {
    /// Present when an opt-in mixed replay policy was used.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kernel: Option<crate::Kernel>,
    pub outcome: Outcome,
    pub targets: Vec<String>,
    pub modules: Vec<ModuleReport>,
    pub timings_ms: Timings,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

impl Outcome {
    pub fn exit_code(self) -> u8 {
        match self {
            Outcome::Verified => 0,
            Outcome::Rejected => 1,
            Outcome::Incomplete => 2,
        }
    }
}

impl Report {
    pub fn exit_code(&self) -> u8 {
        self.outcome.exit_code()
    }

    pub fn incomplete(message: impl Into<String>) -> Self {
        Self {
            kernel: None,
            outcome: Outcome::Incomplete,
            targets: Vec::new(),
            modules: Vec::new(),
            timings_ms: Timings::default(),
            reason: Some(message.into()),
        }
    }
}
