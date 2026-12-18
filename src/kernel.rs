//! The replay authority is chosen once by the host. It is never read from
//! submitted source code, compiled modules, a snapshot, or a worker's reply.
use anyhow::{Result, bail, ensure};

/// Kernel used to check local declarations. Lean still loads .olean files,
/// elaborates statements and runs user-selected policies in every mode.
#[derive(Default, Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Kernel {
    /// Lean's standard in-process checker in the pinned worker.
    #[default]
    Official,
    /// Experimental independent Rust replay. A failed check never falls back.
    Independent,
    /// Rust first. Retry only a checker depth limit, once, in an official worker.
    Hybrid,
}
impl Kernel {
    /// Opt in to the CLI convention. The other SDK entry points do not read
    /// this variable, so an inherited environment cannot change their authority.
    pub fn from_env() -> Result<Self> {
        match std::env::var("LECK_KERNEL") {
            Err(std::env::VarError::NotPresent) => Ok(Self::Official),
            Ok(v) if v == "official" => Ok(Self::Official),
            Ok(v) if v == "independent" => Ok(Self::Independent),
            Ok(v) if v == "hybrid" => Ok(Self::Hybrid),
            _ => bail!("LECK_KERNEL must be official, independent or hybrid"),
        }
    }
    pub(crate) fn primary(self) -> Self {
        match self {
            Self::Hybrid => Self::Independent,
            strict => strict,
        }
    }
    pub(crate) fn schema(self) -> &'static str {
        match self {
            Self::Official => "leck.kernel.v1",
            // v1 predates the NTT carry fix. v2 allowed structure eta for
            // Prop recursors and treated stuck non-sorts as data.
            Self::Independent if cfg!(feature = "malachite") => {
                "leck.kernel.independent.malachite.v3"
            }
            Self::Independent => "leck.kernel.independent.v3",
            Self::Hybrid if cfg!(feature = "malachite") => "leck.kernel.hybrid.malachite.v1",
            Self::Hybrid => "leck.kernel.hybrid.v1",
        }
    }
    pub(crate) fn require(self, supported: u32) -> Result<()> {
        ensure!(
            self == Self::Official || supported == 1,
            "worker lacks independent kernel protocol v1"
        );
        Ok(())
    }
}
