//! The replay authority is chosen once by the host. It is never read from
//! submitted source code, compiled modules, a snapshot, or a worker's reply.
use anyhow::{Result, bail, ensure};

/// Kernel used to check local declarations. Lean still loads .olean files,
/// elaborates statements and runs user-selected policies in both modes.
#[derive(Default, Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kernel {
    /// Lean's standard in-process checker in the pinned worker.
    #[default]
    Official,
    /// Experimental independent Rust replay. A failed check never falls back.
    Independent,
}
impl Kernel {
    /// Opt in to the CLI convention. The other SDK entry points do not read
    /// this variable, so an inherited environment cannot change their authority.
    pub fn from_env() -> Result<Self> {
        match std::env::var("LECK_KERNEL") {
            Err(std::env::VarError::NotPresent) => Ok(Self::Official),
            Ok(v) if v == "official" => Ok(Self::Official),
            Ok(v) if v == "independent" => Ok(Self::Independent),
            _ => bail!("LECK_KERNEL must be official or independent"),
        }
    }
    pub(crate) fn schema(self) -> &'static str {
        match self {
            Self::Official => "leck.kernel.v1",
            // v1 could have used dashu-int before its NTT carry fix.
            Self::Independent if cfg!(feature = "malachite") => {
                "leck.kernel.independent.malachite.v2"
            }
            Self::Independent => "leck.kernel.independent.v2",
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
