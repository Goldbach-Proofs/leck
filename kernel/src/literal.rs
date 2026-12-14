//! Source naturals outlive every checking thread. Only the trusted worker
//! protocol can supply a deferred value. Standalone exports always carry it.
use crate::R;
use dashu_int::UBig as BigUint;

pub(crate) type Fetch<'a> = dyn Fn(u32, u32) -> R<BigUint> + Sync + 'a;

pub(crate) enum Literal {
    Inline(BigUint),
    #[cfg(feature = "worker")]
    Imported {
        ticket: u32,
        bytes: u32,
        value: Box<std::sync::OnceLock<R<BigUint>>>,
    },
}

impl Literal {
    pub(crate) fn load(&self, _fetch: Option<&Fetch<'_>>) -> R<&BigUint> {
        match self {
            Self::Inline(n) => Ok(n),
            #[cfg(feature = "worker")]
            Self::Imported {
                ticket,
                bytes,
                value,
            } => {
                let Some(fetch) = _fetch else {
                    return self.ready().ok_or_else(|| {
                        crate::Error::unsupported("deferred numeral in a primitive definition")
                    });
                };
                value
                    .get_or_init(|| fetch(*ticket, *bytes))
                    .as_ref()
                    .map_err(Clone::clone)
            }
        }
    }

    /// A value index can only be published after `load` succeeded.
    pub(crate) fn ready(&self) -> Option<&BigUint> {
        match self {
            Self::Inline(n) => Some(n),
            #[cfg(feature = "worker")]
            Self::Imported { value, .. } => value.get()?.as_ref().ok(),
        }
    }
}
