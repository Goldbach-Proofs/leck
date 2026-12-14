//! Binary stream emitted by Leck's trusted .olean reader. All local declarations
//! precede the transitive, read-only view of imports. The order of *neither*
//! section is used as the dependency order of the local replay.
use super::*;
use num_traits::ToPrimitive;
mod order;
#[cfg(test)]
mod tests;

/// Replay exactly `count` declarations from a trusted Leck worker.
///
/// The sender must derive the subsequent context exclusively from verified
/// imports and the host's explicit baseline. Never use this protocol for an
/// uploaded file or an untrusted process. For standalone files use
/// [`Program::decode`] and [`Program::check`], which have no trusted prefix.
pub fn replay_worker(input: impl Read, count: usize, jobs: usize) -> R<Vec<crate::WorkerSpan>> {
    let origin = std::time::Instant::now();
    let (p, start) = decode(input, count, false)?;
    replay(&p, start, count, jobs, origin, None)
}

/// Replay the same trusted stream with demand-loaded imported natural numbers.
/// Only the worker can assign these tickets. Calls to `exchange` are serialized
/// and cannot begin until the entire declaration stream has been consumed.
/// The caller must verify both the ticket and the exact byte count of each reply.
pub fn replay_worker_with_literals<I, F>(
    mut input: I,
    count: usize,
    jobs: usize,
    exchange: F,
) -> R<Vec<crate::WorkerSpan>>
where
    I: Read + Send,
    F: FnMut(&mut I, u32, &mut [u8]) -> std::io::Result<()> + Send,
{
    let origin = std::time::Instant::now();
    let (p, start) = decode(&mut input, count, true)?;
    let channel = std::sync::Mutex::new((input, exchange, None::<Error>));
    let fetch = |ticket, bytes| {
        let mut data = vec![0; bytes as usize];
        {
            let mut guard = channel
                .lock()
                .map_err(|_| Error::internal("literal channel poisoned"))?;
            let (input, exchange, failed) = &mut *guard;
            if let Some(err) = failed {
                return Err(err.clone());
            }
            if let Err(e) = exchange(input, ticket, &mut data) {
                let err = Error::internal(format!("broken literal response: {e}"));
                *failed = Some(err.clone());
                return Err(err);
            }
        }
        if data[data.len() - 8..].iter().all(|&b| b == 0) {
            return Err(Error::internal("non-canonical imported natural"));
        }
        Ok(BigUint::from_le_bytes(&data))
    };
    let result = replay(&p, start, count, jobs, origin, Some(&fetch));
    // A speculative reduction may ignore a failed optimization. A broken
    // stream, even during speculation, must never produce a receipt.
    for literal in &p.big {
        if let Literal::Imported { value, .. } = literal
            && let Some(Err(e)) = value.get()
        {
            return Err(e.clone());
        }
    }
    result
}

fn replay(
    p: &Program,
    start: usize,
    count: usize,
    jobs: usize,
    origin: std::time::Instant,
    fetch: Option<&crate::literal::Fetch<'_>>,
) -> R<Vec<crate::WorkerSpan>> {
    let ready = std::time::Instant::now();
    let result = p.check_with(jobs, start, origin, fetch);
    if std::env::var_os("LECK_KERNEL_STATS").is_some() {
        use dashu_base::BitTest;
        let bytes: usize = p
            .big
            .iter()
            .filter_map(Literal::ready)
            .map(|v| v.bit_len().div_ceil(8))
            .sum();
        let skipped: u64 = p
            .big
            .iter()
            .filter_map(|v| match v {
                Literal::Imported { bytes, value, .. } if value.get().is_none() => {
                    Some(u64::from(*bytes))
                }
                _ => None,
            })
            .sum();
        eprintln!(
            "stream local={count} trusted={start} expressions={} literal_bytes={bytes} skipped_bytes={skipped} decode_ms={} check_ms={}",
            p.expressions(),
            ready.duration_since(origin).as_millis(),
            ready.elapsed().as_millis()
        );
    }
    result
}

struct Wire<I>(I);
impl<I: Read> Wire<I> {
    fn bytes(&mut self, out: &mut [u8]) -> R<()> {
        self.0
            .read_exact(out)
            .map_err(|e| Error::internal(format!("broken replay stream: {e}")))
    }
    fn byte(&mut self) -> R<u8> {
        let mut a = [0];
        self.bytes(&mut a)?;
        Ok(a[0])
    }
    fn number(&mut self) -> R<u32> {
        let mut a = [0; 4];
        self.bytes(&mut a)?;
        Ok(u32::from_le_bytes(a))
    }
    fn flag(&mut self) -> R<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Error::internal("invalid boolean")),
        }
    }
    fn count(&mut self) -> R<u32> {
        let n = self.number()?;
        if n >= 1 << 22 {
            return Err(Error::unsupported("excessive field count"));
        }
        Ok(n)
    }
    fn vector(&mut self) -> R<Vec<u32>> {
        let n = self.count()?;
        (0..n).map(|_| self.number()).collect()
    }
    fn payload(&mut self) -> R<Vec<u8>> {
        let n = self.number()?;
        if n > 128 << 20 {
            return Err(Error::unsupported("literal too large"));
        }
        let mut b = vec![0; n as usize];
        self.bytes(&mut b)?;
        Ok(b)
    }
    fn text(&mut self) -> R<String> {
        String::from_utf8(self.payload()?)
            .map_err(|_| Error::internal("invalid text in worker stream"))
    }
    fn name(&mut self, r: &Reader) -> R<Name> {
        r.name(self.number()?)
    }
    fn names(&mut self, r: &Reader) -> R<Vec<Name>> {
        let mut ns = self.vector()?;
        for n in &mut ns {
            *n = r.name(*n)?;
        }
        Ok(ns)
    }
    fn expr(&mut self, r: &Reader) -> R<E> {
        r.expr(self.number()?)
    }
    fn node(&mut self, r: &mut Reader, tag: u8) -> R<()> {
        let x = match tag as u32 {
            t @ (APP | PI | LAM) => Expr::new(t, self.expr(r)?, self.expr(r)?),
            LET => {
                let (d, v, b) = (self.expr(r)?, self.expr(r)?, self.expr(r)?);
                let i = r.p.lets.len() as u32;
                r.p.lets.push((d, v));
                Expr::new(LET, i, b)
            }
            BVAR => Expr::new(BVAR, 0, self.number()?),
            SORT => Expr::new(SORT, 0, r.level(self.number()?)?),
            CONST => {
                let name = self.name(r)?;
                let levels = self.vector()?;
                for &u in &levels {
                    r.level(u)?;
                }
                Expr::new(CONST, name, r.p.lists.intern(&levels))
            }
            NAT => {
                let bytes = self.payload()?;
                let value = BigUint::from_le_bytes(&bytes);
                if let Some(k) = value.to_u32() {
                    Expr::new(NAT, 0, k)
                } else {
                    let i = r.p.big.len() as u32;
                    r.p.big.push(Literal::Inline(value));
                    Expr::new(NAT, 1, i)
                }
            }
            STR => {
                let i = r.p.strings.len() as u32;
                r.p.strings.push(self.text()?.into());
                Expr::new(STR, 0, i)
            }
            PROJ => {
                let i = r.p.projections.len() as u32;
                r.p.projections.push((self.name(r)?, self.number()?));
                Expr::new(PROJ, i, self.expr(r)?)
            }
            10 => Expr::new(NAT, 0, self.number()?),
            _ => return Err(Error::internal("unknown expression tag")),
        };
        r.add_expr(r.p.exprs.len() as u32, x)
    }
    fn declaration(&mut self, r: &mut Reader, tag: u8, imported: bool) -> R<List> {
        let name = self.name(r)?;
        let params = self.names(r)?;
        let ty = self.expr(r)?;
        let mut block = 0;
        let kind = match tag {
            0 => Kind::Axiom,
            1 => Kind::Def {
                rhs: self.expr(r)?,
                height: self.number()?,
            },
            2 => Kind::Thm(self.expr(r)?),
            3 => Kind::Opaque(self.expr(r)?),
            4 => {
                block = r.p.lists.intern(&self.names(r)?);
                let ind = Ind {
                    params: self.count()?,
                    indices: self.count()?,
                    ctors: self.names(r)?,
                    nested: self.count()?,
                    rec: self.flag()?,
                    reflexive: self.flag()?,
                };
                let i = r.p.inds.len() as u32;
                r.p.inds.push(ind);
                Kind::Ind(i)
            }
            5 => {
                let c = Ctor {
                    induct: self.name(r)?,
                    idx: self.number()?,
                    params: self.count()?,
                    fields: self.count()?,
                };
                let i = r.p.ctors.len() as u32;
                r.p.ctors.push(c);
                Kind::Ctor(i)
            }
            6 => {
                block = r.p.lists.intern(&self.names(r)?);
                let mut rec = Rec {
                    params: self.count()?,
                    indices: self.count()?,
                    motives: self.count()?,
                    minors: self.count()?,
                    k: self.flag()?,
                    rules: Vec::new(),
                };
                for _ in 0..self.count()? {
                    rec.rules.push(Rule {
                        ctor: self.name(r)?,
                        fields: self.count()?,
                        rhs: self.expr(r)?,
                    });
                }
                let i = r.p.recs.len() as u32;
                r.p.recs.push(rec);
                Kind::Rec(i)
            }
            7 => {
                require!(
                    imported,
                    "quotient initialization requires a trusted foundation"
                );
                let k = self.byte()?;
                require!(k <= 3, "invalid quotient member");
                Kind::Quot(k)
            }
            _ => return Err(Error::internal("unknown declaration tag")),
        };
        r.declare(name, &params, ty, kind)?;
        Ok(block)
    }
}

fn decode(input: impl Read, count: usize, pull: bool) -> R<(Program, usize)> {
    let mut reader = Reader::new();
    let mut blocks = Vec::new();
    let mut ticket = 0u32;
    let mut wire = Wire(BufReader::with_capacity(128 << 10, input));
    loop {
        let tag = wire.byte()?;
        match tag {
            0 => break,
            1 | 2 => {
                let pre = wire.number()?;
                let part = if tag == 1 {
                    reader.p.names.text(&wire.text()?)
                } else {
                    let mut b = [0; 8];
                    wire.bytes(&mut b)?;
                    reader.p.names.num(u64::from_le_bytes(b))
                };
                reader.add_name(reader.p.names.nodes.len() as Name, pre, part)?
            }
            3..=6 => {
                let x = wire.number()?;
                let l = if tag == 3 {
                    Level::Param(reader.name(x)?)
                } else {
                    let a = reader.level(x)?;
                    match tag {
                        4 => Level::Succ(a),
                        5 => Level::Max(a, reader.level(wire.number()?)?),
                        _ => Level::IMax(a, reader.level(wire.number()?)?),
                    }
                };
                reader.add_level(reader.p.levels.len() as U, l)?
            }
            16..=26 => wire.node(&mut reader, tag - 16)?,
            27 if pull && blocks.len() >= count => {
                let bytes = wire.number()?;
                if !(32768..=128 << 20).contains(&bytes) || bytes % 8 != 0 {
                    return Err(Error::internal("invalid imported literal length"));
                }
                let index = reader.p.big.len() as u32;
                reader.p.big.push(Literal::Imported {
                    ticket,
                    bytes,
                    value: Box::default(),
                });
                ticket += 1;
                reader.add_expr(reader.p.exprs.len() as u32, Expr::new(NAT, 1, index))?;
            }
            32..=39 => {
                if blocks.len() >= MAX as usize {
                    return Err(Error::unsupported("too many declarations"));
                }
                let members = wire.declaration(&mut reader, tag - 32, blocks.len() >= count)?;
                blocks.push(members);
            }
            _ => return Err(Error::internal("unknown worker tag")),
        }
    }
    let tail = wire
        .0
        .fill_buf()
        .map_err(|e| Error::internal(e.to_string()))?;
    if !tail.is_empty() || blocks.len() < count {
        return Err(Error::internal("incorrect replay boundary"));
    }
    let mut p = reader.p;
    p.names.freeze(&p.by_name);
    p.lists.freeze();
    let start = order::build(&mut p, count, &blocks)?;
    Ok((p, start))
}
