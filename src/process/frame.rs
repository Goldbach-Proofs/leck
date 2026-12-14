use super::*;
use std::io::{self, Read};

/// One frame is a stream of length-prefixed blocks. A zero-length block
/// terminates it. A cancelled stream is never acknowledged, even if the
/// interrupted final block happened to end on a valid declaration.
struct Blocks<'a, R> {
    source: &'a mut R,
    remaining: usize,
    done: bool,
    cancelled: bool,
}
impl<R: Read> Read for Blocks<'_, R> {
    fn read(&mut self, dest: &mut [u8]) -> io::Result<usize> {
        if self.done || dest.is_empty() {
            return Ok(0);
        }
        if self.remaining == 0 {
            let mut word = [0; 4];
            self.source.read_exact(&mut word)?;
            let size = u32::from_le_bytes(word);
            if size == 0 || size == u32::MAX {
                self.cancelled = size != 0;
                self.done = true;
                return Ok(0);
            }
            self.remaining = size as usize;
        }
        let n = dest.len().min(self.remaining);
        let read = self.source.read(&mut dest[..n])?;
        if read == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        self.remaining -= read;
        Ok(read)
    }
}

pub(super) enum Receipt {
    Accepted(Vec<leck_kernel::WorkerSpan>),
    Cancelled,
    Failed(leck_kernel::Error),
}
pub(super) fn replay(
    reader: &mut impl Read,
    writer: &mut impl Write,
    request: &Reply,
    threads: usize,
) -> Result<Receipt> {
    ensure!(
        request.fields.get("version").and_then(Value::as_u64) == Some(1),
        "unknown replay protocol"
    );
    let count = request
        .fields
        .get("count")
        .and_then(Value::as_u64)
        .context("missing declaration count")?;
    let mut blocks = Blocks {
        source: reader,
        remaining: 0,
        done: false,
        cancelled: false,
    };
    let outcome = leck_kernel::replay_worker(&mut blocks, usize::try_from(count)?, threads);
    io::copy(&mut blocks, &mut io::sink())?;
    if blocks.cancelled {
        return Ok(Receipt::Cancelled);
    }
    let reply = match outcome {
        Ok(spans) => {
            writer.write_all(b"{\"replayVerified\":true}\n")?;
            Receipt::Accepted(spans)
        }
        Err(error) => {
            writer.write_all(b"{\"replayVerified\":false}\n")?;
            Receipt::Failed(error)
        }
    };
    writer.flush()?;
    Ok(reply)
}
