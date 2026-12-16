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
fn read_literal(
    reader: &mut impl Read,
    writer: &mut impl Write,
    ticket: u32,
    dest: &mut [u8],
) -> io::Result<()> {
    writeln!(writer, "{{\"literal\":{ticket}}}")?;
    writer.flush()?;
    let mut header = [0u8; 8];
    reader.read_exact(&mut header)?;
    if header[..4] != ticket.to_le_bytes() || header[4..] != (dest.len() as u32).to_le_bytes() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "wrong imported literal ticket or length",
        ));
    }
    reader.read_exact(dest)
}

pub(super) fn replay(
    reader: &mut (impl Read + Send),
    writer: &mut (impl Write + Send),
    request: &Reply,
    threads: usize,
) -> Result<Receipt> {
    let version = request.fields.get("version").and_then(Value::as_u64);
    ensure!(matches!(version, Some(1 | 2)), "unknown replay protocol");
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
    let count = usize::try_from(count)?;
    let outcome = if version == Some(2) {
        let mut broken = None;
        let result = leck_kernel::replay_worker_with_literals(
            &mut blocks,
            count,
            threads,
            |stream, ticket, dest| {
                if !stream.done || stream.cancelled {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "incomplete replay stream",
                    ));
                }
                read_literal(stream.source, writer, ticket, dest).map_err(|e| {
                    let kind = e.kind();
                    broken = Some(e);
                    io::Error::from(kind)
                })
            },
        );
        // A short or out-of-order reply leaves no safe framing boundary.
        if let Some(error) = broken {
            return Err(error.into());
        }
        result
    } else {
        leck_kernel::replay_worker(&mut blocks, count, threads)
    };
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

#[cfg(test)]
mod tests {
    use super::*;

    fn start(version: u32) -> Reply {
        serde_json::from_value(json!({"state": "kernel", "version": version, "count": 0})).unwrap()
    }

    #[test]
    fn ticket_and_length_must_match_before_payload_is_read() {
        for (ticket, length, bytes, valid) in [
            (2u32, 8u32, 8, true),
            (3, 8, 8, false),
            (2, 9, 8, false),
            (2, 8, 7, false),
        ] {
            let mut data = ticket.to_le_bytes().to_vec();
            data.extend(length.to_le_bytes());
            data.extend(vec![19; bytes]);
            let mut input = data.as_slice();
            let mut output = BufWriter::new(Vec::new());
            let mut dest = [0; 8];
            let result = read_literal(&mut input, &mut output, 2, &mut dest);
            assert_eq!(output.get_ref().as_slice(), b"{\"literal\":2}\n");
            assert_eq!(result.is_ok(), valid);
            if valid {
                assert_eq!(dest, [19; 8]);
            } else if ticket != 2 || length != 8 {
                assert_eq!(input.len(), bytes);
            }
        }
    }

    #[test]
    fn only_complete_supported_frames_can_receive_a_positive_receipt() {
        for v in [1, 2] {
            for cancel in [false, true] {
                let mut input = vec![1, 0, 0, 0, 0]; // one-byte end record
                input.extend(if cancel { u32::MAX } else { 0 }.to_le_bytes());
                let mut output = BufWriter::new(Vec::new());
                let status = replay(&mut &input[..], &mut output, &start(v), 1).unwrap();
                assert!(output.buffer().is_empty());
                if cancel {
                    assert!(matches!(status, Receipt::Cancelled));
                    assert!(output.get_ref().is_empty());
                } else {
                    assert!(matches!(status,Receipt::Accepted(spans) if spans.is_empty()));
                    assert_eq!(output.get_ref().as_slice(), b"{\"replayVerified\":true}\n");
                }
            }
        }
        let mut output = Vec::new();
        let mut empty = io::empty();
        assert!(replay(&mut empty, &mut output, &start(3), 1).is_err());
        assert!(replay(&mut empty, &mut output, &start(2), 1).is_err());
        assert!(output.is_empty());
    }
}
