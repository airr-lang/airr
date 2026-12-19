//! v2 binary frames. The transport never interprets the payload as a proof.
use super::invalid;
use std::io::{self, BufRead, Write};

/// Wire limit per request or reply, independent of the caller's tighter budget.
pub const MAX_MESSAGE_BYTES: usize = 1 << 20;
const CHUNK: usize = 16 * 1024;
const HEADER: usize = 32;
pub(super) const REQUEST: u8 = 0;
const CANDIDATE: u8 = 1;
const MISS: u8 = 2;
const UNSUPPORTED: u8 = 3;
const FAILURE: u8 = 4;

/// A candidate is untrusted, even when empty. Neither other outcome implies
/// anything about the truth of the original goal.
#[derive(Debug, PartialEq, Eq)]
pub enum SearchReply<T = Vec<u8>> {
    Candidate(T),
    Miss,
    Unsupported,
}

#[derive(Clone, Copy)]
pub(super) struct Message {
    pub id: u64,
    pub format: u32,
    pub kind: u8,
}

impl Message {
    // One canonical partition, including one header for an empty message.
    fn header(self, total: usize, offset: usize) -> [u8; HEADER] {
        let mut h = [0; HEADER];
        h[..5].copy_from_slice(b"AIRP\x02");
        h[5] = self.kind;
        h[8..16].copy_from_slice(&self.id.to_le_bytes());
        h[16..20].copy_from_slice(&self.format.to_le_bytes());
        h[20..24].copy_from_slice(&(total as u32).to_le_bytes());
        h[24..28].copy_from_slice(&(offset as u32).to_le_bytes());
        h[28..].copy_from_slice(&((total - offset).min(CHUNK) as u32).to_le_bytes());
        h
    }

    pub(super) fn send(
        self,
        data: &[u8],
        mut write: impl FnMut(&[u8]) -> io::Result<()>,
    ) -> io::Result<()> {
        if self.id == 0 || self.format == 0 || data.len() > MAX_MESSAGE_BYTES {
            return Err(invalid());
        }
        let mut offset = 0;
        loop {
            write(&self.header(data.len(), offset))?;
            let end = (offset + CHUNK).min(data.len());
            if end > offset {
                write(&data[offset..end])?;
            }
            if end == data.len() {
                return Ok(());
            }
            offset = end;
        }
    }
}

fn begin(
    limit: usize,
    read: &mut impl FnMut(&mut [u8]) -> io::Result<()>,
    check: impl FnOnce(Message) -> io::Result<()>,
) -> io::Result<(Message, usize)> {
    let mut h = [0; HEADER];
    read(&mut h)?;
    let msg = Message {
        id: u64::from_le_bytes(h[8..16].try_into().unwrap()),
        format: u32::from_le_bytes(h[16..20].try_into().unwrap()),
        kind: h[5],
    };
    let total = u32::from_le_bytes(h[20..24].try_into().unwrap()) as usize;
    if msg.id == 0
        || msg.format == 0
        || msg.kind > FAILURE
        || (msg.kind >= MISS && total != 0)
        || h != msg.header(total, 0)
    {
        return Err(invalid());
    }
    check(msg)?;
    let limit = limit.min(MAX_MESSAGE_BYTES);
    if total > limit {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("proof search message exceeds byte limit ({total} > {limit})"),
        ));
    }
    Ok((msg, total))
}

/// Read a bounded v2 payload in order. A field may straddle two frames.
/// A decoder must consume the entire payload before its result can be used.
pub struct CandidateReader<'a> {
    remaining: usize,
    read: &'a mut dyn FnMut(&mut [u8]) -> io::Result<()>,
    failed: bool,
}

impl CandidateReader<'_> {
    pub fn remaining(&self) -> usize {
        self.remaining
    }

    /// Propagates cancellation immediately, including during a split field.
    pub fn read_exact(&mut self, data: &mut [u8]) -> io::Result<()> {
        if self.failed || data.len() > self.remaining {
            self.failed = true;
            return Err(invalid());
        }
        self.failed = true;
        (self.read)(data)?;
        self.remaining -= data.len();
        self.failed = false;
        Ok(())
    }

    /// Collect all remaining payload bytes under the negotiated bound.
    pub fn read_remaining(&mut self) -> io::Result<Vec<u8>> {
        let mut data = vec![0; self.remaining];
        self.read_exact(&mut data)?;
        Ok(data)
    }
}

pub(super) fn decode<T>(
    size: usize,
    mut read: impl FnMut(&mut [u8]) -> io::Result<()>,
    parse: impl FnOnce(&mut CandidateReader<'_>) -> io::Result<T>,
) -> io::Result<T> {
    let mut reader = CandidateReader {
        remaining: size,
        read: &mut read,
        failed: false,
    };
    let result = parse(&mut reader)?;
    if reader.failed || reader.remaining != 0 {
        return Err(invalid());
    }
    Ok(result)
}

fn receive<T>(
    msg: Message,
    total: usize,
    mut read: impl FnMut(&mut [u8]) -> io::Result<()>,
    parse: impl FnOnce(&mut CandidateReader<'_>) -> io::Result<T>,
) -> io::Result<T> {
    // Validate the header at each locally computed offset. Buffer at most
    // one chunk when decoding small fields, and read whole chunks directly.
    let mut offset = 0;
    let mut buffer = Vec::new();
    let mut used = 0;
    decode(
        total,
        |mut out| {
            while !out.is_empty() {
                if used < buffer.len() {
                    let n = (buffer.len() - used).min(out.len());
                    out[..n].copy_from_slice(&buffer[used..used + n]);
                    used += n;
                    out = &mut out[n..];
                    continue;
                }
                if offset != 0 {
                    let mut h = [0; HEADER];
                    read(&mut h)?;
                    if h != msg.header(total, offset) {
                        return Err(invalid());
                    }
                }
                let n = (total - offset).min(CHUNK);
                if out.len() >= n {
                    read(&mut out[..n])?;
                    out = &mut out[n..];
                } else {
                    buffer.resize(n, 0);
                    read(&mut buffer)?;
                    used = 0;
                }
                offset += n;
            }
            Ok(())
        },
        parse,
    )
}

#[cfg(any(test, all(feature = "proof-search", target_os = "linux")))]
pub(super) fn reply<T>(
    request: Message,
    limit: usize,
    mut read: impl FnMut(&mut [u8]) -> io::Result<()>,
    parse: impl FnOnce(&mut CandidateReader<'_>) -> io::Result<T>,
) -> io::Result<SearchReply<T>> {
    let (msg, total) = begin(limit, &mut read, |msg| {
        if msg.kind == REQUEST || msg.id != request.id || msg.format != request.format {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "mismatched proof search response",
            ));
        }
        Ok(())
    })?;
    match msg.kind {
        CANDIDATE => receive(msg, total, read, parse).map(SearchReply::Candidate),
        MISS => Ok(SearchReply::Miss),
        UNSUPPORTED => Ok(SearchReply::Unsupported),
        FAILURE => Err(io::Error::other("proof worker reported failure")),
        _ => Err(invalid()),
    }
}

/// Serve v2 requests on stdin/stdout. The application defines the meaning of
/// each nonzero format ID. A callback error reports failure and ends the session.
pub fn serve_bytes(solve: impl FnMut(u32, &[u8]) -> io::Result<SearchReply>) -> io::Result<()> {
    run(io::stdin().lock(), io::stdout().lock(), solve)
}

fn run(
    mut input: impl BufRead,
    mut output: impl Write,
    mut solve: impl FnMut(u32, &[u8]) -> io::Result<SearchReply>,
) -> io::Result<()> {
    let mut previous = 0;
    while !input.fill_buf()?.is_empty() {
        previous = exchange(&mut input, &mut output, previous, &mut solve)?;
    }
    Ok(())
}

pub(super) fn exchange(
    input: &mut impl BufRead,
    output: &mut impl Write,
    previous: u64,
    solve: &mut impl FnMut(u32, &[u8]) -> io::Result<SearchReply>,
) -> io::Result<u64> {
    let (request, total) = begin(MAX_MESSAGE_BYTES, &mut |buf| input.read_exact(buf), |msg| {
        if msg.kind != REQUEST || msg.id <= previous {
            return Err(invalid());
        }
        Ok(())
    })?;
    let data = receive(
        request,
        total,
        |buf| input.read_exact(buf),
        |r| r.read_remaining(),
    )?;
    let result = solve(request.format, &data);
    let (kind, body): (_, &[u8]) = match &result {
        Ok(SearchReply::Candidate(bytes)) => (CANDIDATE, bytes),
        Ok(SearchReply::Miss) => (MISS, &[]),
        Ok(SearchReply::Unsupported) => (UNSUPPORTED, &[]),
        Err(_) => (FAILURE, &[]),
    };
    Message { kind, ..request }.send(body, |buf| output.write_all(buf))?;
    output.flush()?;
    result?;
    Ok(request.id)
}
