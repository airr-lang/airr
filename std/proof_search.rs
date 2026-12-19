//! A proof search process exchanges integers or bounded bytes. The caller retains the
//! original goal and is responsible for checking each candidate.
use std::io::{self, BufRead, Read, Write};

#[path = "proof_bytes.rs"]
mod bytes;
pub use bytes::{CandidateReader, MAX_MESSAGE_BYTES, SearchReply, serve_bytes};

#[path = "proof_matrix.rs"]
mod matrix;
pub use matrix::{ExactMatrix, SignedMagnitude};

#[path = "proof_sparse.rs"]
mod sparse;
pub use sparse::SparsePolynomials;

#[path = "proof_expression.rs"]
mod expression;
pub use expression::{Application, Pattern, TypedGoal, TypedInput};

impl CandidateReader<'_> {
    fn word(&mut self) -> io::Result<u32> {
        let mut bytes = [0; 4];
        self.read_exact(&mut bytes)?;
        Ok(u32::from_le_bytes(bytes))
    }

    fn from_slice<T>(
        mut data: &[u8],
        parse: impl FnOnce(&mut CandidateReader<'_>) -> io::Result<T>,
    ) -> io::Result<T> {
        if data.len() > MAX_MESSAGE_BYTES {
            return Err(invalid());
        }
        bytes::decode(data.len(), |buf| data.read_exact(buf), parse)
    }
}

#[path = "proof_vector.rs"]
mod vector;
pub use vector::serve_vectors;

#[cfg(all(feature = "proof-search", target_os = "linux"))]
#[path = "proof_session.rs"]
mod session;
#[cfg(all(feature = "proof-search", target_os = "linux"))]
pub use session::Session;

/// Serve v1 vector requests and v2 binary requests on one connection.
/// The request ID keeps increasing when a strategy switches protocols.
pub fn serve_vectors_and_bytes(
    vectors: impl FnMut(&[i64]) -> io::Result<Vec<i64>>,
    binary: impl FnMut(u32, &[u8]) -> io::Result<SearchReply>,
) -> io::Result<()> {
    mixed(io::stdin().lock(), io::stdout().lock(), vectors, binary)
}

fn mixed(
    mut input: impl BufRead,
    mut output: impl Write,
    mut vectors: impl FnMut(&[i64]) -> io::Result<Vec<i64>>,
    mut binary: impl FnMut(u32, &[u8]) -> io::Result<SearchReply>,
) -> io::Result<()> {
    let mut previous = 0;
    let mut line = String::new();
    while let Some(&first) = input.fill_buf()?.first() {
        previous = match first {
            b'v' => vector::exchange(&mut input, &mut output, &mut line, previous, &mut vectors)?,
            b'A' => bytes::exchange(&mut input, &mut output, previous, &mut binary)?,
            _ => return Err(invalid()),
        };
    }
    Ok(())
}

// Three 20-character decimal integers, two spaces and a newline.
const FRAME: usize = 64;

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid proof search frame")
}

fn request(s: &str) -> io::Result<(u64, i64)> {
    let (id, arg) = s.split_once(' ').ok_or_else(invalid)?;
    let id = id.parse().map_err(|_| invalid())?;
    let arg = arg.parse().map_err(|_| invalid())?;
    Ok((id, arg))
}

/// Entry point emitted by `airr build --emit=proof-worker`. A failed call
/// terminates the worker without publishing an output for that request.
pub fn serve(solve: impl FnMut(i64) -> Option<i64>) -> io::Result<()> {
    run(io::stdin().lock(), io::stdout().lock(), solve)
}

fn run(
    mut input: impl BufRead,
    mut output: impl Write,
    mut solve: impl FnMut(i64) -> Option<i64>,
) -> io::Result<()> {
    let mut previous = 0;
    let mut line = String::new();
    loop {
        line.clear();
        if input.by_ref().take(FRAME as u64).read_line(&mut line)? == 0 {
            return Ok(());
        }
        let (id, arg) = request(line.strip_suffix('\n').ok_or_else(invalid)?)?;
        if id <= previous {
            return Err(invalid());
        }
        previous = id;
        let result = solve(arg).ok_or_else(|| io::Error::other("proof search failed"))?;
        writeln!(output, "{id} {arg} {result}")?;
        output.flush()?;
    }
}
