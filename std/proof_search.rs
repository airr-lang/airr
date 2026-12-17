//! A proof search process exchanges only integers. The caller retains the
//! original goal and is responsible for checking each candidate.
use std::io::{self, BufRead, Read, Write};

#[cfg(all(feature = "proof-search", target_os = "linux"))]
#[path = "proof_session.rs"]
mod session;
#[cfg(all(feature = "proof-search", target_os = "linux"))]
pub use session::Session;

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
