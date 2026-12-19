//! One bounded, versioned line per request and response. Never allocate
//! from an unchecked peer-supplied length.
use super::invalid;
use std::io::{self, BufRead, Read, Write};

const LIMIT: usize = 256;
pub(super) const FRAME: usize = 32 + 21 * LIMIT;

pub(super) fn encode(id: u64, values: &[i64]) -> io::Result<String> {
    use std::fmt::Write;
    if values.len() > LIMIT {
        return Err(invalid());
    }
    let mut line = format!("v1 {id} {}", values.len());
    for v in values {
        write!(&mut line, " {v}").unwrap();
    }
    line.push('\n');
    Ok(line)
}

pub(super) fn decode(line: &str) -> io::Result<(u64, Vec<i64>)> {
    let mut fields = line.strip_prefix("v1 ").ok_or_else(invalid)?.split(' ');
    let id = fields
        .next()
        .ok_or_else(invalid)?
        .parse()
        .map_err(|_| invalid())?;
    let len: usize = fields
        .next()
        .ok_or_else(invalid)?
        .parse()
        .map_err(|_| invalid())?;
    if len > LIMIT {
        return Err(invalid());
    }
    let mut values = Vec::with_capacity(len);
    for _ in 0..len {
        values.push(
            fields
                .next()
                .ok_or_else(invalid)?
                .parse()
                .map_err(|_| invalid())?,
        );
    }
    if fields.next().is_some() {
        return Err(invalid());
    }
    Ok((id, values))
}

/// Serve integer vectors on stdin/stdout. An empty response can report a
/// search miss without terminating a healthy worker.
pub fn serve_vectors(mut solve: impl FnMut(&[i64]) -> io::Result<Vec<i64>>) -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut previous = 0;
    let mut line = String::new();
    while !input.fill_buf()?.is_empty() {
        previous = exchange(&mut input, &mut output, &mut line, previous, &mut solve)?;
    }
    Ok(())
}

pub(super) fn exchange(
    input: &mut impl BufRead,
    output: &mut impl Write,
    line: &mut String,
    previous: u64,
    solve: &mut impl FnMut(&[i64]) -> io::Result<Vec<i64>>,
) -> io::Result<u64> {
    line.clear();
    input.by_ref().take(FRAME as u64).read_line(line)?;
    let (id, values) = decode(line.strip_suffix('\n').ok_or_else(invalid)?)?;
    if id <= previous {
        return Err(invalid());
    }
    output.write_all(encode(id, &solve(&values)?)?.as_bytes())?;
    output.flush()?;
    Ok(id)
}
