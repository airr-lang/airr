//! Content-Length framing shared by LSP and DAP.
use serde_json::Value;
use std::io::{self, BufRead, Write};

pub(crate) fn read(input: &mut impl BufRead) -> io::Result<Option<(Value, usize)>> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "Invalid Content-Length header");
    let mut length = None;
    let mut header = String::new();
    loop {
        header.clear();
        if input.read_line(&mut header)? == 0 {
            return Ok(None);
        }
        if header.trim().is_empty() {
            break;
        }
        if let Some((name, n)) = header.split_once(':')
            && name.eq_ignore_ascii_case("Content-Length")
        {
            length = n.trim().parse::<usize>().ok();
        }
    }
    let mut bytes = vec![
        0;
        length
            .filter(|&n| n <= 64 * 1024 * 1024)
            .ok_or_else(invalid)?
    ];
    input.read_exact(&mut bytes)?;
    Ok(Some((serde_json::from_slice(&bytes)?, bytes.len())))
}

pub(crate) fn send(out: &mut impl Write, response: Value) -> io::Result<()> {
    let body = serde_json::to_vec(&response)?;
    write!(out, "Content-Length: {}\r\n\r\n", body.len())?;
    out.write_all(&body)?;
    out.flush()
}
