//! Shared, closeable handles. Flush an explicit close so write errors can be reported.
use std::{
    fs::{File, OpenOptions},
    io::{self, BufRead, BufReader, Cursor, Read, Seek, SeekFrom, Write},
    sync::{Arc, Mutex},
};

#[derive(Clone)]
pub struct Stream(Arc<Mutex<Option<Backend>>>);
impl std::fmt::Debug for Stream {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<stream>")
    }
}

enum Backend {
    File(BufReader<File>),
    Memory(Cursor<Vec<u8>>),
    // StringIO uses character offsets so overwriting a multibyte character
    // cannot split an existing code point.
    Text {
        chars: Vec<char>,
        position: usize,
    },
    #[cfg(feature = "compression")]
    GzipIn(BufReader<flate2::read::MultiGzDecoder<File>>),
    #[cfg(feature = "compression")]
    GzipOut(flate2::write::GzEncoder<File>),
}

fn invalid(s: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, s)
}
impl Backend {
    fn input(&mut self) -> io::Result<&mut dyn BufRead> {
        match self {
            Self::Memory(x) => Ok(x),
            Self::Text { .. } => Err(invalid("expected a binary stream")),
            Self::File(x) => Ok(x),
            #[cfg(feature = "compression")]
            Self::GzipIn(x) => Ok(x),
            #[cfg(feature = "compression")]
            Self::GzipOut(_) => Err(invalid("stream is not readable")),
        }
    }
    fn seekable(&mut self) -> io::Result<&mut dyn Seek> {
        match self {
            Self::Memory(x) => Ok(x),
            Self::Text { .. } => Err(invalid("expected a binary stream")),
            Self::File(x) => Ok(x),
            #[cfg(feature = "compression")]
            _ => Err(invalid("gzip stream is not seekable")),
        }
    }
    fn output(&mut self) -> io::Result<&mut dyn Write> {
        match self {
            Self::Memory(x) => Ok(x),
            Self::Text { .. } => Err(invalid("expected a binary stream")),
            Self::File(x) => {
                if !x.buffer().is_empty() {
                    // Seek discards read-ahead and restores the underlying file offset.
                    // stream_position alone would write at the end of the buffer.
                    #[allow(clippy::seek_from_current)]
                    x.seek(SeekFrom::Current(0))?;
                }
                Ok(x.get_mut())
            }
            #[cfg(feature = "compression")]
            Self::GzipIn(_) => Err(invalid("stream is not writable")),
            #[cfg(feature = "compression")]
            Self::GzipOut(x) => Ok(x),
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::File(x) => x.get_mut().flush(),
            #[cfg(feature = "compression")]
            Self::GzipOut(x) => x.flush(),
            _ => Ok(()),
        }
    }
}

fn file(path: &str, mode: &str, binary: bool) -> Result<File, String> {
    let mut op = None;
    let mut plus = false;
    let mut kind = false;
    for c in mode.chars() {
        match c {
            'r' | 'w' | 'x' | 'a' if op.is_none() => op = Some(c),
            '+' if !plus => plus = true,
            'b' | 't' if !kind && (c == 'b') == binary => kind = true,
            _ => {
                return Err(format!(
                    "invalid {} mode: {mode}",
                    if binary { "binary" } else { "text" }
                ));
            }
        }
    }
    let op = op.ok_or_else(|| format!("missing open mode: {mode}"))?;
    let mut f = OpenOptions::new()
        .read(op == 'r' || plus)
        .write(op != 'r' || plus)
        .append(op == 'a')
        .create(matches!(op, 'w' | 'a'))
        .create_new(op == 'x')
        .truncate(op == 'w')
        .open(path)
        .map_err(|e| format!("{path}: {e}"))?;
    if op == 'a' {
        f.seek(SeekFrom::End(0)).map_err(|e| e.to_string())?;
    }
    Ok(f)
}
impl Stream {
    fn new(inner: Backend) -> Self {
        Self(Arc::new(Mutex::new(Some(inner))))
    }
    pub fn open(path: &str, mode: &str, binary: bool) -> Result<Self, String> {
        Ok(Self::new(Backend::File(BufReader::new(file(
            path, mode, binary,
        )?))))
    }
    pub fn text_memory(text: &str) -> Self {
        Self::new(Backend::Text {
            chars: text.chars().collect(),
            position: 0,
        })
    }
    pub fn memory(data: &[u8]) -> Self {
        Self::new(Backend::Memory(Cursor::new(data.to_vec())))
    }
    #[cfg(feature = "compression")]
    pub fn gzip(path: &str, mode: &str, level: i64) -> Result<Self, String> {
        if mode.contains('+') {
            return Err("gzip does not support update mode".into());
        }
        let compression = crate::compression::level(level)?;
        let f = file(path, mode, true)?;
        Ok(Self::new(if mode.contains('r') {
            Backend::GzipIn(BufReader::new(flate2::read::MultiGzDecoder::new(f)))
        } else {
            Backend::GzipOut(flate2::write::GzEncoder::new(f, compression))
        }))
    }
    fn with<T>(&self, f: impl FnOnce(&mut Backend) -> io::Result<T>) -> Result<T, String> {
        let mut slot = self.0.lock().unwrap_or_else(|e| e.into_inner());
        f(slot.as_mut().ok_or("I/O operation on closed stream")?).map_err(|e| e.to_string())
    }
    pub fn read(&self, n: i64, line: bool) -> Result<Vec<u8>, String> {
        self.with(|b| {
            let mut reader = b.input()?.take(if n < 0 { u64::MAX } else { n as u64 });
            let mut data = Vec::new();
            if line {
                reader.read_until(b'\n', &mut data)?;
            } else {
                reader.read_to_end(&mut data)?;
            }
            Ok(data)
        })
    }
    pub fn text(&self, n: i64, line: bool) -> Result<String, String> {
        self.with(|b| {
            let Backend::Text { chars, position } = b else {
                return read_text(b.input()?, n, line);
            };
            let mut out = String::new();
            for _ in 0..if n < 0 { i64::MAX } else { n } {
                let Some(&c) = chars.get(*position) else {
                    break;
                };
                *position += 1;
                if c == '\r' || c == '\n' {
                    if c == '\r' && chars.get(*position) == Some(&'\n') {
                        *position += 1;
                    }
                    out.push('\n');
                    if line {
                        break;
                    }
                } else {
                    out.push(c);
                }
            }
            Ok(out)
        })
    }
    pub fn write_text(&self, data: &str) -> Result<i64, String> {
        self.with(|b| {
            let n = data.chars().count();
            if let Backend::Text { chars, position } = b {
                if n > 0 {
                    let end = position
                        .checked_add(n)
                        .ok_or_else(|| invalid("position out of range"))?;
                    if end > chars.len() {
                        chars
                            .try_reserve(end - chars.len())
                            .map_err(io::Error::other)?;
                        chars.resize(end, '\0');
                    }
                    for (dst, c) in chars[*position..end].iter_mut().zip(data.chars()) {
                        *dst = c;
                    }
                    *position = end;
                }
            } else {
                b.output()?.write_all(data.as_bytes())?;
            }
            Ok(n as i64)
        })
    }
    pub fn write(&self, data: &[u8]) -> Result<i64, String> {
        self.with(|b| {
            if let Backend::Memory(buf) = b {
                let end = buf
                    .position()
                    .checked_add(data.len() as u64)
                    .ok_or_else(|| invalid("position out of range"))?
                    as usize;
                let size = buf.get_ref().len();
                if end > size {
                    buf.get_mut()
                        .try_reserve(end - size)
                        .map_err(io::Error::other)?;
                }
            }
            b.output()?.write_all(data)?;
            Ok(data.len() as i64)
        })
    }
    pub fn seek(&self, offset: i64, whence: i64) -> Result<i64, String> {
        self.with(|b| {
            if let Backend::Text { chars, position } = b {
                let base = match whence {
                    0 => 0,
                    1 => *position as i64,
                    2 => chars.len() as i64,
                    _ => return Err(invalid("invalid seek")),
                };
                let pos = base
                    .checked_add(offset)
                    .filter(|n| *n >= 0)
                    .ok_or_else(|| invalid("invalid seek"))?;
                *position = pos as usize;
                return Ok(pos);
            }
            let pos = match whence {
                0 if offset >= 0 => SeekFrom::Start(offset as u64),
                1 => SeekFrom::Current(offset),
                2 => SeekFrom::End(offset),
                _ => return Err(invalid("invalid seek")),
            };
            let stream = b.seekable()?;
            let old = stream.stream_position()?;
            let new = stream.seek(pos)?;
            if new > i64::MAX as u64 {
                stream.seek(SeekFrom::Start(old))?;
                return Err(invalid("position out of range"));
            }
            Ok(new as i64)
        })
    }
    pub fn tell(&self) -> Result<i64, String> {
        self.with(|b| match b {
            Backend::Text { position, .. } => Ok(*position as i64),
            _ => Ok(b.seekable()?.stream_position()? as i64),
        })
    }
    pub fn flush(&self) -> Result<(), String> {
        self.with(Backend::flush)
    }
    pub fn close(&self) -> Result<(), String> {
        let value = self.0.lock().unwrap_or_else(|e| e.into_inner()).take();
        match value {
            #[cfg(feature = "compression")]
            Some(Backend::GzipOut(x)) => x.finish().map(|_| ()),
            Some(mut x) => x.flush(),
            None => Ok(()),
        }
        .map_err(|e| e.to_string())
    }
    pub fn getvalue(&self) -> Result<Vec<u8>, String> {
        self.with(|b| match b {
            Backend::Memory(x) => Ok(x.get_ref().clone()),
            Backend::Text { chars, .. } => Ok(chars.iter().collect::<String>().into_bytes()),
            _ => Err(invalid("getvalue requires a memory stream")),
        })
    }
}

// Stop at a character boundary without reading ahead into the next line.
fn read_text(r: &mut dyn BufRead, n: i64, line: bool) -> io::Result<String> {
    if n < 0 && !line {
        let mut text = String::new();
        r.read_to_string(&mut text)?;
        return Ok(crate::script_io::normalize(text));
    }
    let mut out = String::new();
    for _ in 0..if n < 0 { i64::MAX } else { n } {
        let Some(&first) = r.fill_buf()?.first() else {
            break;
        };
        r.consume(1);
        if matches!(first, b'\r' | b'\n') {
            if first == b'\r' && r.fill_buf()?.first() == Some(&b'\n') {
                r.consume(1);
            }
            out.push('\n');
            if line {
                break;
            }
        } else if first < 128 {
            out.push(first as char);
        } else {
            let mut buf = [first; 4];
            let width = (first.leading_ones() as usize).clamp(1, 4);
            r.read_exact(&mut buf[1..width])?;
            out.push_str(
                std::str::from_utf8(&buf[..width])
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
            );
        }
    }
    Ok(out)
}

pub fn stdin(n: i64, line: bool) -> Result<String, String> {
    if cfg!(feature = "repl") {
        return Err("stdin is reserved by the REPL".into());
    }
    read_text(&mut io::stdin().lock(), n, line).map_err(|e| e.to_string())
}
pub fn output(fd: i64, text: &str, flush: bool) -> Result<i64, String> {
    let send = |w: &mut dyn Write| {
        if flush {
            w.flush()
        } else {
            w.write_all(text.as_bytes())
        }
    };
    if fd == 1 {
        send(&mut io::stdout().lock())
    } else {
        send(&mut io::stderr().lock())
    }
    .map(|_| text.chars().count() as i64)
    .map_err(|e| e.to_string())
}
