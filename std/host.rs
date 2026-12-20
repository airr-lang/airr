use std::{fs, io, path::Path};

#[cfg(any(feature = "csv", feature = "shutil"))]
fn file_id(file: &fs::File) -> io::Result<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let m = file.metadata()?;
        Ok((m.dev(), m.ino()))
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;
        use windows_sys::Win32::Storage::FileSystem::{
            BY_HANDLE_FILE_INFORMATION, GetFileInformationByHandle,
        };
        let mut info = BY_HANDLE_FILE_INFORMATION::default();
        // SAFETY: The file stays open and info is writable throughout the call.
        if unsafe { GetFileInformationByHandle(file.as_raw_handle(), &mut info) } == 0 {
            return Err(io::Error::last_os_error());
        }
        let index = (u64::from(info.nFileIndexHigh) << 32) | u64::from(info.nFileIndexLow);
        Ok((u64::from(info.dwVolumeSerialNumber), index))
    }
}

#[cfg(feature = "calendar")]
pub mod dates;
#[cfg(feature = "clocks")]
pub mod clocks;
pub mod entry_args;
pub mod proof_search;
#[cfg(feature = "base64")]
pub mod base64;
#[cfg(feature = "csv")]
pub mod csv;
#[cfg(feature = "hashlib")]
pub mod hashlib;
#[cfg(feature = "tomllib")]
pub mod tomllib;
pub mod pytext;
#[cfg(feature = "url")]
pub mod urls;
#[cfg(feature = "uuid")]
pub mod identifiers;
#[cfg(feature = "compression")]
pub mod compression;
#[cfg(feature = "archives")]
pub mod archives;
#[cfg(feature = "shell")]
pub mod shell;
pub mod streams;
#[cfg(feature = "containers")]
pub mod containers;
#[cfg(feature = "glob")]
pub mod filesearch;
#[cfg(feature = "json")]
pub mod json;
pub mod native_value;
pub mod numbers;
#[cfg(feature = "fastrand")]
pub mod random;
pub mod statistics;
pub mod tensor;
#[cfg(feature = "repl")]
pub mod repl;
mod fixed_vector;
#[cfg(feature = "parallel")]
pub mod parallel;
#[cfg(feature = "regex")]
pub mod pattern;
#[cfg(feature = "regex")]
pub mod text_pattern;
pub mod runtime_error;
mod scalar_vector;
pub mod scoped;
pub mod scoped_file;
pub mod script_io;
#[cfg(feature = "shutil")]
pub mod shutil;
#[cfg(feature = "subprocess")]
pub mod subprocess;
#[cfg(feature = "tempfile")]
pub mod temporary;
pub mod vector_storage;

pub use fixed_vector::FixedVector;

pub fn hash_finish(bytes: &[u8]) -> u64 {
    use std::hash::{DefaultHasher, Hasher};
    let mut state = DefaultHasher::new();
    state.write(bytes);
    state.finish()
}

/// Forward the bytes written by Rust's Hash to an AirR Hasher.
pub fn hash_bytes<T: std::hash::Hash + ?Sized>(value: &T) -> Vec<u8> {
    struct Bytes(Vec<u8>);
    impl std::hash::Hasher for Bytes {
        fn write(&mut self, bytes: &[u8]) {
            self.0.extend_from_slice(bytes);
        }
        fn finish(&self) -> u64 {
            unreachable!("Hash only writes to the hasher")
        }
    }
    let mut bytes = Bytes(Vec::new());
    value.hash(&mut bytes);
    bytes.0
}
#[cfg(feature = "num-bigint")]
pub use num_bigint::{BigInt, Sign};
#[cfg(feature = "num-bigint")]
mod natural;
#[cfg(feature = "num-bigint")]
pub use natural::Nat;

pub enum List<T> {
    Nil,
    Cons(T, Box<List<T>>),
}

pub use scalar_vector::ScalarVector;
pub use scalar_vector::ScalarVector as SharedVector;

#[cfg(feature = "async-runtime")]
pub fn block_on<T>(future: impl Future<Output = Result<T, String>>) -> Result<T, String> {
    ScriptRuntime::default().block_on(future)
}

/// One executor per script, created only when execution reaches an await.
#[cfg(feature = "async-runtime")]
#[derive(Default)]
pub struct ScriptRuntime(Option<tokio::runtime::Runtime>);

#[cfg(feature = "async-runtime")]
impl ScriptRuntime {
    pub fn block_on<T>(
        &mut self,
        future: impl Future<Output = Result<T, String>>,
    ) -> Result<T, String> {
        let runtime = match &self.0 {
            Some(runtime) => runtime,
            None => self.0.insert(
                tokio::runtime::Builder::new_current_thread()
                    .enable_all()
                    .build()
                    .map_err(|e| e.to_string())?,
            ),
        };
        runtime.block_on(future)
    }
}

/// Keep the original bounds or arithmetic diagnostic at the propagation site.
pub fn propagated_error(kind: &str, message: &str) -> String {
    match message
        .strip_prefix(kind)
        .and_then(|text| text.strip_prefix("  "))
    {
        Some(origin) => format!("propagated from {origin}"),
        None => message.to_owned(),
    }
}

pub fn read_to_string(path: &str) -> io::Result<String> {
    fs::read_to_string(path).map_err(|e| io::Error::new(e.kind(), format!("{path}: {e}")))
}

pub fn write_text(path: &str, text: &str) -> io::Result<()> {
    fs::write(path, text).map_err(|e| io::Error::new(e.kind(), format!("{path}: {e}")))
}

pub fn read_lines<T: for<'a> From<&'a str>>(
    path: &str,
    warn: bool,
    warnings: &mut dyn io::Write,
) -> io::Result<Vec<T>> {
    let text = read_to_string(path)?;
    let mut rest = text.as_str();
    let mut lines = Vec::new();
    while !rest.is_empty() {
        let line = match rest.find(['\n', '\r']) {
            Some(end) => {
                let (line, ending) = rest.split_at(end);
                rest = ending.strip_prefix("\r\n").unwrap_or(&ending[1..]);
                line
            }
            None => {
                if warn {
                    writeln!(warnings, "incomplete final line found on '{path}'")?;
                }
                std::mem::take(&mut rest)
            }
        };
        let line = if let Some((prefix, _)) = line.split_once('\0') {
            if warn {
                writeln!(
                    warnings,
                    "line {} of '{path}' contains an embedded nul",
                    lines.len() + 1
                )?;
            }
            prefix
        } else {
            line
        };
        lines.push(T::from(line));
    }
    Ok(lines)
}

pub fn join(left: &str, right: &str) -> String {
    Path::new(left)
        .join(right)
        .into_os_string()
        .into_string()
        .expect("joining UTF-8 paths preserves UTF-8")
}

pub fn parent(path: &str) -> Option<&str> {
    Path::new(path)
        .parent()
        .map(|p| p.to_str().expect("a component of a UTF-8 path is UTF-8"))
}

pub fn with_file_name(path: &str, name: &str) -> String {
    Path::new(path)
        .with_file_name(name)
        .into_os_string()
        .into_string()
        .expect("replacing a UTF-8 file name preserves UTF-8")
}

pub fn next_char(text: &str, byte: i64) -> (i64, char) {
    let tail = usize::try_from(byte)
        .ok()
        .and_then(|start| text.get(start..));
    tail.and_then(|s| s.chars().next())
        .map_or((-1, '\0'), |ch| (byte + ch.len_utf8() as i64, ch))
}

pub fn nchar(text: &str, mode: &str) -> Result<i64, String> {
    match mode {
        "chars" => Ok(text.chars().count() as i64),
        "bytes" => Ok(text.len() as i64),
        _ => Err(format!(
            "nchar type must be chars or bytes, received {mode:?}"
        )),
    }
}

pub struct FloatText(pub f64);

impl std::fmt::Display for FloatText {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let n = self.0;
        if n == f64::INFINITY {
            f.write_str("Inf")
        } else if n == f64::NEG_INFINITY {
            f.write_str("-Inf")
        } else {
            write!(f, "{n:?}")
        }
    }
}

pub fn read_chunk(reader: &mut dyn io::BufRead, limit: usize) -> io::Result<Vec<u8>> {
    if limit == 0 {
        return Ok(Vec::new());
    }
    let chunk = loop {
        match reader.fill_buf() {
            Ok(bytes) => break bytes[..limit.min(bytes.len())].to_vec(),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    };
    reader.consume(chunk.len());
    Ok(chunk)
}

/// Numeric tags used by std::i64 and std::usize to build ParseIntError.
pub fn parse_integer_parts<T>(text: &str) -> (T, i64)
where
    T: Default + std::str::FromStr<Err = std::num::ParseIntError>,
{
    use std::num::IntErrorKind;
    match text.parse::<T>() {
        Ok(value) => (value, 0),
        Err(error) => {
            let kind = match error.kind() {
                IntErrorKind::Empty => 1,
                IntErrorKind::PosOverflow => 3,
                IntErrorKind::NegOverflow => 4,
                _ => 2,
            };
            (T::default(), kind)
        }
    }
}

#[inline]
pub fn exact_f64(value: i64) -> Option<f64> {
    let float = value as f64;
    // i64::MAX rounds up to 2^63, then saturates back to MAX on a Rust cast.
    (float < -(i64::MIN as f64) && float as i64 == value).then_some(float)
}

#[inline]
pub fn quotient(
    a: i64,
    b: i64,
    zero: &'static str,
    overflow: &'static str,
) -> Result<i64, &'static str> {
    if b == 0 {
        return Err(zero);
    }
    a.checked_div(b).ok_or(overflow)
}

#[inline]
pub fn remainder(
    a: i64,
    b: i64,
    zero: &'static str,
    overflow: &'static str,
) -> Result<i64, &'static str> {
    if b == 0 {
        return Err(zero);
    }
    a.checked_rem(b).ok_or(overflow)
}

pub fn write_line(value: std::fmt::Arguments<'_>, location: &str) -> Result<(), String> {
    use std::io::Write;
    writeln!(io::stdout().lock(), "{value}").map_err(|e| format!("{location}{e}"))
}

pub use vector_storage::ByteView;

#[inline]
pub fn string_entry_or_insert<'a, V>(
    map: &'a mut std::collections::HashMap<String, V>,
    key: &str,
    default: V,
) -> &'a mut V {
    match map.get_mut(key) {
        Some(value) => value,
        None => map.entry(key.to_owned()).or_insert(default),
    }
}

pub fn fixed_digits(n: i64) -> Result<usize, String> {
    u16::try_from(n)
        .map(usize::from)
        .map_err(|_| format!("digits must be between 0 and {}, received {n}", u16::MAX))
}

pub fn command_status<S: AsRef<str>>(program: &str, args: &[S]) -> (bool, bool, String) {
    match std::process::Command::new(program).args(args.iter().map(AsRef::as_ref)).status() {
        Ok(status) => (true, status.success(), status.to_string()),
        Err(error) => (false, false, error.to_string()),
    }
}

pub fn thread_id() -> i64 {
    use std::sync::atomic::{AtomicI64, Ordering};
    static NEXT: AtomicI64 = AtomicI64::new(1);
    thread_local! { static ID: i64 = NEXT.fetch_add(1, Ordering::Relaxed); }
    ID.with(|id| *id)
}
