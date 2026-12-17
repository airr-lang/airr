use super::{collections::Heap, owners::Owners};
use crate::value::{IoOp, Value};
use std::{
    ffi::OsString,
    fs::File,
    io::{self, BufRead, BufReader, Read, Write},
    sync::{Arc, Mutex},
};

#[derive(Clone, Default)]
pub struct CapturedOutput(Arc<Mutex<Vec<u8>>>);
impl CapturedOutput {
    pub fn bytes(&self) -> Vec<u8> {
        self.0.lock().unwrap().clone()
    }
}
impl Write for CapturedOutput {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0
            .lock()
            .map_err(|_| io::Error::other("output lock poisoned"))?
            .write(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Clone, Default)]
pub(super) struct Environment {
    args: Option<Vec<OsString>>,
    pub stdout: Option<CapturedOutput>,
}

#[derive(Default)]
pub struct Process {
    pub(super) env: Environment,
    pub exit_code: u8,
    pub(super) owners: Owners,
}

impl Process {
    pub fn capturing(output: CapturedOutput) -> Self {
        Self {
            env: Environment {
                stdout: Some(output),
                ..Default::default()
            },
            ..Default::default()
        }
    }
    pub(super) fn with_environment(env: Environment) -> Self {
        Self {
            env,
            ..Default::default()
        }
    }
    pub(super) fn worker(&mut self, input: &Value) -> Self {
        Self {
            env: self.env.clone(),
            owners: self.owners.transfer(input, 0),
            ..Default::default()
        }
    }
    pub fn script(args: Vec<OsString>) -> Self {
        Self {
            env: Environment {
                args: Some(args),
                ..Default::default()
            },
            ..Self::default()
        }
    }
}

pub struct Host<'a> {
    pub process: &'a mut Process,
    pub input: Option<&'a mut dyn BufRead>,
    pub output: &'a mut dyn Write,
    pub error: &'a mut dyn Write,
}

impl Host<'_> {
    fn with_input<T>(
        &mut self,
        id: u64,
        read: impl FnOnce(&mut dyn BufRead) -> io::Result<T>,
    ) -> io::Result<T> {
        if id == 0 {
            return match self.input.as_deref_mut() {
                Some(input) => read(input),
                None => read(&mut io::stdin().lock()),
            };
        }
        let mut file = self.process.owners.file(id).ok_or_else(closed)?;
        let shared_reader = file.reader.clone();
        let mut reader = shared_reader
            .lock()
            .map_err(|_| io::Error::other("buffered reader panicked"))?;
        // All duplicated descriptors share the same kernel cursor and unread bytes.
        // Attach this owner's descriptor only for the duration of this read.
        std::mem::swap(&mut reader.get_mut().0, &mut file.descriptor);
        let result = read(&mut *reader);
        std::mem::swap(&mut reader.get_mut().0, &mut file.descriptor);
        result
    }

    fn with_writer<T>(
        &mut self,
        id: u64,
        write: impl FnOnce(&mut dyn Write) -> io::Result<T>,
    ) -> io::Result<T> {
        match id {
            1 => write(self.output),
            2 => write(self.error),
            _ => {
                let mut file = self.process.owners.file(id).ok_or_else(closed)?;
                write(file.descriptor.as_mut().ok_or_else(closed)?)
            }
        }
    }

    pub(super) fn run(
        &mut self,
        op: IoOp,
        scope: usize,
        heap: &mut Heap,
        args: &[u64],
    ) -> Result<u64, String> {
        let result = (|| -> io::Result<u64> {
            Ok(match op {
                IoOp::Status => {
                    let super::buffers::Elements::Words(words) = heap.vector_data(args[1]) else {
                        unreachable!("checked string vector")
                    };
                    let argv: Vec<_> = words.iter()
                        .map(|&word| heap.borrow_string(word).expect("checked argument"))
                        .collect();
                    let (started, success, text) = crate::host_std::command_status(
                        heap.borrow_string(args[0]).expect("checked program"), &argv);
                    let message = heap.string(text);
                    heap.words(vec![u64::from(started), u64::from(success), message])
                }
                IoOp::OsStringText => {
                    let text = std::str::from_utf8(heap.borrow_bytes(args[0])).ok();
                    let valid = text.is_some();
                    let value = heap.string(text.unwrap_or_default().into());
                    heap.words(vec![u64::from(valid), value])
                }
                IoOp::Args | IoOp::ArgsOs => {
                    let args = self
                        .process
                        .env
                        .args
                        .get_or_insert_with(|| std::env::args_os().collect());
                    if op == IoOp::ArgsOs {
                        let words = args.iter().map(|arg| {
                            let bytes = heap.bytes(arg.as_encoded_bytes().to_vec());
                            heap.words(vec![bytes])
                        }).collect();
                        return Ok(heap.words(words));
                    }
                    let words = args
                        .iter()
                        .enumerate()
                        .map(|(i, arg)| {
                            arg.to_str()
                                .map(|s| heap.string(s.to_owned()))
                                .ok_or_else(|| {
                                    io::Error::new(
                                        io::ErrorKind::InvalidData,
                                        format!("argument {i} is not valid UTF-8"),
                                    )
                                })
                        })
                        .collect::<Result<_, _>>()?;
                    heap.words(words)
                }
                IoOp::SetExitCode => {
                    self.process.exit_code = u8::try_from(args[0] as i64)
                        .map_err(|_| io::Error::other("exit code must be in 0..=255"))?;
                    0
                }
                IoOp::Stdin => 0,
                IoOp::Stdout => 1,
                IoOp::Stderr => 2,
                IoOp::ReadToString => {
                    let path = heap.borrow_string(args[0]).expect("checked path");
                    let text = crate::host_std::read_to_string(path)?;
                    heap.string(text)
                }
                IoOp::ReadLines => {
                    let path = heap.borrow_string(args[0]).expect("checked path");
                    let lines =
                        crate::host_std::read_lines(path, args.get(1) != Some(&0), self.error)?;
                    let words = lines.into_iter().map(|line| heap.string(line)).collect();
                    heap.words(words)
                }
                IoOp::WriteText => {
                    crate::host_std::write_text(
                        heap.borrow_string(args[0]).expect("checked path"),
                        heap.borrow_string(args[1]).expect("checked text"),
                    )?;
                    0
                }
                IoOp::PathJoin | IoOp::PathWithFileName => {
                    let left = heap.borrow_string(args[0]).expect("checked path");
                    let right = heap.borrow_string(args[1]).expect("checked path");
                    let path = if op == IoOp::PathJoin {
                        crate::host_std::join(left, right)
                    } else {
                        crate::host_std::with_file_name(left, right)
                    };
                    heap.string(path)
                }
                IoOp::PathParent => {
                    let path =
                        crate::host_std::parent(heap.borrow_string(args[0]).expect("checked path"));
                    let exists = path.is_some();
                    let text = heap.string(path.unwrap_or_default().into());
                    heap.words(vec![u64::from(exists), text])
                }
                IoOp::Open | IoOp::Create => {
                    let path = heap.borrow_string(args[0]).expect("checked path");
                    let file = if op == IoOp::Open {
                        File::open(path)
                    } else {
                        File::create(path)
                    }
                    .map_err(|e| io::Error::new(e.kind(), format!("{path}: {e}")))?;
                    self.process.owners.open_file(
                        scope,
                        OpenFile {
                            descriptor: Some(file),
                            reader: Arc::new(Mutex::new(BufReader::new(ReadSource(None)))),
                        },
                    )
                }
                IoOp::TryClone => {
                    let original = self.process.owners.file(args[0]).ok_or_else(closed)?;
                    let file = original
                        .descriptor
                        .as_ref()
                        .expect("idle descriptor")
                        .try_clone()?;
                    let reader = original.reader.clone();
                    drop(original);
                    self.process.owners.open_file(
                        scope,
                        OpenFile {
                            descriptor: Some(file),
                            reader,
                        },
                    )
                }
                IoOp::Close => {
                    let file = self.process.owners.take_file(args[0]).ok_or_else(closed)?;
                    close_file(file.descriptor.expect("idle descriptor"))?;
                    0
                }
                IoOp::ReadChunk => {
                    let count = usize::try_from(args[1] as i64)
                        .map_err(|_| io::Error::other("read size must be non-negative"))?;
                    let bytes = self
                        .with_input(args[0], |input| crate::host_std::read_chunk(input, count))?;
                    heap.bytes(bytes)
                }
                IoOp::ReadLine => {
                    let mut line = String::new();
                    self.with_input(args[0], |reader| reader.read_line(&mut line))?;
                    heap.string(line)
                }
                IoOp::Write | IoOp::WriteAll => {
                    let bytes = heap.borrow_bytes(args[1]);
                    if op == IoOp::Write {
                        self.with_writer(args[0], |w| w.write(bytes))? as u64
                    } else {
                        self.with_writer(args[0], |w| w.write_all(bytes))?;
                        0
                    }
                }
                IoOp::Flush => {
                    self.with_writer(args[0], |w| w.flush())?;
                    0
                }
            })
        })();
        result.map_err(|e| e.to_string())
    }
}

pub(super) struct OpenFile {
    descriptor: Option<File>,
    reader: Arc<Mutex<BufReader<ReadSource>>>,
}

struct ReadSource(Option<File>);

impl Read for ReadSource {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        self.0
            .as_ref()
            .expect("descriptor attached for read")
            .read(bytes)
    }
}

fn closed() -> io::Error {
    io::Error::other("file has been closed")
}

#[cfg(windows)]
fn close_file(file: File) -> io::Result<()> {
    use std::os::windows::io::IntoRawHandle;
    use windows_sys::Win32::Foundation::CloseHandle;
    // SAFETY: into_raw_handle transfers ownership of this open file.
    if unsafe { CloseHandle(file.into_raw_handle()) } == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(unix)]
fn close_file(file: File) -> io::Result<()> {
    use std::os::fd::IntoRawFd;
    unsafe extern "C" {
        fn close(fd: std::ffi::c_int) -> std::ffi::c_int;
    }
    // SAFETY: into_raw_fd gives this call sole responsibility for closing fd.
    // Linux relinquishes the descriptor even on EINTR, so never retry close.
    if unsafe { close(file.into_raw_fd()) } == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}
