//! Compile trusted Rust once and invoke its functions from another process.
use crate::{
    deps::Dependencies,
    toolchain::{Toolchain, checked},
    wire::{self, Wire},
    worker::{Channel, Worker, spawn_worker},
};
use anyhow::{Context, Result, bail, ensure};
use quote::quote;
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Read, Write},
    marker::PhantomData,
    process::{Child, Command, Stdio},
    sync::Mutex,
    time::{Duration, Instant},
};
use tempfile::TempDir;

/// Applies to execution, including the protocol round trip. Compilation
/// and dependency builds run separately. Use only with trusted Rust code.
#[derive(Clone, Copy, Debug)]
pub struct CallLimits {
    pub timeout: Duration,
    /// Worker address space on Unix or committed process memory on Windows.
    pub memory_bytes: u64,
}

impl Default for CallLimits {
    fn default() -> Self {
        Self {
            timeout: Duration::from_secs(5),
            memory_bytes: 512 * 1024 * 1024,
        }
    }
}

/// Failures of the call itself. A function's own `Result<T, E>` is carried
/// inside a successful call, so frontends can keep their domain diagnostics.
#[derive(Debug)]
pub enum CallError {
    Rejected(String),
    Panic(String),
    Timeout(Duration),
    WorkerLost(String),
}

impl std::fmt::Display for CallError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Rejected(message) => f.write_str(message),
            Self::Panic(message) => write!(f, "panic: {message}"),
            Self::Timeout(duration) => write!(f, "call timed out after {duration:?}"),
            Self::WorkerLost(message) => write!(f, "module worker lost: {message}"),
        }
    }
}

impl std::error::Error for CallError {}

/// One compiled library and its own execution process. Calls are serialized.
/// The module can outlive the session and is independent of interactive resets.
pub struct Module {
    functions: BTreeMap<String, u32>,
    runner: Mutex<Runner>,
    _dir: TempDir,
}

/// A reusable entry in a [Module]. Use `()` for no arguments, a single
/// value for one argument and a tuple for multiple arguments.
pub struct Function<'m, A, R> {
    module: &'m Module,
    index: u32,
    name: &'m str,
    signature: PhantomData<fn(A) -> R>,
}

fn exports(source: &str) -> Result<(BTreeMap<String, u32>, String)> {
    let file = syn::parse_file(source).context("parsing module")?;
    let mut names = BTreeMap::new();
    let mut arms = Vec::new();
    for item in &file.items {
        let syn::Item::Fn(function) = item else {
            continue;
        };
        if !matches!(function.vis, syn::Visibility::Public(_)) {
            continue;
        }
        let sig = &function.sig;
        let name = &sig.ident;
        ensure!(
            sig.generics.params.is_empty()
                && sig.asyncness.is_none()
                && sig.unsafety.is_none()
                && sig.variadic.is_none(),
            "{name} must be a concrete, safe, synchronous function"
        );
        let index = u32::try_from(names.len())?;
        ensure!(
            names.insert(name.to_string(), index).is_none(),
            "duplicate export {name}"
        );
        let mut types = Vec::new();
        for arg in &sig.inputs {
            let syn::FnArg::Typed(arg) = arg else {
                bail!("unexpected receiver in {name}")
            };
            types.push(&arg.ty);
        }
        let call = match types.as_slice() {
            [] => quote! { |(): ()| self::#name() },
            [ty] => quote! { |args: #ty| self::#name(args) },
            _ => {
                let indices = (0..types.len()).map(syn::Index::from);
                quote! { |args: (#(#types,)*)| self::#name(#(args.#indices),*) }
            }
        };
        arms.push(quote! { #index => ::repl_store::invoke(bytes, #call), });
    }
    ensure!(!names.is_empty(), "module requires at least one pub fn");
    let entry = quote! {
        #[unsafe(no_mangle)]
        pub extern "C" fn __repl_call(index: u32, bytes: &mut ::std::vec::Vec<u8>) -> u32 {
            match index {
                #(#arms)*
                _ => ::repl_store::wire::REJECT,
            }
        }
    };
    Ok((names, entry.to_string()))
}

impl Module {
    pub(crate) fn build(
        tc: &Toolchain,
        deps: &Dependencies,
        source: &str,
        limits: CallLimits,
    ) -> Result<Self> {
        ensure!(
            !limits.timeout.is_zero() && Instant::now().checked_add(limits.timeout).is_some(),
            "invalid call timeout"
        );
        ensure!(limits.memory_bytes > 0, "invalid worker memory limit");
        tc.verify()?;
        let (functions, entry) = exports(source)?;
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("module.rs");
        fs::write(&path, format!("{source}\n{}\n{entry}\n", deps.prelude()))?;
        let mut compiler = tc.compiler();
        deps.configure(&mut compiler);
        checked(
            compiler
                .arg("--crate-type=cdylib")
                .arg("--out-dir")
                .arg(dir.path())
                .arg("--extern")
                .arg(tc.store_arg())
                .arg(path),
        )?;

        let mut command = Worker::command(tc, deps, dir.path())?;
        command
            .arg("--module")
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            let memory = libc::rlimit {
                rlim_cur: limits.memory_bytes,
                rlim_max: limits.memory_bytes,
            };
            // SAFETY: Runs between fork and exec. Only setrlimit and errno access
            // are used here, with a live copy of the limit in the child.
            unsafe {
                command.pre_exec(move || {
                    if libc::setrlimit(libc::RLIMIT_AS, &memory) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
        }
        let mut runner = Runner {
            command,
            memory: limits.memory_bytes,
            timeout: limits.timeout,
            process: None,
        };
        runner.start()?;
        Ok(Self {
            functions,
            runner: Mutex::new(runner),
            _dir: dir,
        })
    }

    /// Resolve a name locally. Each call checks both types in the worker
    /// before running the function, even for empty arrays and unit results.
    pub fn function<A: Wire, R: Wire>(&self, name: &str) -> Result<Function<'_, A, R>> {
        let (name, &index) = self
            .functions
            .get_key_value(name)
            .with_context(|| format!("unknown module function {name}"))?;
        Ok(Function {
            module: self,
            index,
            name,
            signature: PhantomData,
        })
    }
}

impl<A: Wire, R: Wire> Function<'_, A, R> {
    /// Call without invoking rustc. After process loss the next call starts
    /// a fresh worker with the same library. A failed call is never replayed.
    pub fn call(&self, args: A) -> Result<R, CallError> {
        let mut bytes = wire::signature::<A, R>();
        args.encode(&mut bytes)
            .map_err(|e| CallError::Rejected(e.to_string()))?;
        if bytes.len() > wire::MAX_BYTES {
            return Err(CallError::Rejected("message exceeds byte limit".into()));
        }
        let mut runner = self.module.runner.lock().expect("module lock poisoned");
        runner.exchange(self.index, &mut bytes)?;
        drop(runner);
        wire::decode(&bytes).map_err(|e| CallError::Rejected(format!("{} result: {e}", self.name)))
    }
}

struct Runner {
    command: Command,
    memory: u64,
    timeout: Duration,
    process: Option<Process>,
}

struct Process {
    child: Child,
    socket: Channel,
}

impl Drop for Process {
    fn drop(&mut self) {
        // A timed-out call may never reach the request loop again.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Runner {
    fn start(&mut self) -> Result<()> {
        let (child, socket) = spawn_worker(&mut self.command, Some(self.memory))?;
        let process = Process { child, socket };
        let mut reply = Vec::new();
        let status = wire::receive(Deadline::new(&process.socket, self.timeout), &mut reply)
            .context("starting module worker")?;
        ensure!(
            status == wire::OK,
            "loading module: {}",
            String::from_utf8_lossy(&reply)
        );
        self.process = Some(process);
        Ok(())
    }

    fn exchange(&mut self, index: u32, bytes: &mut Vec<u8>) -> Result<(), CallError> {
        if self.process.is_none() {
            self.start()
                .map_err(|e| CallError::WorkerLost(format!("{e:#}")))?;
        }
        // Only put a worker back after receiving a complete, valid response.
        let process = self.process.take().unwrap();
        let mut stream = Deadline::new(&process.socket, self.timeout);
        let reply =
            wire::send(&mut stream, index, bytes).and_then(|_| wire::receive(&mut stream, bytes));
        match reply {
            Ok(wire::OK) => self.process = Some(process),
            Ok(wire::REJECT) => {
                self.process = Some(process);
                return Err(CallError::Rejected(
                    String::from_utf8_lossy(bytes).into_owned(),
                ));
            }
            Ok(wire::PANIC) => {
                return Err(CallError::Panic(
                    String::from_utf8_lossy(bytes).into_owned(),
                ));
            }
            Ok(_) => return Err(CallError::WorkerLost("invalid worker response".into())),
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
                ) =>
            {
                return Err(CallError::Timeout(self.timeout));
            }
            Err(e) => return Err(CallError::WorkerLost(e.to_string())),
        }
        Ok(())
    }
}

// One wall-clock deadline covers partial reads and writes, including payloads
// larger than the Unix socket buffer.
struct Deadline<'a> {
    socket: &'a Channel,
    end: Instant,
}

impl<'a> Deadline<'a> {
    fn new(socket: &'a Channel, timeout: Duration) -> Self {
        Self {
            socket,
            end: Instant::now() + timeout,
        }
    }

    fn remaining(&self) -> io::Result<Duration> {
        self.end
            .checked_duration_since(Instant::now())
            .filter(|t| !t.is_zero())
            .ok_or(io::ErrorKind::TimedOut.into())
    }
}

impl Read for Deadline<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.socket.set_read_timeout(Some(self.remaining()?))?;
        self.socket.read(buf)
    }
}

impl Write for Deadline<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.socket.set_write_timeout(Some(self.remaining()?))?;
        self.socket.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
