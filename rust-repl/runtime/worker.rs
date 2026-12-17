//! One process per session, compiled with the same toolchain as the cells.
use repl_store::{Store, wire};
use std::env::consts::{DLL_EXTENSION, DLL_PREFIX};
#[cfg(unix)]
use std::ffi::{CStr, c_char};
use std::ffi::{CString, c_int, c_void};
#[cfg(unix)]
use std::fs::File as Channel;
use std::io::{self, BufRead, BufReader, Write};
#[cfg(windows)]
use std::net::TcpStream as Channel;
#[cfg(unix)]
use std::os::fd::{AsFd, AsRawFd};
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

#[cfg(unix)]
#[cfg_attr(target_os = "linux", link(name = "dl"))]
unsafe extern "C" {
    fn dlopen(name: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
    fn dup2(old: c_int, new: c_int) -> c_int;
}

unsafe extern "C" {
    fn signal(sig: c_int, handler: extern "C" fn(c_int)) -> usize;
    fn _exit(status: c_int) -> !;
}

static EXECUTING: AtomicBool = AtomicBool::new(false);

extern "C" fn interrupt(_: c_int) {
    if EXECUTING.load(Ordering::Relaxed) {
        // SAFETY: _exit is async-signal-safe. An interrupted Rust cell may
        // have moved live values, so the parent must discard this session.
        unsafe { _exit(130) }
    }
}

type Entry = extern "C" fn(&mut Store) -> u32;

#[cfg(unix)]
fn loader_error() -> String {
    // SAFETY: dlerror returns a null pointer or a thread-local C string valid
    // through this immediate copy before any other dynamic-loader operation.
    unsafe {
        let p = dlerror();
        if p.is_null() {
            "missing cell entry".into()
        } else {
            CStr::from_ptr(p).to_string_lossy().into_owned()
        }
    }
}

#[cfg(unix)]
fn symbol(path: &Path, symbol: &str) -> Result<*mut c_void, String> {
    let name = CString::new(path.as_os_str().as_bytes()).unwrap();
    let symbol = CString::new(symbol).unwrap();
    // Darwin defines RTLD_LOCAL as 4, Linux as 0.
    let local = if cfg!(target_os = "macos") { 4 } else { 0 };
    // SAFETY: The parent compiles trusted Rust source to a unique file in
    // this private directory and supplies exactly this C entry signature.
    // Flags are RTLD_NOW | RTLD_LOCAL. Keep every handle loaded
    // until process exit, including while stored trait objects are dropped.
    unsafe {
        let handle = dlopen(name.as_ptr(), 2 | local);
        if handle.is_null() {
            return Err(loader_error());
        }
        let addr = dlsym(handle, symbol.as_ptr());
        if addr.is_null() {
            return Err(loader_error());
        }
        Ok(addr)
    }
}

#[cfg(windows)]
fn symbol(path: &Path, symbol: &str) -> Result<*mut c_void, String> {
    use std::os::windows::ffi::OsStrExt;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn LoadLibraryW(path: *const u16) -> *mut c_void;
        fn GetProcAddress(module: *mut c_void, name: *const u8) -> *mut c_void;
    }
    let path: Vec<u16> = path.as_os_str().encode_wide().chain([0]).collect();
    let symbol = CString::new(symbol).unwrap();
    // SAFETY: Both strings are terminated and live for these calls. We keep
    // the module loaded for all stored values and entry point invocations.
    unsafe {
        let handle = LoadLibraryW(path.as_ptr());
        if handle.is_null() {
            return Err(io::Error::last_os_error().to_string());
        }
        let addr = GetProcAddress(handle, symbol.as_ptr().cast());
        if addr.is_null() {
            return Err(io::Error::last_os_error().to_string());
        }
        Ok(addr)
    }
}

fn load(dir: &Path, id: u64) -> Result<Entry, String> {
    let addr = symbol(
        &dir.join(format!("{DLL_PREFIX}cell_{id}.{DLL_EXTENSION}")),
        "__repl_eval",
    )?;
    // SAFETY: Session::source generates this signature with the same toolchain.
    Ok(unsafe { std::mem::transmute::<*mut c_void, Entry>(addr) })
}

fn run_module(dir: &Path, mut channel: Channel) -> io::Result<()> {
    type Dispatch = extern "C" fn(u32, &mut Vec<u8>) -> u32;
    let addr = match symbol(
        &dir.join(format!("{DLL_PREFIX}module"))
            .with_extension(DLL_EXTENSION),
        "__repl_call",
    ) {
        Ok(addr) => addr,
        Err(error) => return wire::send(channel, wire::REJECT, error.as_bytes()),
    };
    // SAFETY: The module and worker share a toolchain and dynamic standard
    // library. The generated entry borrows the buffer only during each call.
    let dispatch = unsafe { std::mem::transmute::<*mut c_void, Dispatch>(addr) };
    wire::send(&mut channel, wire::OK, &[])?;
    let mut bytes = Vec::new();
    loop {
        let index = wire::receive(&mut channel, &mut bytes)?;
        EXECUTING.store(true, Ordering::Relaxed);
        let status = dispatch(index, &mut bytes);
        EXECUTING.store(false, Ordering::Relaxed);
        wire::send(&mut channel, status, &bytes)?;
        if status == wire::PANIC {
            return Ok(());
        }
    }
}

fn send(channel: &mut Channel, data: &str) -> io::Result<()> {
    io::stdout().flush()?;
    io::stderr().flush()?;
    channel.write_all(&(data.len() as u64).to_le_bytes())?;
    channel.write_all(data.as_bytes())
}

#[cfg(unix)]
fn connect() -> io::Result<Channel> {
    // Separate control messages from user output and prevent user code
    // reading stdin from consuming the next evaluation request.
    let channel = Channel::from(io::stdin().as_fd().try_clone_to_owned()?);
    let null = Channel::open("/dev/null")?;
    // SAFETY: null is open and the control socket has already been duplicated.
    // This single-threaded startup code owns the child's fd 0.
    if unsafe { dup2(null.as_raw_fd(), 0) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(channel)
}

#[cfg(windows)]
fn connect() -> io::Result<Channel> {
    use std::io::Read;
    let mut info = [0u8; 34];
    io::stdin().read_exact(&mut info)?;
    let port = u16::from_le_bytes([info[0], info[1]]);
    let mut stream = Channel::connect((std::net::Ipv4Addr::LOCALHOST, port))?;
    stream.set_nodelay(true)?;
    stream.write_all(&info[2..])?;
    Ok(stream)
}

fn main() -> io::Result<()> {
    // SAFETY: this single-purpose worker installs an async-signal-safe
    // handler for SIGINT (2) before opening the control channel.
    if unsafe { signal(2, interrupt) } == usize::MAX {
        return Err(io::Error::last_os_error());
    }
    let dir = std::env::args_os().nth(1).unwrap();
    let mut channel = connect()?;
    if std::env::args_os().nth(2).as_deref() == Some(std::ffi::OsStr::new("--module")) {
        return run_module(Path::new(&dir), channel);
    }
    let mut store = Store::default();
    let mut entries = std::collections::BTreeMap::new();
    send(&mut channel, "ready")?;
    for request in BufReader::new(channel.try_clone()?).lines() {
        let line = request?;
        if line == "quit" {
            break;
        }
        let mut fields = line.split_ascii_whitespace();
        let id = fields
            .next()
            .unwrap()
            .parse::<u64>()
            .expect("invalid cell number");
        store.parameters.clear();
        store
            .parameters
            .extend(fields.map(|s| s.parse::<u64>().expect("invalid scalar")));
        EXECUTING.store(true, Ordering::Relaxed);
        let entry = match entries.entry(id) {
            std::collections::btree_map::Entry::Occupied(slot) => *slot.get(),
            std::collections::btree_map::Entry::Vacant(slot) => match load(Path::new(&dir), id) {
                Ok(f) => *slot.insert(f),
                Err(e) => {
                    EXECUTING.store(false, Ordering::Relaxed);
                    send(&mut channel, &format!("reject\n{e}"))?;
                    continue;
                }
            },
        };
        let status = entry(&mut store);
        EXECUTING.store(false, Ordering::Relaxed);
        if status != 0 {
            send(
                &mut channel,
                "reject\nstored type does not match the generated binding",
            )?;
            continue;
        }
        let mut reply = String::new();
        for (id, name) in store.types() {
            reply.push_str(&format!("{id}\t{name}\n"));
        }
        reply.push('\n');
        for field in [&mut store.metadata, &mut store.result] {
            reply.push_str(&format!("{}\n", field.len()));
            reply.push_str(&std::mem::take(field));
        }
        if let Some(error) = store.error.take() {
            reply.push_str(&error);
        }
        send(&mut channel, &reply)?;
    }
    drop(store);
    Ok(())
}
