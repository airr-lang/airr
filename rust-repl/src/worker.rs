use crate::deps::Dependencies;
use crate::toolchain::Toolchain;
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{Read, Write};
#[cfg(windows)]
pub(crate) use std::net::TcpStream as Channel;
#[cfg(unix)]
pub(crate) use std::os::unix::net::UnixStream as Channel;
use std::path::Path;
use std::process::{Child, Command, Stdio};

pub(crate) struct Worker {
    child: Child,
    control: Channel,
    output: File,
    errors: File,
}
pub(crate) struct Reply {
    pub(crate) types: BTreeMap<u64, String>,
    pub(crate) error: Option<String>,
    pub(crate) output: String,
    pub(crate) stderr: String,
    pub(crate) result: Option<String>,
    pub(crate) metadata: String,
}
impl Worker {
    pub(crate) fn command(tc: &Toolchain, deps: &Dependencies, dir: &Path) -> Result<Command> {
        let search_path = if cfg!(windows) {
            "PATH"
        } else if cfg!(target_os = "macos") {
            "DYLD_LIBRARY_PATH"
        } else {
            "LD_LIBRARY_PATH"
        };
        let libs = std::env::join_paths(
            [dir, &tc.runtime, &tc.libs]
                .into_iter()
                .map(Path::to_owned)
                .chain(deps.dirs().cloned())
                .chain(
                    std::env::var_os(search_path)
                        .iter()
                        .flat_map(std::env::split_paths),
                ),
        )?;
        let mut command = Command::new(
            tc.runtime
                .join("worker")
                .with_extension(std::env::consts::EXE_EXTENSION),
        );
        command.arg(dir).current_dir(&tc.cwd).env(search_path, libs);
        Ok(command)
    }

    pub(crate) fn start(tc: &Toolchain, deps: &Dependencies, dir: &Path) -> Result<Self> {
        let path = dir.join("output");
        let file = File::create(&path)?;
        let errors = dir.join("stderr");
        let mut command = Self::command(tc, deps, dir)?;
        command.stdout(file).stderr(File::create(&errors)?);
        let (child, control) =
            spawn_worker(&mut command, None).context("starting the session worker")?;
        let mut this = Self {
            child,
            control,
            output: File::open(&path)?,
            errors: File::open(&errors)?,
        };
        ensure!(this.receive()? == "ready", "worker handshake failed");
        Ok(this)
    }

    fn read(file: &mut File) -> String {
        let mut bytes = Vec::new();
        let _ = file.read_to_end(&mut bytes);
        String::from_utf8_lossy(&bytes).into_owned()
    }

    fn receive(&mut self) -> Result<String> {
        let mut len = [0u8; 8];
        if let Err(e) = self.control.read_exact(&mut len) {
            bail!(
                "execution process ended ({e})\n{}{}",
                Self::read(&mut self.output),
                Self::read(&mut self.errors)
            );
        }
        let n = u64::from_le_bytes(len);
        ensure!(n < 64 * 1024 * 1024, "invalid worker response");
        let mut reply = vec![0; n as usize];
        self.control.read_exact(&mut reply)?;
        Ok(String::from_utf8(reply)?)
    }

    pub(crate) fn execute(&mut self, id: u64, parameters: &[u64]) -> Result<Reply> {
        let mut request = id.to_string();
        for value in parameters {
            use std::fmt::Write;
            write!(request, " {value}").unwrap();
        }
        writeln!(self.control, "{request}")?;
        let message = self.receive()?;
        let output = Self::read(&mut self.output);
        let stderr = Self::read(&mut self.errors);
        if let Some(reason) = message.strip_prefix("reject\n") {
            return Err(crate::Rejected(format!("{output}{stderr}{reason}")).into());
        }
        let mut types = BTreeMap::new();
        let mut rest = message.as_str();
        while !rest.starts_with('\n') {
            let (line, next) = rest.split_once('\n').context("malformed slot list")?;
            let (id, ty) = line.split_once('\t').context("invalid slot")?;
            types.insert(id.parse()?, ty.to_owned());
            rest = next;
        }
        fn field(rest: &str) -> Result<(&str, &str)> {
            let (size, payload) = rest.split_once('\n').context("missing field size")?;
            payload
                .split_at_checked(size.parse()?)
                .context("invalid field size")
        }
        let (metadata, rest) = field(&rest[1..])?;
        let (result, reason) = field(rest)?;
        Ok(Reply {
            output,
            stderr,
            metadata: metadata.to_owned(),
            result: (!result.is_empty()).then(|| result.to_owned()),
            types,
            error: (!reason.is_empty()).then(|| reason.to_owned()),
        })
    }
}
impl Drop for Worker {
    fn drop(&mut self) {
        let _ = writeln!(self.control, "quit");
        let _ = self.child.wait();
    }
}

#[cfg(unix)]
pub(crate) fn spawn_worker(command: &mut Command, _: Option<u64>) -> Result<(Child, Channel)> {
    use std::os::fd::OwnedFd;
    let (parent, worker) = Channel::pair()?;
    let child = command.stdin(Stdio::from(OwnedFd::from(worker))).spawn();
    // Closing the parent copy ensures a crashed worker produces EOF.
    command.stdin(Stdio::null());
    Ok((child?, parent))
}

#[cfg(windows)]
fn limit_memory(child: &Child, bytes: u64) -> Result<()> {
    use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
    use windows_sys::Win32::System::JobObjects::*;
    let mut limits = JOBOBJECT_EXTENDED_LIMIT_INFORMATION::default();
    limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_PROCESS_MEMORY;
    limits.ProcessMemoryLimit = bytes.try_into()?;
    // SAFETY: The job has default security, no name and one owned handle.
    // The limit struct and child handle are live throughout both calls.
    unsafe {
        let handle = CreateJobObjectW(std::ptr::null(), std::ptr::null());
        if handle.is_null() {
            return Err(std::io::Error::last_os_error().into());
        }
        let job = OwnedHandle::from_raw_handle(handle);
        if SetInformationJobObject(
            job.as_raw_handle(),
            JobObjectExtendedLimitInformation,
            (&limits as *const JOBOBJECT_EXTENDED_LIMIT_INFORMATION).cast(),
            size_of_val(&limits) as u32,
        ) == 0
            || AssignProcessToJobObject(job.as_raw_handle(), child.as_raw_handle()) == 0
        {
            return Err(std::io::Error::last_os_error().into());
        }
    }
    // The assigned process keeps the job alive until it exits.
    Ok(())
}

#[cfg(windows)]
pub(crate) fn spawn_worker(command: &mut Command, memory: Option<u64>) -> Result<(Child, Channel)> {
    use std::net::{Ipv4Addr, TcpListener};
    use std::time::{Duration, Instant};
    // A loopback stream supports the same per-call deadlines as UnixStream.
    // Only the child receives the one-time token through its private stdin.
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?;
    listener.set_nonblocking(true)?;
    let mut token = [0u8; 32];
    getrandom::fill(&mut token).map_err(|e| anyhow::anyhow!("{e}"))?;
    let mut child = command.stdin(Stdio::piped()).spawn()?;
    let mut connect = || -> Result<Channel> {
        if let Some(bytes) = memory {
            limit_memory(&child, bytes)?;
        }
        let mut stdin = child.stdin.take().context("missing worker stdin")?;
        stdin.write_all(&listener.local_addr()?.port().to_le_bytes())?;
        stdin.write_all(&token)?;
        drop(stdin);
        let start = Instant::now();
        let mut stream = loop {
            match listener.accept() {
                Ok((stream, _)) => break stream,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                Err(e) => return Err(e.into()),
            }
            if let Some(status) = child.try_wait()? {
                bail!("worker exited during startup ({status})");
            }
            ensure!(
                start.elapsed() < Duration::from_secs(10),
                "worker startup timed out"
            );
            std::thread::sleep(Duration::from_millis(5));
        };
        stream.set_nonblocking(false)?;
        stream.set_read_timeout(Some(Duration::from_secs(5)))?;
        let mut actual = [0u8; 32];
        stream.read_exact(&mut actual)?;
        ensure!(actual == token, "invalid worker handshake");
        stream.set_read_timeout(None)?;
        stream.set_nodelay(true)?;
        Ok(stream)
    };
    match connect() {
        Ok(stream) => Ok((child, stream)),
        Err(error) => {
            let _ = child.kill();
            let _ = child.wait();
            Err(error)
        }
    }
}
