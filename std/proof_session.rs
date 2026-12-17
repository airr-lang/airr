//! Linux client for the scalar worker ABI. A session owns its subprocess
//! and permits only one outstanding request. No listener or shared files.
use super::{FRAME, invalid, request};
use rustix::event::{PollFd, PollFlags, Timespec, poll};
use std::{
    io::{self, Read, Write},
    net::Shutdown,
    os::{fd::OwnedFd, unix::net::UnixStream},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::atomic::{AtomicBool, Ordering},
    time::{Duration, Instant},
};

struct Worker {
    child: Child,
    stream: UnixStream,
}

impl Drop for Worker {
    fn drop(&mut self) {
        // Never block waiting for a stalled search to finish voluntarily.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct Deadline<'a> {
    start: Instant,
    timeout: Duration,
    cancelled: &'a AtomicBool,
}

impl Deadline<'_> {
    fn remaining(&self) -> io::Result<Duration> {
        if self.cancelled.load(Ordering::Acquire) {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                "proof search cancelled",
            ));
        }
        let left = self.timeout.saturating_sub(self.start.elapsed());
        if left.is_zero() {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "proof search timed out",
            ));
        }
        Ok(left)
    }
}

impl Worker {
    fn spawn(program: &Path) -> io::Result<Self> {
        let (stream, peer) = UnixStream::pair()?;
        stream.set_nonblocking(true)?;
        let child = Command::new(program)
            .stdin(Stdio::from(OwnedFd::from(peer.try_clone()?)))
            .stdout(Stdio::from(OwnedFd::from(peer)))
            .spawn()?;
        Ok(Self { child, stream })
    }

    fn exchange(&mut self, id: u64, arg: i64, deadline: &Deadline<'_>) -> io::Result<i64> {
        // A single, small request on an otherwise empty connection. Treat
        // backpressure as a failed exchange instead of blocking on a write.
        deadline.remaining()?;
        self.stream.write_all(format!("{id} {arg}\n").as_bytes())?;
        let mut frame = [0; FRAME];
        let mut len = 0;
        loop {
            let left = deadline.remaining()?.min(Duration::from_millis(5));
            let timeout = Timespec::try_from(left).unwrap();
            let mut fds = [PollFd::new(&self.stream, PollFlags::IN)];
            match poll(&mut fds, Some(&timeout)) {
                Ok(0) | Err(rustix::io::Errno::INTR) => continue,
                Err(e) => return Err(e.into()),
                Ok(_) => {}
            }
            let n = match self.stream.read(&mut frame[len..]) {
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::Interrupted | io::ErrorKind::WouldBlock
                    ) =>
                {
                    continue;
                }
                other => other?,
            };
            if n == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "proof worker disconnected",
                ));
            }
            len += n;
            if frame[len - 1] == b'\n' {
                break;
            }
            if len == FRAME {
                return Err(invalid());
            }
        }
        deadline.remaining()?;
        let line = std::str::from_utf8(&frame[..len - 1]).map_err(|_| invalid())?;
        let (header, code) = line.rsplit_once(' ').ok_or_else(invalid)?;
        if request(header)? != (id, arg) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "mismatched proof search response",
            ));
        }
        if let Some(status) = self.child.try_wait()? {
            return Err(io::Error::other(format!("proof worker exited: {status}")));
        }
        code.parse().map_err(|_| invalid())
    }
}

/// A lazily started executable produced by `airr build --emit=proof-worker`.
/// The program must be explicitly trusted to run as the current user.
/// Responses are untrusted data and the caller supplies the CPU checker.
pub struct Session {
    program: PathBuf,
    worker: Option<Worker>,
    last_id: u64,
}

impl Drop for Session {
    fn drop(&mut self) {
        // A healthy worker can release its runtime on EOF. Failed requests
        // drop Worker directly so cancellation never waits for this grace period.
        if let Some(worker) = &mut self.worker
            && worker.stream.shutdown(Shutdown::Write).is_ok()
        {
            let start = Instant::now();
            while matches!(worker.child.try_wait(), Ok(None))
                && start.elapsed() < Duration::from_millis(100)
            {
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    }
}

impl Session {
    pub fn new(program: impl Into<PathBuf>) -> Self {
        Self {
            program: program.into(),
            worker: None,
            last_id: 0,
        }
    }

    /// The process ID is useful for observing reuse and restarts.
    pub fn pid(&self) -> Option<u32> {
        self.worker.as_ref().map(|w| w.child.id())
    }

    /// The timeout includes startup and verification. The local checker
    /// should be bounded: it runs synchronously and cannot be preempted.
    /// No implicit retries. After a failure the next call uses a new socket,
    /// process and request number. An old answer can never close a new goal.
    pub fn search<T>(
        &mut self,
        arg: i64,
        timeout: Duration,
        cancelled: &AtomicBool,
        check: impl FnOnce(i64, i64) -> io::Result<T>,
    ) -> io::Result<T> {
        let deadline = Deadline {
            start: Instant::now(),
            timeout,
            cancelled,
        };
        deadline.remaining()?;
        self.last_id = self
            .last_id
            .checked_add(1)
            .ok_or_else(|| io::Error::other("exhausted proof search request IDs"))?;
        let mut worker = match self.worker.take() {
            Some(worker) => worker,
            None => Worker::spawn(&self.program)?,
        };
        let candidate = worker.exchange(self.last_id, arg, &deadline)?;
        deadline.remaining()?;
        let checked = check(arg, candidate)?;
        deadline.remaining()?;
        self.worker = Some(worker);
        Ok(checked)
    }
}
