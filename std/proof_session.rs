//! Linux client for proof workers. A session owns its subprocess
//! and permits only one outstanding request. No listener or shared files.
use super::{FRAME, MAX_MESSAGE_BYTES, SearchReply, bytes, invalid, request, vector};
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

    // Retry interrupted syscalls, but always propagate cancellation from the
    // deadline. Both directions can block for a multi-frame request.
    fn transfer(
        &mut self,
        direction: PollFlags,
        deadline: &Deadline<'_>,
        mut attempt: impl FnMut(&mut UnixStream) -> io::Result<usize>,
    ) -> io::Result<usize> {
        loop {
            deadline.remaining()?;
            match attempt(&mut self.stream) {
                Ok(0) => {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "proof worker disconnected",
                    ));
                }
                Ok(n) => return Ok(n),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
                Err(e) => return Err(e),
            }
            let left = deadline.remaining()?.min(Duration::from_millis(5));
            let timeout = Timespec::try_from(left).unwrap();
            let mut fds = [PollFd::new(&self.stream, direction)];
            match poll(&mut fds, Some(&timeout)) {
                Ok(0) | Err(rustix::io::Errno::INTR) => continue,
                Err(e) => return Err(e.into()),
                Ok(_) => {}
            }
        }
    }

    fn send(&mut self, mut data: &[u8], deadline: &Deadline<'_>) -> io::Result<()> {
        while !data.is_empty() {
            let n = self.transfer(PollFlags::OUT, deadline, |s| s.write(data))?;
            data = &data[n..];
        }
        Ok(())
    }

    fn receive(&mut self, mut data: &mut [u8], deadline: &Deadline<'_>) -> io::Result<()> {
        while !data.is_empty() {
            let n = self.transfer(PollFlags::IN, deadline, |s| s.read(data))?;
            data = &mut data[n..];
        }
        Ok(())
    }

    fn idle(&mut self, deadline: &Deadline<'_>) -> io::Result<()> {
        deadline.remaining()?;
        if let Some(status) = self.child.try_wait()? {
            return Err(io::Error::other(format!("proof worker exited: {status}")));
        }
        // Only one request may be outstanding. Reject queued trailing data.
        match self.stream.read(&mut [0]) {
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => Ok(()),
            Err(e) => Err(e),
            Ok(_) => Err(invalid()),
        }
    }

    fn exchange<'a>(
        &mut self,
        message: &str,
        frame: &'a mut [u8],
        deadline: &Deadline<'_>,
    ) -> io::Result<&'a str> {
        self.send(message.as_bytes(), deadline)?;
        let mut len = 0;
        loop {
            len += self.transfer(PollFlags::IN, deadline, |s| s.read(&mut frame[len..]))?;
            if frame[len - 1] == b'\n' {
                break;
            }
            if len == frame.len() {
                return Err(invalid());
            }
        }
        self.idle(deadline)?;
        std::str::from_utf8(&frame[..len - 1]).map_err(|_| invalid())
    }
}

/// A lazily started proof worker executable.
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
        self.with_worker(timeout, cancelled, |worker, id, deadline| {
            let mut frame = [0; FRAME];
            let line = worker.exchange(&format!("{id} {arg}\n"), &mut frame, deadline)?;
            let (header, code) = line.rsplit_once(' ').ok_or_else(invalid)?;
            if request(header)? != (id, arg) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "mismatched proof search response",
                ));
            }
            check(arg, code.parse().map_err(|_| invalid())?)
        })
    }

    /// Return untrusted integers bound to this request. The caller must
    /// reconstruct and verify a proof against the original goal.
    pub fn search_vector(
        &mut self,
        input: &[i64],
        timeout: Duration,
        cancelled: &AtomicBool,
    ) -> io::Result<Vec<i64>> {
        self.with_worker(timeout, cancelled, |worker, id, deadline| {
            let mut frame = [0; vector::FRAME];
            let line = worker.exchange(&vector::encode(id, input)?, &mut frame, deadline)?;
            let (reply_id, values) = vector::decode(line)?;
            if reply_id != id {
                return Err(invalid());
            }
            Ok(values)
        })
    }

    /// Exchange opaque v2 bytes. The local reply limit can only tighten the
    /// wire limit. A miss or unsupported format leaves a healthy session open.
    pub fn search_bytes(
        &mut self,
        format: u32,
        input: &[u8],
        max_reply_bytes: usize,
        timeout: Duration,
        cancelled: &AtomicBool,
    ) -> io::Result<SearchReply> {
        self.search_decoded(format, input, max_reply_bytes, timeout, cancelled, |r| {
            r.read_remaining()
        })
    }

    /// Decode one candidate incrementally. The decoder only runs on a
    /// candidate. A short read, trailing bytes, decoder error or expired
    /// deadline discards both the result and the worker.
    pub fn search_decoded<T>(
        &mut self,
        format: u32,
        input: &[u8],
        max_reply_bytes: usize,
        timeout: Duration,
        cancelled: &AtomicBool,
        decode: impl FnOnce(&mut super::CandidateReader<'_>) -> io::Result<T>,
    ) -> io::Result<SearchReply<T>> {
        if format == 0 || input.len() > MAX_MESSAGE_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid proof search format or request size",
            ));
        }
        self.with_worker(timeout, cancelled, |worker, id, deadline| {
            let request = bytes::Message {
                id,
                format,
                kind: bytes::REQUEST,
            };
            worker.idle(deadline)?;
            request.send(input, |buf| worker.send(buf, deadline))?;
            let reply = bytes::reply(
                request,
                max_reply_bytes,
                |buf| worker.receive(buf, deadline),
                decode,
            )?;
            worker.idle(deadline)?;
            Ok(reply)
        })
    }

    fn with_worker<T>(
        &mut self,
        timeout: Duration,
        cancelled: &AtomicBool,
        action: impl FnOnce(&mut Worker, u64, &Deadline<'_>) -> io::Result<T>,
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
        let checked = action(&mut worker, self.last_id, &deadline)?;
        deadline.remaining()?;
        self.worker = Some(worker);
        Ok(checked)
    }
}
