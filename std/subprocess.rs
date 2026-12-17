//! Synchronous commands for std.python.subprocess. Arguments never pass through a shell.
use std::fs::File;
use std::io::{self, Read, Seek};
#[cfg(unix)]
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

fn wait(child: &mut Child, timeout: Duration) -> io::Result<ExitStatus> {
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(status);
        }
        let remaining = timeout.saturating_sub(start.elapsed());
        if remaining.is_zero() {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("timed out after {} seconds", timeout.as_secs_f64()),
            ));
        }
        std::thread::sleep(remaining.min(Duration::from_millis(5)));
    }
}

fn read_output(mut file: File) -> io::Result<Vec<u8>> {
    file.rewind()?;
    let mut bytes = vec![];
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

#[cfg(windows)]
fn process_group(child: &Child) -> io::Result<std::os::windows::io::OwnedHandle> {
    use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
    use windows_sys::Win32::System::JobObjects::{AssignProcessToJobObject, CreateJobObjectW};
    // SAFETY: The job has default security, no name and a single owner.
    // The child and job handles are live during assignment.
    unsafe {
        let handle = CreateJobObjectW(std::ptr::null(), std::ptr::null());
        if handle.is_null() {
            return Err(io::Error::last_os_error());
        }
        let job = OwnedHandle::from_raw_handle(handle);
        if AssignProcessToJobObject(job.as_raw_handle(), child.as_raw_handle()) == 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(job)
    }
}

fn timed(
    cmd: &mut Command,
    capture: bool,
    timeout: Duration,
) -> io::Result<(ExitStatus, Vec<u8>, Vec<u8>)> {
    // Anonymous files let the parent enforce a deadline even when *both*
    // streams exceed pipe capacity, or a descendant inherits an output fd.
    let streams = if capture {
        let out = tempfile::tempfile()?;
        let err = tempfile::tempfile()?;
        cmd.stdout(out.try_clone()?).stderr(err.try_clone()?);
        Some((out, err))
    } else {
        None
    };
    #[cfg(unix)]
    cmd.process_group(0);
    let mut child = cmd.spawn()?;
    #[cfg(windows)]
    let group = match process_group(&child) {
        Ok(job) => Some(job),
        Err(_) if child.try_wait()?.is_some() => None,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            return Err(e);
        }
    };
    let status = wait(&mut child, timeout).inspect_err(|_| {
        #[cfg(unix)]
        {
            use rustix::process::{Pid, Signal, kill_process_group};
            // This child leads a private group and has not been reaped yet.
            let _ = kill_process_group(Pid::from_child(&child), Signal::KILL);
        }
        #[cfg(windows)]
        if let Some(job) = group {
            use std::os::windows::io::AsRawHandle;
            use windows_sys::Win32::System::JobObjects::TerminateJobObject;
            // SAFETY: This private job is live and contains the timed command.
            unsafe { TerminateJobObject(job.as_raw_handle(), 1) };
        }
        let _ = child.kill();
        let _ = child.wait();
    })?;
    match streams {
        Some((out, err)) => Ok((status, read_output(out)?, read_output(err)?)),
        None => Ok((status, vec![], vec![])),
    }
}

pub fn check_returncode(code: i64) -> Result<(), String> {
    if code == 0 {
        Ok(())
    } else {
        Err(format!("process returned exit status {code}"))
    }
}

pub fn run(
    args: &[String],
    capture_output: bool,
    check: bool,
    timeout: f64,
    cwd: &str,
) -> Result<(i64, String, String), String> {
    let (program, rest) = args
        .split_first()
        .filter(|(p, _)| !p.is_empty())
        .ok_or("run requires a nonempty argument vector and program name")?;
    let mut command = Command::new(program);
    command.args(rest).stdin(Stdio::inherit());
    if !cwd.is_empty() {
        command.current_dir(cwd);
    }
    let error = |e: io::Error| format!("{program}: {e}");
    let (status, out, err) = if timeout != -1.0 {
        let timeout = Duration::try_from_secs_f64(timeout)
            .map_err(|_| "timeout must be finite and non-negative or -1.0")?;
        timed(&mut command, capture_output, timeout).map_err(error)?
    } else if capture_output {
        let output = command.output().map_err(error)?;
        (output.status, output.stdout, output.stderr)
    } else {
        (command.status().map_err(error)?, vec![], vec![])
    };
    #[cfg(windows)]
    let code = i64::from(status.code().unwrap_or(1));
    #[cfg(unix)]
    let code = i64::from(
        status
            .code()
            .unwrap_or_else(|| -status.signal().unwrap_or(1)),
    );
    if check {
        check_returncode(code).map_err(|e| format!("{program}: {e}"))?;
    }
    let text = |bytes, stream| {
        String::from_utf8(bytes)
            .map(crate::script_io::normalize)
            .map_err(|_| format!("{program}: {stream} is not valid UTF-8"))
    };
    Ok((code, text(out, "stdout")?, text(err, "stderr")?))
}
