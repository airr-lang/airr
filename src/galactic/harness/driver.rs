//! Boundary to an external coding CLI. Session identifiers are opaque outside
//! the adapter. A driver can replace continuation with a fresh handoff.
use super::*;
use std::io::Seek;
use std::os::unix::process::CommandExt;
use std::process::{Child, Output};

#[derive(Serialize)]
pub struct Capabilities {
    pub name: &'static str,
    pub resume: bool,
    pub fork: bool,
    pub parallel: bool,
    pub native_subagents: bool,
    pub usage: bool,
    pub report_version: u32,
    pub permissions: bool,
    pub hard_cost_limit: bool,
}

impl Capabilities {
    pub fn require(&self, c: &Config) -> Result<()> {
        ensure!(self.permissions, "driver lacks tool permissions");
        ensure!(
            c.mode != Mode::Native || self.native_subagents,
            "no native subagents"
        );
        ensure!(
            c.mode != Mode::Galactic || self.parallel,
            "driver does not support parallel workers"
        );
        ensure!(
            !c.budget.metered() || self.usage,
            "driver cannot meter usage"
        );
        ensure!(
            !c.budget.hard_cost_limit || self.hard_cost_limit,
            "driver cannot enforce a hard cost limit before inference"
        );
        Ok(())
    }
}

pub struct Turn<'a> {
    pub id: &'a str,
    pub job: &'a scheduler::Job,
    pub cwd: PathBuf,
    pub root: &'a Path,
    pub config: &'a Config,
    pub prompt: &'a str,
    pub session: Option<String>,
    pub parent: Option<String>,
}

pub enum Notice {
    Session(String),
    Progress {
        kind: String,
        detail: Json,
    },
    Step {
        session: String,
        message: String,
        tokens: Option<meter::Tokens>,
    },
}

#[derive(Default)]
pub struct End {
    pub success: bool,
    pub metered: bool,
    pub handoff_boundary: Option<String>,
    pub children: Vec<Json>,
    pub reason: Option<String>,
}

pub trait Session {
    fn pid(&self) -> u32;
    fn poll(&mut self, events: &mut Vec<Notice>) -> Result<Option<End>>;
    fn cancel(&mut self);
}

pub trait Driver {
    fn capabilities(&self) -> Capabilities;
    /// Public tool policy, also used to launch the CLI. Never include provider settings.
    fn permissions(&self, config: &Config, job: &scheduler::Job, cwd: &Path) -> Json;
    fn version(&self, root: &Path) -> Result<String>;
    fn start(&self, turn: Turn<'_>) -> Result<Box<dyn Session>>;
}

pub fn select(name: &str) -> Result<&'static dyn Driver> {
    match name {
        "opencode" => Ok(&opencode::OpenCode),
        _ => bail!("unsupported driver {name}, installed drivers: opencode"),
    }
}

// The CLI and its shell tools share one process group. Use regular files for
// stdin/out so a stalled reader cannot block timeout and cancellation.
pub struct Process {
    pub child: Child,
    pub stdout: fs::File,
    pub stderr: fs::File,
    done: bool,
}

impl Process {
    pub fn spawn(cmd: &mut Command, input: &[u8]) -> Result<Self> {
        let mut stdin = tempfile::tempfile()?;
        stdin.write_all(input)?;
        stdin.rewind()?;
        let stdout = tempfile::tempfile()?;
        let stderr = tempfile::tempfile()?;
        let child = cmd
            .stdin(stdin)
            .stdout(stdout.try_clone()?)
            .stderr(stderr.try_clone()?)
            .process_group(0)
            .spawn()?;
        Ok(Self {
            child,
            stdout,
            stderr,
            done: false,
        })
    }

    pub fn stop(&mut self) {
        if !self.done {
            if let Some(pid) = rustix::process::Pid::from_raw(self.child.id() as i32) {
                let _ = rustix::process::kill_process_group(pid, rustix::process::Signal::KILL);
            }
            let _ = self.child.wait();
            self.done = true;
        }
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        self.stop();
    }
}

pub fn output(command: &mut Command, timeout: Duration) -> Result<Output> {
    let mut process = Process::spawn(command, &[])?;
    let start = Instant::now();
    loop {
        if let Some(status) = process.child.try_wait()? {
            let bytes = |file: &mut fs::File| -> Result<Vec<u8>> {
                file.rewind()?;
                let mut out = vec![];
                file.take(wire::LIMIT as u64 + 1).read_to_end(&mut out)?;
                ensure!(
                    out.len() <= wire::LIMIT,
                    "tool output exceeded the capture limit"
                );
                Ok(out)
            };
            return Ok(Output {
                status,
                stdout: bytes(&mut process.stdout)?,
                stderr: bytes(&mut process.stderr)?,
            });
        }
        ensure!(start.elapsed() < timeout, "process timeout");
        std::thread::sleep(Duration::from_millis(10));
    }
}
