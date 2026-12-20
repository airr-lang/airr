//! Persistent Rust cells, backed by an isolated execution process.
//! Run trusted code only. No configuration files are read implicitly by this library.
mod compiled;
pub mod console;
mod deps;
mod input;
mod session;
mod startup;
mod toolchain;
#[path = "../runtime/wire.rs"]
mod wire;
mod worker;

use anyhow::{Context, Result, bail, ensure};
pub use compiled::{CallError, CallLimits, Function, Module};
pub use session::{Declaration, PreparedCell, Report, Session};
pub use startup::{Startup, append_defaults, resolve_paths, split_header};
use std::fmt;
use std::path::PathBuf;
pub use toml::Table;
use toolchain::Toolchain;
pub use wire::Wire;

/// Fixed for the lifetime of a session, including resets.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Profile {
    #[default]
    Debug,
    Release,
}

impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Debug => "debug",
            Self::Release => "release",
        })
    }
}

impl std::str::FromStr for Profile {
    type Err = anyhow::Error;

    fn from_str(value: &str) -> Result<Self> {
        match value {
            "debug" => Ok(Self::Debug),
            "release" => Ok(Self::Release),
            _ => bail!("unknown REPL profile {value:?}, expected debug or release"),
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct Config {
    /// Optional worker selected by the embedding frontend.
    pub backend: Option<String>,
    pub profile: Profile,
    pub toolchain: Option<String>,
    pub manifest_path: Option<PathBuf>,
    pub package: Option<String>,
    pub features: Vec<String>,
    pub offline: bool,
    pub locked: bool,
    pub cache_dir: Option<PathBuf>,
    pub dependencies: Table,
}

#[derive(Debug)]
pub struct SessionLost(String);
impl SessionLost {
    /// Report that the frontend can no longer reach its worker's live values.
    pub fn new(reason: impl Into<String>) -> Self {
        Self(reason.into())
    }
}
impl fmt::Display for SessionLost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "session lost: {}", self.0)
    }
}
impl std::error::Error for SessionLost {}

#[derive(Debug)]
struct Rejected(String);
impl fmt::Display for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "load failed: {}", self.0)
    }
}
impl std::error::Error for Rejected {}

/// Rust syntax adapter. The caller chooses if and where to read startup code.
pub struct RustRepl {
    config: Config,
    tc: Option<Toolchain>,
    startup: Startup,
    session: Option<Session>,
    failed: bool,
}

impl RustRepl {
    pub fn new(config: Config) -> Result<Self> {
        Self::with_startup(config, Startup::default())
    }

    pub fn with_startup(mut config: Config, mut startup: Startup) -> Result<Self> {
        let tc = Toolchain::select(&config)?;
        let base = startup
            .path
            .as_deref()
            .and_then(|p| p.parent())
            .unwrap_or(&tc.cwd);
        let defaults = startup::dependencies(startup.manifest.take(), base)?;
        append_defaults(&mut config.dependencies, &defaults);
        Ok(Self {
            config,
            tc: Some(tc),
            startup,
            session: None,
            failed: false,
        })
    }

    pub fn toolchain(&self) -> &str {
        match &self.session {
            Some(s) => s.toolchain(),
            None => &self.tc.as_ref().unwrap().version,
        }
    }

    pub fn session(&self) -> Option<&Session> {
        self.session.as_ref()
    }

    pub fn reset(&mut self) -> Result<()> {
        self.session.as_mut().context("no session yet")?.reset()?;
        self.failed = false;
        Ok(())
    }

    /// The first submission may contain just a header, just code or both.
    /// No startup command is executed until all dependencies are available.
    pub fn eval(&mut self, text: &str) -> Result<Report> {
        ensure!(
            !self.failed,
            "startup failed, open a fresh session or reset without replay"
        );
        let (header, source) = split_header(text)?;
        if header.is_none() && source.trim().is_empty() {
            return Ok(Report {
                version: self.session.as_ref().map_or(0, Session::version),
                ..Default::default()
            });
        }
        let mut prefix = Report::default();
        if self.session.is_none() {
            ensure!(
                header.is_none() || self.config.manifest_path.is_none(),
                "choose --manifest-path or an inline dependency header"
            );
            let tc = self.tc.as_ref().unwrap();
            let mut deps = startup::dependencies(header, &tc.cwd)?;
            append_defaults(&mut deps, &self.config.dependencies);
            let session = Session::start(tc.clone(), &self.config, deps)?;
            self.session = Some(session);
            self.tc = None;
            if !self.startup.code.trim().is_empty() {
                self.failed = true;
                let origin = self
                    .startup
                    .path
                    .as_ref()
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|| "startup".into());
                let session = self.session.as_mut().unwrap();
                let result = input::parse(session, &self.startup.code)
                    .and_then(|cell| session.submit(cell))
                    .with_context(|| format!("initializing {origin}"))?;
                if let Some(reason) = result.error {
                    bail!("initializing {origin}: {}{reason}", result.output);
                }
                prefix = result;
                self.failed = false;
            }
        } else {
            ensure!(
                header.is_none(),
                "dependencies are fixed, open a new session to change them"
            );
        }
        let session = self.session.as_mut().unwrap();
        if source.trim().is_empty() {
            let mut report = Report {
                version: session.version(),
                ..Default::default()
            };
            report.prepend(prefix);
            return Ok(report);
        }
        let result = input::parse(session, source).and_then(|cell| session.submit(cell));
        match result {
            Ok(mut report) => {
                report.prepend(prefix);
                Ok(report)
            }
            Err(error) if !prefix.output.is_empty() => Err(error.context(prefix.output)),
            Err(error) => Err(error),
        }
    }
}
