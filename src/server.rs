//! Optional, user-local compiler service. The client always owns output files,
//! diagnostics and execution. Unsupported jobs follow the normal local path.
#[cfg(feature = "lsp")]
use crate::lsp;
use crate::{
    cfg::Cfg,
    workspace::{Cache, Inputs},
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
#[cfg(any(feature = "lsp", not(target_os = "linux")))]
use std::io;
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
    process::ExitCode,
    rc::Rc,
};

#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "linux")]
pub(crate) use linux::Connection;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum Mode {
    #[default]
    Existing,
    Off,
    Auto,
}

#[derive(Serialize, Deserialize)]
enum Request {
    Status,
    Stop,
    #[cfg(feature = "query")]
    Query(crate::query::Request),
    Compile {
        path: PathBuf,
        cwd: PathBuf,
        offline: bool,
        build: Option<Build>,
    },
    #[cfg(feature = "lsp")]
    Editor {
        method: String,
        params: Value,
        notification: bool,
    },
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Build {
    pub release: bool,
    pub compact: Option<bool>,
    pub lower: crate::aot::Lowering,
}

#[derive(Serialize, Deserialize)]
struct Compiled {
    output: String,
    axioms: Vec<String>,
    #[serde(default)]
    search: Vec<String>,
}

pub(crate) fn command(args: &[OsString]) -> Result<ExitCode, crate::CommandError> {
    const USAGE: &str = "Usage: airr server start [--cache-size-mb N] | status [--json] | stop";
    if matches!(args, [cmd] if cmd == "--help" || cmd == "-h") {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    #[cfg(target_os = "linux")]
    {
        linux::command(args, USAGE)?;
        Ok(ExitCode::SUCCESS)
    }
    #[cfg(not(target_os = "linux"))]
    Err("Compiler service requires Linux".to_owned().into())
}

pub(crate) fn compile(path: &Path, cfg: &Cfg, build: Option<Build>) -> Option<String> {
    // Whitelist the flags represented by the protocol. Never forward a plugin,
    // a proof archive, diagnostic report, or other side-effecting operation.
    let mut supported = Cfg::default();
    supported.offline = cfg.offline;
    supported.jsonl = cfg.jsonl;
    supported.server = cfg.server;
    supported.compact = cfg.compact;
    if cfg.server == Mode::Off
        || cfg != &supported
        || path == Path::new("-")
        || ["AIRR_CONST_BACKEND", "AIRR_TEST_IR_DIR", "AIRR_GPU_IR_DIR"]
            .iter()
            .any(|k| std::env::var_os(k).is_some())
    {
        return None;
    }
    let mut client = Connection::open(cfg.server)?;
    let result = client
        .exchange(&Request::Compile {
            path: path.into(),
            cwd: std::env::current_dir().ok()?,
            offline: cfg.offline,
            build,
        })
        .ok()?;
    // Print the same audit as the local path, once. A failed service job
    // returns null and leaves diagnostics and all reports to the local check.
    let compiled: Compiled = serde_json::from_value(result).ok()?;
    for row in compiled.search {
        eprintln!("{row}");
    }
    for row in compiled.axioms {
        eprintln!("axioms {row}");
    }
    Some(compiled.output)
}

#[cfg(feature = "query")]
pub(crate) fn query(mode: Mode, request: &crate::query::Request) -> Option<Result<Value, String>> {
    let reply = Connection::open(mode)?.exchange(&Request::Query(request.clone())).ok()?;
    serde_json::from_value(reply).ok()
}

#[cfg(feature = "lsp")]
impl Connection {
    pub fn editor(
        &mut self,
        method: &str,
        params: &Value,
        notification: bool,
    ) -> io::Result<lsp::Response> {
        let reply = self.exchange(&Request::Editor {
            method: method.to_owned(),
            params: params.clone(),
            notification,
        })?;
        serde_json::from_value(reply).map_err(io::Error::other)
    }
}

#[cfg(not(target_os = "linux"))]
pub(crate) struct Connection;

#[cfg(not(target_os = "linux"))]
impl Connection {
    pub fn open(_: Mode) -> Option<Self> {
        None
    }
    fn exchange(&mut self, _: &Request) -> io::Result<Value> {
        unreachable!()
    }
}

#[cfg(target_os = "linux")]
#[derive(Default)]
struct Service {
    cache: Rc<Cache>,
    checks: u64,
    builds: u64,
    fallbacks: u64,
    editor_requests: u64,
    #[cfg(feature = "query")]
    queries: u64,
    limit: Option<usize>,
}

#[cfg(target_os = "linux")]
impl Service {
    fn request(&mut self, req: Request, #[cfg(feature = "lsp")] editor: &mut lsp::Server) -> Value {
        match req {
            Request::Stop => Value::Null,
            Request::Status => {
                let mut status = self.cache.status();
                status["running"] = json!(true);
                status["pid"] = json!(std::process::id());
                status["checks"] = json!(self.checks);
                status["builds"] = json!(self.builds);
                status["fallbacks"] = json!(self.fallbacks);
                status["editorRequests"] = json!(self.editor_requests);
                #[cfg(feature = "query")]
                { status["queries"] = json!(self.queries); }
                status["cacheOverrideMB"] = json!(self.limit);
                status
            }
            #[cfg(feature = "query")]
            Request::Query(request) => {
                self.queries += 1;
                json!(request.execute(self.cache.clone()))
            }
            #[cfg(feature = "lsp")]
            Request::Editor {
                method,
                params,
                notification,
            } => {
                self.editor_requests += 1;
                let reply = if notification {
                    editor
                        .notify(&method, &params, &mut io::sink())
                        .map(|_| Value::Null)
                        .map_err(|e| (-32603, e.to_string()))
                } else {
                    editor.request(&method, &params)
                };
                json!(reply)
            }
            Request::Compile {
                path,
                cwd,
                offline,
                build,
            } => {
                let compile = || self.compile(&path, &cwd, offline, build.as_ref());
                let result = if build.is_none() {
                    self.cache.track_check(compile)
                } else {
                    compile()
                };
                if result.is_none() {
                    self.fallbacks += 1;
                } else if build.is_some() {
                    self.builds += 1;
                } else {
                    self.checks += 1;
                }
                json!(result)
            }
        }
    }

    fn compile(
        &self,
        path: &Path,
        cwd: &Path,
        offline: bool,
        build: Option<&Build>,
    ) -> Option<Compiled> {
        // Relative paths are also used verbatim in generated source locations.
        // Never change a process-wide working directory for another client.
        let absolute;
        let path = if path.is_relative() && std::env::current_dir().ok()? != cwd {
            if build.is_some() {
                return None;
            }
            absolute = cwd.join(path);
            &absolute
        } else {
            path
        };
        let mut cfg = Cfg::default();
        cfg.offline = offline;
        cfg.resident = true;
        if let Some(b) = build {
            cfg = cfg.for_build(b.release);
            cfg.compact = b.compact;
        }
        let inputs = Inputs::disk(&self.cache);
        let arena = typed_arena::Arena::new();
        let mut project = crate::modules::Project::open_with_cargo(
            path,
            None,
            path.to_str()?.into(),
            &arena,
            false,
            &cfg,
            crate::modules::RustInputs::Workspace {
                inputs: &inputs,
                module: false,
            },
        )
        .ok()?;
        project.record_native_calls = build.is_some();
        let checked = crate::check::check_file(&project, 0, None).ok()?;
        if !project.warned_results.borrow().is_empty()
            || project
                .modules
                .iter()
                .any(|m| m.owned && !m.file.remainder_chains.is_empty())
        {
            return None;
        }
        let output = if let Some(b) = build {
            crate::aot::resident_rust(&project, checked.as_ref(), b.lower).ok()?
        } else {
            // The caller handles all failures locally, including JSONL details,
            // external solver fallback, and warnings. Never cache a verdict.
            project.contracts.borrow().finish(&project).ok()?;
            String::new()
        };
        Some(Compiled {
            output,
            axioms: project.take_axiom_reports(),
            search: project.take_search_reports(),
        })
    }
}
