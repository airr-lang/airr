#[cfg(feature = "analysis")]
mod analysis;
mod bench;
#[cfg(feature = "mlir")]
mod cpu;
mod dialect;
mod formatter;
mod gpu;
mod http_server;
mod lean;
#[cfg(feature = "lsp")]
mod lsp;
mod plan;
#[cfg(feature = "galactic")]
mod galactic;
mod plugins;
#[cfg(feature = "lsp")]
mod protocol;
#[cfg(feature = "query")]
mod query;
mod repl;
mod server;
mod snapshots;
mod testing;
mod workspace;

#[cfg(feature = "mlir")]
use diagnostic::Diagnostic;
use std::{
    env,
    ffi::{OsStr, OsString},
    io::{self, IsTerminal, Read},
    path::Path,
    process::ExitCode,
};
#[cfg(feature = "mlir")]
use value::Value;

fn usage() -> String {
    let galactic = if cfg!(feature = "galactic") {
        "  galactic                   Run coding agents, review drafts and apply changes\n"
    } else { "" };
    let query = if cfg!(feature = "query") {
        "  query                      Inspect source, types, proof goals and references\n"
    } else {
        ""
    };
    let lsp = if cfg!(feature = "lsp") {
        "  lsp                        Start the language server on stdin/stdout\n"
    } else {
        ""
    };
    format!("Usage: airr [--cfg FLAG] [--skip-panic-check] <COMMAND>
  -c CODE [ARGS...]
  FILE.airr|- [ARGS...]
  run [--backend=bun] [--offline] [--sync-after-launch] FILE|- [-- ARGS...]
  check [--offline] [--locked] [--diagnostics=jsonl] FILE|-
  plan [--json|--mermaid|--smoke] FILE|-  Preview tasks, dependencies and sample calls
  fmt [--check] [FILE|DIRECTORY ...]  Format AirR sources, or use - for stdin
  server start|status|stop   Manage the optional local compiler service
{galactic}{query}{lsp}  update --axiom PACKAGE::NAME [FILE]
  repl [OPTIONS] [--backend=bun] [-e CODE]...  (default on a terminal)
  -i FILE.airr               Run top-level statements and enter the REPL
  -m http.server [PORT] [--directory DIR]
  build FILE [OPTIONS]
  extract --entry NAME FILE.ndjson -o FILE.airr [--check-theorem NAME] [--offline]
  build [DIRECTORY] [--offline] [--release] [--layout=in-place|staged] [--compact|--no-compact]
  bench [OPTIONS]
  gpu doctor|devices|debug|build-tensor-ir-runtime|build-cutile-writer [OPTIONS]
  test [OPTIONS] [FILE.airr] [NAME_FILTER]

  --server=auto|off  Start the compiler service on demand or bypass it
  -h, --help       Show help for airr or a command
  -V, --version    Show the compiler version")
}

const RUN_USAGE: &str = "Usage: airr run [--offline] [--backend=bun] [--vc=z3_without_native|native|z3_only] [--sync-after-launch] [--trust-plugins] [--locked] FILE|- [-- ARGS...]
--backend=bun checks and runs generated TypeScript with Bun (requires the ts feature).
--vc=z3_without_native (default) tries native proofs first and trusts Z3 for unresolved goals.
--vc=z3_only uses trusted Z3 answers for VC solving.
--sync-after-launch waits for each submitted CUDA stream, reducing concurrency for debugging.
Read the script from FILE or use - for stdin. Arguments after -- go to the script.";

const CHECK_USAGE: &str = "Usage: airr check [--offline] [--locked] [--vc=z3_without_native|native|smt|z3_only] [--vc-report] [--vc-trace] [--proof-report] [--proof-depth N] [--proof-memory SIZE] [--proof-axioms=airr-strict|lean-compatible] [--reuse-vc PATH] [--emit-vc PATH|--replay-vc PATH] FILE|-
Check an AirR file or stdin without executing it.
--backend=bun also checks the generated TypeScript with Bun.
--diagnostics=jsonl writes versioned JSON diagnostics to stdout, with UTF-8 byte ranges.
--reuse-vc rechecks matching units and proves misses. Optional --emit-vc saves the new archive.
--reuse-goals PATH rechecks matching goals. --vc-profile reports verification timings.
--emit-contract NAME[,NAME...] PATH saves a checked task. --contract PATH protects it.
--lean-validator EXE checks CuTe schedules with a trusted local Lean executable.
--replay-vc requires the entire original archive and cannot be combined with either option.
--trust-plugins authorizes native project plugins for a file. --explain-plugins reports selection.
--emit-lean FUNC:OP FILE.lean creates a readA goal for one indexed read.
--use-lean FUNC:OP FILE.lean runs Lean on a trusted local proof and checks its export.
--use-proof FUNC:OP FILE.ndjson checks a closed readA proof without running Lean.
For an unfinished proof fn, replace FUNC:OP with its name. --emit-lean writes
the remaining goals and leaves the check pending. --use-lean checks a trusted
local Lean file. --use-proof replays its exported terms without running Lean.
--proof-worker NAME@DEVICE=PATH authorizes a trusted local search executable on Linux (cpu or cuda:0).
--vc=native with --proof-worker vc_lp@cpu=PATH checks LP weights for linear branches locally.
--vc=z3_without_native (default) tries native proofs first and trusts Z3 for unresolved goals.
--vc=z3_only uses trusted Z3 answers for VC solving.
--vc=smt requests integer coefficients from Z3 and checks them locally. Replay needs no solver.";

enum CommandError {
    Usage(String),
    Failure(String),
}

#[cfg(not(feature = "ts"))]
const TS_DISABLED: &str = "TypeScript backend unavailable. Rebuild with tools/build-airr.rs core --ts";

impl From<String> for CommandError {
    fn from(message: String) -> Self {
        Self::Failure(message)
    }
}

#[cfg(feature = "mlir")]
fn execute(
    program: Option<check::Checked>,
    source: &str,
    entry: usize,
    host: runtime::Host<'_>,
) -> Result<Vec<Value>, Diagnostic> {
    let Some(program) = program else {
        return Ok(Vec::new());
    };
    let unit = dialect::Unit::build(&program, source)?;
    cpu::execute(&unit, source, &snapshots::Snapshots::new(entry), host)
}

fn script(path: &OsStr, args: Option<&[OsString]>, cfg: &cfg::Cfg) -> Result<ExitCode, String> {
    script_source(path, None, args, cfg)
}

fn script_source(
    script_name: &OsStr,
    code: Option<String>,
    args: Option<&[OsString]>,
    cfg: &cfg::Cfg,
) -> Result<ExitCode, String> {
    let (path, input) = if code.is_some() {
        (Path::new("<command>"), code)
    } else if script_name == "-" {
        let mut input = String::new();
        if let Err(error) = io::stdin().read_to_string(&mut input) {
            if cfg.jsonl {
                return Ok(report::emit(&error.into(), "<stdin>", None));
            }
            return Err(format!("IoError  <stdin>  {error}"));
        }
        (Path::new("<stdin>"), Some(input))
    } else {
        (Path::new(script_name), None)
    };
    script_input(script_name, path, input, args, cfg, None)
}

fn script_input(
    script_name: &OsStr,
    path: &Path,
    input: Option<String>,
    args: Option<&[OsString]>,
    cfg: &cfg::Cfg,
    frozen: Option<plan::FrozenCheck<'_>>,
) -> Result<ExitCode, String> {
    let source = path.to_string_lossy();
    let arena = typed_arena::Arena::new();
    let snapshot = if cfg.jsonl {
        match input.as_ref() {
            Some(text) => Some(text.clone()),
            None => match std::fs::read_to_string(path) {
                Ok(text) => Some(text),
                Err(e) => return Ok(report::emit(&e.into(), &source, None)),
            },
        }
    } else {
        None
    };
    let fail = |error: diagnostic::Diagnostic| {
        if cfg.jsonl {
            Ok(report::emit(&error, &source, snapshot.as_deref()))
        } else {
            Err(error.at(&source))
        }
    };
    let batch = frozen.as_ref().and_then(|check| check.batch);
    let project = match modules::Project::prepare_sources(
        path, input.or_else(|| snapshot.clone()), source.to_string(), &arena, false, cfg,
        modules::RustInputs::Manifest, false,
    ).and_then(|project| project.validate_preview(batch)) {
        Ok(project) => project,
        Err(error) => return fail(error),
    };
    let program = match check::check_file(&project, 0, None) {
        Ok(program) => program,
        Err(error) => return fail(error),
    };
    #[cfg(feature = "ts")]
    if cfg.is_ts() {
        let ts = match ts::script_module(program.as_ref(), Some("process.argv.slice(2)")) {
            Ok(ts) => ts,
            Err(error) => return fail(error),
        };
        if let Err(message) = project.contracts.borrow().finish(&project) {
            return fail(diagnostic::Diagnostic::new("VerificationError", diagnostic::Position::START, message));
        }
        if let Some(check) = frozen {
            check.resolve(&project)?;
        }
        return ts::cli::run(ts, script_name, args);
    }
    if args.is_none() || frozen.is_some() {
        if let Err(message) = project.contracts.borrow().finish(&project) {
            if cfg.jsonl {
                return fail(diagnostic::Diagnostic::new("VerificationError", diagnostic::Position::START, message));
            }
            return Err(message);
        }
        // Check the real call edges before running any code. Keep the same
        // project and program for the smoke run after successful resolution.
        if let Some(check) = frozen {
            check.resolve(&project)?;
        }
    }
    let Some(args) = args else { return Ok(ExitCode::SUCCESS) };
    if let Some(cargo) = &project.rust.build {
        return aot::run_host(&project, cargo, program.as_ref(), script_name, args);
    }
    #[cfg(feature = "mlir")]
    if !program.as_ref().is_some_and(|p| p.needs_rust(&project)) {
        let mut process = runtime::Process::script(
            std::iter::once(script_name.to_owned())
                .chain(args.iter().cloned())
                .collect(),
        );
        execute(
            program,
            &source,
            1,
            runtime::Host {
                process: &mut process,
                input: None,
                output: &mut io::stdout(),
                error: &mut io::stderr(),
            },
        )
        .map_err(|e| e.at(&source))?;
        return Ok(ExitCode::from(process.exit_code));
    }
    let local = rust_crates::CargoProject::new(
        path.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
        cfg.offline,
    )?;
    aot::run_host(&project, &local, program.as_ref(), script_name, args)
}

fn dispatch(cancel: Option<cfg::ProofCancellation>) -> Result<ExitCode, CommandError> {
    use CommandError::Usage;
    let (mut cfg, args) = cfg::Cfg::from_args(env::args_os().skip(1))
        .map_err(|reason| Usage(format!("{reason}\n{}", usage())))?;
    cfg.proof_cancel = cancel;
    match args.as_slice() {
        [arg] if arg == "--help" || arg == "-h" => {
            println!("{}", usage());
            Ok(ExitCode::SUCCESS)
        }
        [arg] if arg == "--version" || arg == "-V" => {
            println!("airr {}", env!("CARGO_PKG_VERSION"));
            Ok(ExitCode::SUCCESS)
        }
        [cmd, code, args @ ..] if cmd == "-c" => {
            let code = code
                .to_str()
                .ok_or_else(|| Usage("-c requires UTF-8 code".into()))?;
            Ok(script_source(cmd, Some(code.into()), Some(args), &cfg)?)
        }
        [cmd] if cmd == "-c" => Err(Usage(format!("-c requires code\n{}", usage()))),
        [path, args @ ..] if cfg::script_operand(path) => Ok(script(path, Some(args), &cfg)?),
        [cmd, args @ ..] if cmd == "-m" => http_server::command(args),
        [cmd, file] if cmd == "-i" => {
            repl::interactive_file(file, &cfg).map(|()| ExitCode::SUCCESS)
        }
        [cmd, ..] if cmd == "-i" => Err(Usage("Usage: airr -i FILE.airr".into())),
        [] if io::stdin().is_terminal() => repl::run(&[], &cfg).map(|()| ExitCode::SUCCESS),
        [cmd, args @ ..] if cmd == "server" => server::command(args),
        [cmd, args @ ..] if cmd == "fmt" => formatter::command(args),
        #[cfg(feature = "query")]
        [cmd, args @ ..] if cmd == "query" => query::command(args, cfg.server),
        #[cfg(not(feature = "query"))]
        [cmd, ..] if cmd == "query" => Err(Usage("airr query requires --features query".into())),
        #[cfg(feature = "lsp")]
        [cmd, args @ ..] if cmd == "lsp" => {
            const HELP: &str = "Usage: airr lsp [--stdio]\nServe language requests over stdin/stdout.";
            match args {
                [arg] if arg == "--help" || arg == "-h" => {
                    println!("{HELP}");
                    Ok(ExitCode::SUCCESS)
                }
                [] => lsp::run(cfg.server).map_err(|e| e.to_string().into()),
                [arg] if arg == "--stdio" => lsp::run(cfg.server).map_err(|e| e.to_string().into()),
                _ => Err(Usage(HELP.into())),
            }
        }
        #[cfg(not(feature = "lsp"))]
        [cmd, ..] if cmd == "lsp" => Err(Usage("airr lsp requires --features lsp".into())),
        [cmd, args @ ..] if cmd == "repl" => repl::run(args, &cfg).map(|()| ExitCode::SUCCESS),
        [cmd, args @ ..] if cmd == "update" => {
            let mut cfg = cfg;
            cfg.offline = true;
            let mut name = None;
            let mut entry = None;
            let mut args = args.iter();
            while let Some(flag) = args.next() {
                match flag.to_str() {
                    Some("--offline") => (),
                    Some("--locked") => {
                        return Err(Usage("--locked forbids updating axiom locks".into()));
                    }
                    Some("--axiom") if name.is_none() => {
                        name = args.next().and_then(|s| s.to_str())
                    }
                    Some(s) if !s.starts_with('-') && entry.is_none() => entry = Some(Path::new(s)),
                    _ => {
                        return Err(Usage(
                            "usage: airr update --axiom PACKAGE::NAME [FILE]".into(),
                        ));
                    }
                }
            }
            let name = name.ok_or_else(|| Usage("expected --axiom PACKAGE::NAME".into()))?;
            modules::update_axiom(name, entry, &cfg).map_err(|e| format!("ProofError  {e:#}"))?;
            Ok(ExitCode::SUCCESS)
        }
        [cmd, args @ ..] if cmd == "build" => aot::command(args, &cfg).map(|()| ExitCode::SUCCESS),
        [cmd, args @ ..] if cmd == "extract" => aot::extract::command(args, cfg).map(|()| ExitCode::SUCCESS),
        #[cfg(feature = "cuda")]
        [cmd, args @ ..] if cmd == "gpu" => gpu::command(args, &cfg),
        #[cfg(not(feature = "cuda"))]
        [cmd, ..] if cmd == "gpu" => Err(Usage("airr gpu requires --features cuda".into())),
        #[cfg(feature = "galactic")]
        [cmd, args @ ..] if cmd == "galactic" => galactic::command(args),
        [cmd, args @ ..] if cmd == "plan" => plan::command(args, cfg),
        [cmd, args @ ..] if cmd == "bench" => {
            bench::command(args, &cfg).map(|()| ExitCode::SUCCESS)
        }
        [cmd, args @ ..] if cmd == "run" || cmd == "check" => {
            let run = cmd == "run";
            let usage = if run { RUN_USAGE } else { CHECK_USAGE };
            let mut cfg = cfg;
            let mut plugins = plugins::Options::default();
            let mut args = args;
            while let [flag, rest @ ..] = args {
                let before = args;
                args = rest;
                match flag.to_str() {
                    #[cfg(not(feature = "ts"))]
                    Some("--backend=bun") => return Err(TS_DISABLED.to_owned().into()),
                    #[cfg(feature = "ts")]
                    Some("--backend=bun") => {
                        if cfg.is_ts() {
                            return Err(Usage("select one backend".into()));
                        }
                        cfg.runtime = cfg::Runtime::Bun;
                    }
                    Some("--offline") => cfg.offline = true,
                    Some("--diagnostics=jsonl") if !run => cfg.jsonl = true,
                    Some("--sync-after-launch") if run => cfg.sync_after_launch = true,
                    Some("--vc=z3_without_native") => cfg.vc = cfg::VcMode::Z3WithoutNative,
                    Some("--vc=native") => cfg.vc = cfg::VcMode::Native,
                    Some("--vc=smt") if !run => cfg.vc = cfg::VcMode::Smt,
                    Some("--vc=z3_only") => cfg.vc = cfg::VcMode::Z3Only,
                    Some("--vc-report") if !run => cfg.vc_report = true,
                    Some("--locked") => plugins.locked = true, // Proof locks stay read-only.
                    Some("--trust-plugins") => plugins.trust = true,
                    Some("--explain-plugins") => plugins.explain = true,
                    Some("--proof-report") if !run => cfg.proof_report = true,
                    Some("--proof-worker") if !run => {
                        let [value, tail @ ..] = rest else {
                            return Err(Usage("missing --proof-worker value".into()));
                        };
                        cfg.proof_worker(value.to_str().unwrap_or_default()).map_err(Usage)?;
                        args = tail;
                    }
                    Some(s) if !run && s.starts_with("--proof-worker=") => {
                        cfg.proof_worker(&s["--proof-worker=".len()..]).map_err(Usage)?;
                    }
                    Some(key @ ("--proof-depth" | "--proof-memory")) if !run => {
                        let [value, tail @ ..] = rest else {
                            return Err(Usage(format!("missing {key} value")));
                        };
                        cfg.set_proof_limit(key, value.to_str().unwrap_or_default()).map_err(Usage)?;
                        args = tail;
                    }
                    Some(s) if !run && (s.starts_with("--proof-depth=") || s.starts_with("--proof-memory=")) => {
                        let (key, value) = s.split_once('=').unwrap();
                        cfg.set_proof_limit(key, value).map_err(Usage)?;
                    }
                    Some(s) if !run && s.starts_with("--proof-axioms=") => {
                        cfg.set_proof_policy(&s["--proof-axioms=".len()..])
                            .map_err(Usage)?;
                    }
                    Some("--vc-trace") if !run => {
                        cfg.vc_report = true;
                        cfg.vc_trace = true;
                    }
                    Some("--emit-lean" | "--use-lean" | "--use-proof") if !run => {
                        let [site, path, tail @ ..] = rest else {
                            return Err(Usage(usage.into()));
                        };
                        cfg.select_evidence(flag, site, path).map_err(Usage)?;
                        args = tail;
                    }
                    Some("--vc-profile") if !run => cfg.vc_profile = true,
                    Some("--emit-contract") if !run => {
                        let [names, path, tail @ ..] = rest else {
                            return Err(Usage(usage.into()));
                        };
                        cfg.proof_option(flag, path, Some(names)).map_err(Usage)?;
                        args = tail;
                    }
                    Some("--contract" | "--lean-validator") if !run => {
                        let [path, tail @ ..] = rest else {
                            return Err(Usage(usage.into()));
                        };
                        cfg.proof_option(flag, path, None).map_err(Usage)?;
                        args = tail;
                    }
                    Some("--emit-vc" | "--replay-vc" | "--reuse-vc" | "--reuse-goals") if !run => {
                        let Some((path, tail)) = rest.split_first() else {
                            return Err(Usage(usage.into()));
                        };
                        cfg.vc_archive(flag, path).map_err(Usage)?;
                        args = tail;
                    }
                    _ => {
                        args = before;
                        break;
                    }
                }
            }
            cfg.validate_read().map_err(Usage)?;
            if cfg.is_ts() && cfg.sync_after_launch {
                return Err(Usage("--sync-after-launch requires the native backend".into()));
            }
            if cfg.contract_file.is_some() && plugins.trust {
                return Err(Usage("protected checks do not allow native plugins".into()));
            }
            if cfg.vc_input.is_some() || cfg.vc_output.is_some() {
                if cfg.vc == cfg::VcMode::Z3Only {
                    return Err(Usage("VC certificates require native verification".into()));
                }
                if cfg.vc_input.is_some() || cfg.vc != cfg::VcMode::Smt {
                    cfg.vc = cfg::VcMode::Native;
                }
            }
            let mut run_file = |path: &OsStr, inputs| -> Result<_, CommandError> {
                if path != "-" && let Err(why) = plugins::prepare(Path::new(path), &mut cfg, &plugins) {
                    if cfg.jsonl {
                        let error = diagnostic::Diagnostic::new(
                            "PluginError", diagnostic::Position::START, format!("{why:#}"),
                        );
                        return Ok(report::emit(&error, &path.to_string_lossy(), None));
                    }
                    return Err(format!("PluginError  {why:#}").into());
                }
                if !run && !cfg.is_ts() && server::compile(Path::new(path), &cfg, None).is_some() {
                    return Ok(ExitCode::SUCCESS);
                }
                Ok(script(path, inputs, &cfg)?)
            };
            match args {
                [flag] if flag == "--help" || flag == "-h" => {
                    println!("{usage}");
                    Ok(ExitCode::SUCCESS)
                }
                [flag, ..] if flag != "-" && flag.as_encoded_bytes().starts_with(b"-") => {
                    Err(Usage(format!(
                        "unknown option {}\n{usage}",
                        flag.to_string_lossy()
                    )))
                }
                [path] => run_file(path, run.then_some(&[])),
                [path, sep, tail @ ..] if run && sep == "--" => run_file(path, Some(tail)),
                _ => Err(Usage(usage.into())),
            }
        }
        [cmd, args @ ..] if cmd == "test" => Ok(testing::command(args, &cfg)),
        [cmd, ..] => Err(Usage(format!(
            "Unknown command: {}\n{}",
            cmd.to_string_lossy(), usage()
        ))),
        [] => Err(Usage(usage())),
    }
}

pub fn run(registry: Option<airr_plugin::Registry>) -> ExitCode {
    run_driver(registry, None)
}

/// Run the same command with cooperative cancellation for native and
/// worker-backed proof strategies on Linux. Keep the flag set until return.
pub fn run_with_proof_cancellation(
    registry: Option<airr_plugin::Registry>,
    cancelled: std::sync::Arc<std::sync::atomic::AtomicBool>,
) -> ExitCode {
    run_driver(registry, Some(cfg::ProofCancellation(cancelled)))
}

fn run_driver(
    registry: Option<airr_plugin::Registry>,
    cancel: Option<cfg::ProofCancellation>,
) -> ExitCode {
    if let Some(registry) = registry {
        plugins::install(registry);
    }
    // The default Windows main stack can run out while type-checking even a
    // short chain of generic method calls, especially in debug builds.
    #[cfg(windows)]
    let result = stacker::maybe_grow(4 * 1024 * 1024, 8 * 1024 * 1024, || dispatch(cancel));
    #[cfg(not(windows))]
    let result = dispatch(cancel);
    match result {
        Ok(code) => code,
        Err(CommandError::Usage(message)) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
        Err(CommandError::Failure(message)) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
