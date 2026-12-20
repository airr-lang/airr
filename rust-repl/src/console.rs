use crate::{
    Config, Profile, Report, RustRepl, Session, SessionLost, Startup, Table, split_header,
};
use anyhow::{Context, Result, bail, ensure};
use std::fs;
use std::io::{self, BufRead, IsTerminal, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

static CANCELLED: AtomicBool = AtomicBool::new(false);

extern "C" fn cancel(_: libc::c_int) {
    CANCELLED.store(true, Ordering::Relaxed);
}

pub(crate) fn check_interrupt() -> Result<()> {
    ensure!(
        !CANCELLED.load(Ordering::Relaxed),
        "compilation interrupted"
    );
    Ok(())
}

const HELP: &str = "  --toolchain NAME       use one rustup toolchain for the session
  --debug, --release     choose the session build profile (default: debug)
  --profile NAME         equivalent to --debug or --release
  --manifest-path FILE   load a Cargo package's direct dependencies
  -p, --package NAME     workspace package
  --features LIST        package features, separated by commas
  --offline              disable Cargo network access
  --locked               require the existing Cargo lockfile
  --rc FILE              replace the default startup script
  --notebook             JSON lines transport for the shared Jupyter kernel
  --no-rc                ignore startup code and default dependencies
  --cache-dir DIR        override the per-user cache directory
  -e, --eval CODE        evaluate one cell, repeat for more cells

With no -e, read cells from stdin. Begin with a --- delimited dependency
block to choose dependencies. Use :toolchain, :profile, :deps, :reset, :quit.
Only run trusted projects and startup scripts.";

#[derive(Debug)]
pub struct UsageError(String);

impl std::fmt::Display for UsageError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for UsageError {}

pub trait Frontend {
    /// Alternate workers and, if unavailable, how to enable them.
    const BACKENDS: &'static [(&'static str, Option<&'static str>)] = &[];
    const COMMAND_HELP: &'static str = "";
    const BANNER: Option<&'static str> = None;

    /// Inspect frontend metadata without resolving dependencies or loading startup code.
    fn query(_active: Option<&Self>, _input: &str) -> Result<Option<String>> {
        Ok(None)
    }

    fn eval(&mut self, source: &str) -> Result<Report>;
    fn session(&self) -> Option<&Session>;
    fn active(&self) -> bool {
        self.session().is_some()
    }
    fn reset(&mut self) -> Result<()>;
    fn has_rust_header(header: &Table) -> bool;

    /// Language-specific continuation beyond unclosed delimiters.
    fn continues(_input: &str) -> bool {
        false
    }

    fn default_profile(_cwd: &Path) -> Result<Profile> {
        Ok(Profile::default())
    }

    /// Byte offset of the replacement and candidates. Never initialize or
    /// evaluate a session to answer a completion request.
    fn complete(_active: Option<&Self>, before: &str) -> (usize, Vec<String>) {
        (before.len(), Vec::new())
    }
}

impl Frontend for RustRepl {
    fn eval(&mut self, source: &str) -> Result<Report> {
        self.eval(source)
    }
    fn session(&self) -> Option<&Session> {
        self.session()
    }
    fn reset(&mut self) -> Result<()> {
        self.reset()
    }
    fn has_rust_header(_: &Table) -> bool {
        true
    }
}

fn display(report: Report) -> Result<()> {
    print!("{}", report.stdout);
    eprint!("{}", report.stderr);
    if let Some(value) = report.result {
        println!("{value}");
    }
    io::stdout().flush()?;
    if let Some(message) = report.error {
        bail!("{message}");
    }
    Ok(())
}

pub type LineEditor<'a, F> = dyn FnMut(Option<&F>, &str, &str) -> Result<Option<String>> + 'a;

fn read_cells<F: Frontend>(
    mut run: impl FnMut(&mut Option<F>, &str) -> Result<Report>,
    mut editor: Option<&mut LineEditor<'_, F>>,
    initial: Option<&str>,
) -> Result<()> {
    let mut backend = None;
    if let Some(source) = initial {
        display(run(&mut backend, source)?)?;
    }
    let interactive = io::stdin().is_terminal();
    if interactive {
        let banner = match F::BANNER {
            Some(banner) => banner.to_owned(),
            None => run(&mut backend, ":toolchain")?.stdout,
        };
        println!("{}  (:help for commands)", banner.trim_end());
    }
    let mut input = String::new();
    let mut header = false;
    loop {
        let prompt = if input.is_empty() { "> " } else { "... " };
        let line = if interactive && let Some(read) = editor.as_mut() {
            read(backend.as_ref(), &input, prompt)?
        } else {
            if interactive {
                print!("{prompt}");
                io::stdout().flush()?;
            }
            // Stdin::lines holds a lock. Release it before the line editor
            // needs stdin, including its fallback on a dumb terminal.
            io::stdin().lines().next().transpose()?
        };
        let Some(line) = line else {
            if !input.is_empty() {
                display(run(&mut backend, &input)?)?;
            }
            break;
        };
        if input.is_empty() {
            if matches!(line.trim(), ":quit" | ":exit") {
                break;
            }
            if line.trim().is_empty() {
                continue;
            }
        }
        if line.trim() == "---" && (header || input.is_empty()) {
            header = !header;
        }
        input.push_str(&line);
        input.push('\n');
        if header || (!line.trim().is_empty() && F::continues(&input)) {
            continue;
        }
        if !input.starts_with("---")
            && !line.trim().is_empty()
            && let Err(error) = syn::parse_str::<syn::Block>(&format!("{{\n{input}\n}}"))
            && error
                .to_string()
                .contains("cannot parse string into token stream")
        {
            continue;
        }
        if let Err(e) = run(&mut backend, &input).and_then(display) {
            if !interactive {
                return Err(e);
            }
            eprintln!("{e:#}");
        }
        input.clear();
    }
    Ok(())
}

pub fn run<F: Frontend>(
    program: &str,
    rc_name: &str,
    args: impl Iterator<Item = String>,
    open: impl Fn(Config, Startup) -> Result<F>,
) -> Result<()> {
    run_with_editor(program, rc_name, args, open, None)
}

pub fn run_with_editor<F: Frontend>(
    program: &str,
    rc_name: &str,
    args: impl Iterator<Item = String>,
    open: impl Fn(Config, Startup) -> Result<F>,
    editor: Option<&mut LineEditor<'_, F>>,
) -> Result<()> {
    run_with_initial(program, rc_name, args, open, editor, None)
}

/// Submit an optional first input before reading the rest of the same session.
pub fn run_with_initial<F: Frontend>(
    program: &str,
    rc_name: &str,
    mut args: impl Iterator<Item = String>,
    open: impl Fn(Config, Startup) -> Result<F>,
    editor: Option<&mut LineEditor<'_, F>>,
    initial: Option<&str>,
) -> Result<()> {
    let mut config = Config::default();
    let mut profile = None;
    let mut rc = None;
    let mut skip = false;
    let mut inputs = Vec::new();
    let mut notebook = false;
    let mut help = String::from("[OPTIONS] [-e CODE]...\n");
    for (name, reason) in F::BACKENDS {
        let option = format!("  --backend={name}");
        let description = reason.unwrap_or("select an alternate session backend");
        help.push_str(&format!("{option:<25}{description}\n"));
    }
    help.push_str(HELP);
    let usage = |reason: &str| UsageError(format!("{reason}\nUsage: {program} {help}"));
    while let Some(flag) = args.next() {
        let mut value = || {
            args.next()
                .ok_or_else(|| usage(&format!("expected an argument for {flag}")))
        };
        match flag.as_str() {
            "-h" | "--help" => {
                println!("Usage: {program} {help}{}", F::COMMAND_HELP);
                return Ok(());
            }
            "-V" | "--version" => {
                println!("{program} {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            "--toolchain" => config.toolchain = Some(value()?),
            flag if let Some(name) = flag.strip_prefix("--backend=")
                && let Some((_, reason)) = F::BACKENDS.iter().find(|(s, _)| *s == name) =>
            {
                if let Some(reason) = reason {
                    anyhow::bail!("{reason}");
                }
                ensure!(config.backend.is_none(), usage("select one REPL backend"));
                config.backend = Some(name.to_owned());
            }
            "--debug" | "--release" | "--profile" => {
                let selected = match flag.as_str() {
                    "--debug" => Profile::Debug,
                    "--release" => Profile::Release,
                    _ => value()?
                        .parse::<Profile>()
                        .map_err(|e| usage(&e.to_string()))?,
                };
                ensure!(
                    profile.is_none_or(|p| p == selected),
                    usage("conflicting REPL profiles, choose debug or release")
                );
                profile = Some(selected);
            }
            "--manifest-path" => config.manifest_path = Some(value()?.into()),
            "-p" | "--package" => config.package = Some(value()?),
            "--features" => config.features.push(value()?),
            "--offline" => config.offline = true,
            "--locked" => config.locked = true,
            "--cache-dir" => config.cache_dir = Some(value()?.into()),
            "--rc" => rc = Some(value()?),
            "--no-rc" => skip = true,
            "--notebook" => notebook = true,
            "-e" | "--eval" => inputs.push(value()?),
            _ => return Err(usage(&format!("unknown option {flag}")).into()),
        }
    }
    ensure!(!skip || rc.is_none(), usage("choose --rc or --no-rc"));
    ensure!(
        !notebook || inputs.is_empty(),
        usage("--notebook cannot be combined with -e")
    );
    let cwd = std::env::current_dir()?;
    let mut original = None;
    let mut origin = String::new();
    let mut run = |backend: &mut Option<F>, source: &str| -> Result<Report> {
        let select_profile = || match profile {
            Some(profile) => Ok(profile),
            None => F::default_profile(&cwd),
        };
        let text = |s: String| Report {
            stdout: s.clone(),
            output: s,
            ..Report::default()
        };
        match source.trim() {
            "" => return Ok(Report::default()),
            ":profile" => {
                let profile = match backend.as_ref().and_then(Frontend::session) {
                    Some(session) => session.profile(),
                    None => select_profile()?,
                };
                return Ok(text(format!("{profile}\n")));
            }
            ":toolchain" => {
                if let Some(name) = &config.backend {
                    return Ok(text(format!("{name}\n")));
                }
                let version = match backend.as_ref().and_then(Frontend::session) {
                    Some(session) => session.toolchain().to_owned(),
                    None => crate::toolchain::Toolchain::select(&config)?.version,
                };
                return Ok(text(format!("{version}\n")));
            }
            ":help" => return Ok(text(format!("{program} {help}{}\n", F::COMMAND_HELP))),
            ":reset" => {
                backend.as_mut().context("no session yet")?.reset()?;
                return Ok(Report::default());
            }
            ":deps" => {
                let mut s = format!("pwd: {}\n", cwd.display());
                if let Some(name) = &config.backend {
                    s.push_str(&format!(
                        "profile: {}\nbackend: {name}\n",
                        select_profile()?
                    ));
                } else if let Some(session) = backend.as_ref().and_then(Frontend::session) {
                    let (cached, built) = session.dependency_counts();
                    s.push_str(&format!(
                        "profile: {}\nsource: {origin}\nCargo artifacts: {cached} reused, {built} built\n",
                        session.profile()
                    ));
                } else {
                    s.push_str("waiting for the first input\n");
                }
                return Ok(text(s));
            }
            _ => {}
        }
        if let Some(output) = F::query(backend.as_ref(), source.trim())? {
            return Ok(text(output));
        }
        let (header, body) = split_header(source)?;
        if let Some(active) = backend.as_mut() {
            if notebook && header.is_some() {
                ensure!(
                    header == original,
                    "dependencies changed, restart the kernel and run the dependency cell first"
                );
                return active.eval(body);
            }
            return active.eval(source);
        }
        let mut options = config.clone();
        options.profile = select_profile()?;
        let selected = options.profile;
        let inline = header.as_ref().is_some_and(F::has_rust_header);
        origin = if let Some(path) = &config.manifest_path {
            ensure!(
                !inline,
                "choose --manifest-path or an inline dependency header"
            );
            path.canonicalize()?.display().to_string()
        } else if inline {
            "inline".into()
        } else if notebook && config.backend.is_none() {
            discover(&cwd, &mut options)?
        } else {
            "defaults".into()
        };
        // A notebook may request completions long before its first cell.
        // Keep startup files and dependencies out of that path.
        let script = if skip {
            Startup::default()
        } else if let Some(path) = &rc {
            Startup::read(path)?
        } else {
            Startup::home(rc_name)?
        };
        let mut candidate = open(options, script)?;
        let result = candidate.eval(source);
        if candidate.active() {
            profile = Some(selected);
            original = header;
            *backend = Some(candidate);
        }
        result
    };
    if notebook {
        serve(run)
    } else if inputs.is_empty() {
        read_cells(run, editor, initial)
    } else {
        let mut backend = None;
        for source in inputs {
            display(run(&mut backend, &source)?)?;
        }
        Ok(())
    }
}

fn discover(cwd: &Path, config: &mut Config) -> Result<String> {
    let file = cwd.join("Cargo.rust-repl.toml");
    if file.try_exists()? {
        let read = || -> Result<Table> {
            let table = fs::read_to_string(&file)?.parse::<Table>()?;
            crate::startup::dependencies(Some(table), cwd)
        };
        config.dependencies = read().with_context(|| file.display().to_string())?;
        return Ok(file.display().to_string());
    }
    let file = cwd.join("Cargo.toml");
    if file.try_exists()? {
        config.manifest_path = Some(file.clone());
        return Ok(file.display().to_string());
    }
    Ok("defaults".into())
}

fn serve<F: Frontend>(mut run: impl FnMut(&mut Option<F>, &str) -> Result<Report>) -> Result<()> {
    use serde_json::json;
    let mut backend = None;
    // SAFETY: this standalone process owns SIGINT. The handler only performs
    // a lock-free atomic store. Compiler children reset it on exec.
    let old = unsafe { libc::signal(libc::SIGINT, cancel as *const () as libc::sighandler_t) };
    if old == libc::SIG_ERR as libc::sighandler_t {
        return Err(io::Error::last_os_error().into());
    }
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        CANCELLED.store(false, Ordering::Relaxed);
        let request: serde_json::Value = serde_json::from_str(&line?)?;
        let reply = if let Some(before) = request.get("complete").and_then(|v| v.as_str()) {
            let (start, matches) = F::complete(backend.as_ref(), before);
            json!({"matches": matches, "cursor_start": before[..start].chars().count()})
        } else if let Some(source) = request.as_str() {
            match run(&mut backend, source) {
                Ok(r) => {
                    let mut reply = json!({"stdout":r.stdout,"stderr":r.stderr,"result":r.result,"error":r.error});
                    if let Some(html) = r.html {
                        reply["html"] = html.into();
                    }
                    reply
                }
                Err(e) => json!({"error":format!("{e:#}"),"lost":e.is::<SessionLost>()}),
            }
        } else {
            json!({"error":"invalid REPL request"})
        };
        writeln!(out, "{reply}")?;
        out.flush()?;
    }
    Ok(())
}
