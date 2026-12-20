//! AirR's frontend owns the checked history. Values live only in the worker.
mod commands;
pub(crate) use commands::Mode;
pub(crate) mod completion;
mod help;
pub(crate) use help::python_docs;
mod syntax;
mod table;
mod terminal;
use crate::{aot, cfg::Cfg, check, modules::Project, parser, rust_crates::CargoProject};
use anyhow::{Context, Result, anyhow, bail, ensure};
use rust_repl::{
    Config, Profile, Report, Session, Startup, Table, append_defaults,
    console::{self, Frontend},
    resolve_paths, split_header,
};
use std::{borrow::Cow, ffi::OsString, fs, path::Path};

pub(crate) fn run(args: &[OsString], cfg: &Cfg) -> Result<(), crate::CommandError> {
    run_session(args, cfg, None)
}

pub(crate) fn interactive_file(
    file: &std::ffi::OsStr,
    cfg: &Cfg,
) -> Result<(), crate::CommandError> {
    let path = file
        .to_str()
        .ok_or_else(|| crate::CommandError::Usage("-i requires a UTF-8 path".into()))?;
    // Keep whitespace and quotes in the filename across the command boundary.
    let path = serde_json::Value::from(path);
    run_session(&["--no-rc".into()], cfg, Some(&format!(":load {path}")))
}

fn run_session(
    args: &[OsString],
    cfg: &Cfg,
    initial: Option<&str>,
) -> Result<(), crate::CommandError> {
    // Outside the compiler workspace rustup may default to stable.
    let args = ["--toolchain".to_owned(), crate::rust_crates::toolchain()]
        .into_iter()
        .chain(args.iter().map(|s| s.to_string_lossy().into_owned()));
    let mut terminal = terminal::Terminal::default();
    let sources = typed_arena::Arena::new();
    console::run_with_initial(
        "airr repl",
        ".airrrc",
        args,
        |config, startup| {
            let mut cfg = cfg.for_build(config.profile == Profile::Release);
            cfg.offline = config.offline;
            #[cfg(feature = "ts")]
            if config.backend.as_deref() == Some("bun") {
                cfg.runtime = crate::cfg::Runtime::Bun;
            }
            Ok(AirRepl {
                files: crate::modules::SessionFiles::new(&sources),
                cfg,
                config,
                startup,
                session: None,
                #[cfg(feature = "ts")]
                bun: None,
                signatures: Default::default(),
                failed: false,
                history: String::new(),
                line_ends: Vec::new(),
                statements: 0,
                slots: Default::default(),
                slot_modules: Vec::new(),
                dropped: Vec::new(),
                published_records: 0,
                imported_records: Default::default(),
                dir: tempfile::tempdir()?,
                packages: Table::new(),
                completions: Default::default(),
                display: Default::default(),
            })
        },
        Some(&mut |active, prior, prompt| terminal.read(active, prior, prompt)),
        initial,
    )
    .map_err(|e| {
        if e.is::<console::UsageError>() {
            crate::CommandError::Usage(e.to_string())
        } else {
            crate::CommandError::Failure(format!("{e:#}"))
        }
    })
}

struct AirRepl<'a> {
    files: crate::modules::SessionFiles<'a>,
    cfg: Cfg,
    config: Config,
    startup: Startup,
    session: Option<Session>,
    #[cfg(feature = "ts")]
    bun: Option<crate::ts::repl::Worker>,
    signatures: crate::rust_crates::SessionSignatures,
    failed: bool,
    history: String,
    line_ends: Vec<usize>,
    statements: usize,
    slots: check::ReplSlots,
    slot_modules: Vec<String>,
    dropped: Vec<(usize, String)>,
    published_records: usize,
    imported_records: std::collections::BTreeSet<String>,
    dir: tempfile::TempDir,
    packages: Table,
    completions: std::rc::Rc<completion::Completions>,
    display: table::Display,
}

fn project_manifest(cwd: &Path) -> Result<Option<Table>> {
    let path = cwd.join("AirR.toml");
    match fs::read_to_string(&path) {
        Ok(text) => text
            .parse()
            .map(Some)
            .with_context(|| path.display().to_string()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).with_context(|| path.display().to_string()),
    }
}

fn dependencies(mut header: Table, base: &Path) -> Result<(Table, Table)> {
    fn take(table: &mut Table, base: &Path) -> Result<Table> {
        let mut deps = match table.remove("dependencies") {
            Some(toml::Value::Table(t)) => t,
            None => Table::new(),
            _ => bail!("expected a dependencies table"),
        };
        resolve_paths(&mut deps, base)?;
        Ok(deps)
    }
    let packages = take(&mut header, base)?;
    let mut rust = match header.remove("rust") {
        Some(toml::Value::Table(t)) => t,
        None => Table::new(),
        _ => bail!("expected [rust.dependencies]"),
    };
    let crates = take(&mut rust, base)?;
    ensure!(
        header.is_empty() && rust.is_empty(),
        "AirR headers accept [dependencies] and [rust.dependencies]"
    );
    Ok((packages, crates))
}

impl AirRepl<'_> {
    fn start(&mut self, header: Option<Table>) -> Result<()> {
        let cwd = std::env::current_dir()?;
        let (mut packages, mut crates) = dependencies(header.unwrap_or_default(), &cwd)?;
        let base = self
            .startup
            .path
            .as_deref()
            .and_then(Path::parent)
            .unwrap_or(&cwd);
        let (defaults, rust_defaults) =
            dependencies(self.startup.manifest.clone().unwrap_or_default(), base)?;
        append_defaults(&mut crates, &self.config.dependencies);
        #[cfg(feature = "ts")]
        let mut ts = None;
        if let Some(mut manifest) = project_manifest(&cwd)? {
            let profiles = crate::cfg::Profiles::read(&manifest)
                .map_err(anyhow::Error::msg)
                .context("AirR.toml")?;
            if let Cow::Owned(cfg) = profiles.apply(Cow::Borrowed(&self.cfg)) {
                self.cfg = cfg;
            }
            #[cfg(feature = "ts")]
            if self.cfg.is_ts() {
                ts = manifest.remove("ts");
            }
            manifest.retain(|k, _| k == "dependencies" || k == "rust");
            let (local_packages, local_crates) = dependencies(manifest, &cwd)?;
            append_defaults(&mut packages, &local_packages);
            append_defaults(&mut crates, &local_crates);
        }
        append_defaults(&mut packages, &defaults);
        append_defaults(&mut crates, &rust_defaults);
        self.packages = packages;
        #[cfg(feature = "ts")]
        if self.cfg.is_ts() {
            ensure!(
                crates.is_empty()
                    && self.config.manifest_path.is_none()
                    && self.config.package.is_none()
                    && self.config.features.is_empty(),
                "Bun REPL does not support Rust dependencies or Cargo options"
            );
            self.bun = Some(crate::ts::repl::Worker::start(ts)?);
            return Ok(());
        }
        let mut private = Table::new();
        if !self.packages.is_empty() {
            let rust = crate::modules::session_crates(self.dir.path(), &self.packages)
                .map_err(|e| anyhow!(e.at("AirR.toml")))?;
            self.signatures
                .link_packages(rust, &mut private)
                .map_err(anyhow::Error::msg)?;
        }
        let support = CargoProject::new(&cwd, self.cfg.offline).map_err(anyhow::Error::msg)?;
        ensure!(
            !crates
                .keys()
                .any(|k| k.replace('-', "_") == "airr_host_std"),
            "airr-host-std is reserved"
        );
        crates.insert(
            "airr-host-std".into(),
            toml::Value::Table(Table::from_iter([
                (
                    "features".into(),
                    toml::Value::Array(vec![
                        "calendar".into(),
                        "clocks".into(),
                        "fastrand".into(),
                        "json".into(),
                        "glob".into(),
                        "regex".into(),
                        "repl".into(),
                        "shutil".into(),
                        "subprocess".into(),
                        "tempfile".into(),
                        "base64".into(),
                        "csv".into(),
                        "hashlib".into(),
                        "tomllib".into(),
                        "uuid".into(),
                        "textwrap".into(),
                        "unicode".into(),
                        "similar".into(),
                        "url".into(),
                        "entities".into(),
                        "pydoc".into(),
                        "compression".into(),
                        "archives".into(),
                        "shell".into(),
                        "containers".into(),
                    ]),
                ),
                (
                    "path".into(),
                    support
                        .support_dir
                        .join("std")
                        .to_string_lossy()
                        .as_ref()
                        .into(),
                ),
            ])),
        );
        let mut config = self.config.clone();
        config.dependencies = crates;
        self.session = Some(Session::open_with_packages(config, private)?);
        Ok(())
    }

    fn submit(&mut self, code: &str, mode: Mode) -> Result<Report> {
        let offset = self.line_ends.last().copied().unwrap_or(0);
        let lines = code.bytes().filter(|&b| b == b'\n').count() + 1;
        let input = format!("{}{code}\n", self.history);
        let file = self.dir.path().join("cell.airr");
        let location = |line: usize| {
            let index = self.line_ends.partition_point(|&end| end < line);
            let start = if index == 0 {
                0
            } else {
                self.line_ends[index - 1]
            };
            let source = if index < self.line_ends.len() {
                format!("<repl input {}>", index + 1)
            } else {
                "<repl>".into()
            };
            (source, line - start)
        };
        let locate = |source: &str, mut pos: crate::diagnostic::Position| {
            if source == "<repl>" || Path::new(source) == file {
                let (source, line) = location(pos.line);
                pos.line = line;
                (source, pos)
            } else {
                (source.to_owned(), pos)
            }
        };
        let render = |mut e: crate::diagnostic::Diagnostic, source: &str| {
            let (source, pos) = locate(e.file.take().as_deref().unwrap_or(source), e.pos);
            e.pos = pos;
            e.at(&source)
        };
        let error = |e| anyhow!(render(e, "<repl>"));
        if mode.timed() {
            let current = parser::parse_from_line(code, 1, &self.cfg, false)
                .map_err(|e| anyhow!(e.diagnostic.at("<repl>")))?;
            ensure!(
                current.declarations.is_empty()
                    && matches!(current.script.statements.as_slice(), [s]
                        if s.binding.is_none() && s.pattern.is_none() && s.destination.is_empty()),
                "timing requires one expression"
            );
        }
        // Only the native worker needs a second parse to select Rust
        // dependencies. Avoid rustdoc on unrelated crates.
        let mut crates = Table::new();
        if let Some(session) = &self.session {
            let mut names = parser::qualified_names(&input);
            let parsed = parser::parse_from_line(&input, 1, &self.cfg, false)
                .map_err(|e| error(e.diagnostic))?;
            names.extend(parsed.imports.iter().map(|i| i.path[0]));
            crates = session.resolved_dependencies().clone();
            crates.retain(|name, _| {
                name != "airr_host_std" && !name.starts_with("__airr_pkg_") && names.contains(name)
            });
        }
        let manifest = Table::from_iter([
            ("dependencies".into(), self.packages.clone().into()),
            (
                "rust".into(),
                Table::from_iter([("dependencies".into(), crates.into())]).into(),
            ),
        ]);
        #[cfg(feature = "ts")]
        let manifest = match &self.bun {
            Some(worker) => worker.manifest(manifest),
            None => manifest,
        };
        fs::write(
            self.dir.path().join("AirR.toml"),
            toml::to_string(&manifest)?,
        )?;
        let arena = typed_arena::Arena::new();
        let mut project = Project::open_with_cargo(
            &file,
            Some(input.clone()),
            "<repl>".into(),
            &arena,
            false,
            &self.cfg,
            crate::modules::RustInputs::Session {
                files: &self.files,
                rust: self.session.as_mut().map(|s| (&mut self.signatures, s)),
                dropped: &self.dropped,
            },
        )
        .map_err(error)?;
        project.modules[0].source = "<repl>".into();
        project.modules[0].artifact_source = "<repl>".into();
        project.record_dependency_sites = true;
        let statements = &project.modules[0].file.script.statements;
        let count = statements.len();
        let current = statements
            .get(self.statements..)
            .context("REPL input changed the preceding statements")?;
        // Earlier cells have already displayed their tail Result. Checking
        // the accumulated script must not turn it into a discarded value.
        project.warned_results.get_mut().extend(
            statements
                .iter()
                .take(self.statements)
                .filter_map(|s| s.position().map(|pos| (0, pos))),
        );
        // Imports and declarations can change how earlier statements resolve.
        // Keep their source and recheck it if the dependency set, source or
        // configuration changes. Owned submodules don't use SessionFiles.
        let modules = || project.modules.iter().skip(1).map(|m| &m.identity);
        let stable = !self.files.take_changes() && !project.modules.iter().skip(1).any(|m| m.owned);
        let same_modules = stable && modules().eq(&self.slot_modules);
        let simple = self.session.is_some()
            && stable
            && parser::parse_from_line(code, 1, &self.cfg, false).is_ok_and(|f| {
                f.script.statements.len() == current.len()
                    && f.declarations.is_empty()
                    && !f.no_panic
                    && !f.disabled
            });
        let history = if simple && same_modules {
            check::ReplHistory::Reuse(&self.slots)
        } else {
            check::ReplHistory::Verify(&self.slots)
        };
        let query =
            simple && table::query_candidate(current, |name| self.completions.is_frame(name));
        let (program, mut scope) =
            check::check_repl(&project, &self.dropped, history, self.statements, query)
                .map_err(error)?;
        if matches!(mode, Mode::TimeIt)
            && let Some(name) = scope
                .moved
                .iter()
                .chain(&scope.conditional_moves)
                .find(|name| {
                    #[cfg(feature = "ts")]
                    if let Some(worker) = &self.bun {
                        return worker.has_binding(name);
                    }
                    self.session.as_ref().is_some_and(|s| s.has_binding(name))
                })
        {
            bail!(":timeit cannot repeatedly move a binding: {name}");
        }
        #[cfg(feature = "ts")]
        if let Some(worker) = &mut self.bun {
            let report = worker.submit(&project, self.statements, &scope, &location, mode)?;
            if report.error.is_none() {
                self.completions = self
                    .completions
                    .capture(&project, |n| worker.has_binding(n), scope)
                    .into();
                self.line_ends.push(offset + lines);
                self.statements = count;
                self.history = input;
            }
            return Ok(report);
        }
        let session = self.session.as_mut().context("missing REPL session")?;
        let mut observation = false;
        let mut slot = None;
        let mut report = if count == self.statements
            && project.modules[0].file.structs.len() == self.published_records
        {
            // Imports and functions are already checked. With no new body
            // or record definitions there is nothing to send to the worker.
            Report::default()
        } else if let Some(program) = program {
            let mut records = self.imported_records.clone();
            let prepared = aot::repl_cell(
                &project,
                &program,
                self.statements,
                self.published_records,
                &mut records,
                &scope.moved,
                session,
                &locate,
            );
            let (mut cell, preview) = if let Some(prepared) = prepared {
                prepared
            } else {
                records.clone_from(&self.imported_records);
                aot::package_cell(
                    &project, self.statements, &scope, &mut records, session, code, &location,
                )
                .map_err(error)?
                .context("this AirR input cannot be retained by the structured REPL backend; try a separate function or airr run")?
            };
            mode.prepare(&mut cell)?;
            preview.apply(&mut cell, self.display.rows, self.display.cols);
            if cell.reusable && cell.consumed.is_empty() && cell.consumed_on_success.is_empty() {
                observation = scope.unchanged && cell.outputs.is_empty();
                slot = scope.slot.take().filter(|s| match &cell.outputs[..] {
                    [] => session.has_binding(&s.name),
                    [output] => output.name == s.name,
                    _ => false,
                });
            }
            let report = session.submit(cell)?;
            if report.error.is_none() {
                self.published_records = project.modules[0].file.structs.len();
                self.imported_records = records;
            }
            report
        } else {
            Report::default()
        };
        if let Some(message) = &mut report.error {
            table::annotate(message, current, &self.completions.tables, |pos| {
                render(
                    crate::diagnostic::Diagnostic::new("ResultError", pos, ""),
                    "<repl>",
                )
            });
        } else {
            if !same_modules || !scope.slots_valid {
                self.slots.clear();
                self.slot_modules = modules().cloned().collect();
            }
            let mut index = self
                .completions
                .capture(&project, |n| session.has_binding(n), scope);
            table::receive(
                &mut report,
                &mut index.tables,
                slot.as_ref().map(|s| s.name.as_str()),
                self.display,
            );
            self.completions = index.into();
            self.line_ends.push(offset + lines);
            if observation && report.moved.is_empty() {
                // The worker has run this query. Preserve source locations
                // without checking it again on every subsequent submission.
                self.history.extend(std::iter::repeat_n('\n', lines));
            } else {
                if let Some(slot) = slot
                    && report.moved.is_empty()
                    && session.has_binding(&slot.name)
                {
                    self.slots.insert(self.statements, slot);
                }
                self.history = input;
                self.statements = count;
            }
        }
        Ok(report)
    }
}

impl Frontend for AirRepl<'_> {
    #[cfg(feature = "ts")]
    const BACKENDS: &'static [(&'static str, Option<&'static str>)] = &[("bun", None)];
    #[cfg(not(feature = "ts"))]
    const BACKENDS: &'static [(&'static str, Option<&'static str>)] =
        &[("bun", Some(crate::TS_DISABLED))];
    const BANNER: Option<&'static str> = Some(concat!("AirR ", env!("CARGO_PKG_VERSION")));
    const COMMAND_HELP: &'static str = commands::HELP;

    fn query(active: Option<&Self>, source: &str) -> Result<Option<String>> {
        if source == ":display" {
            return Ok(Some(
                active.map(|a| a.display).unwrap_or_default().describe(),
            ));
        }
        commands::query(active.map(|a| a.completions.as_ref()), source)
    }

    fn default_profile(cwd: &Path) -> Result<Profile> {
        let Some(manifest) = project_manifest(cwd)? else {
            return Ok(Profile::default());
        };
        let Some(repl) = manifest.get("repl") else {
            return Ok(Profile::default());
        };
        let table = repl
            .as_table()
            .context("AirR.toml: expected a [repl] table")?;
        match table.get("profile") {
            Some(profile) => profile
                .as_str()
                .context("AirR.toml: repl.profile must be a string")?
                .parse()
                .context("AirR.toml: repl.profile"),
            None => Ok(Profile::default()),
        }
    }

    fn complete(active: Option<&Self>, before: &str) -> (usize, Vec<String>) {
        match active {
            Some(active) => active.completions.complete(before),
            None => completion::Completions::default().complete(before),
        }
    }

    fn session(&self) -> Option<&Session> {
        self.session.as_ref()
    }
    fn active(&self) -> bool {
        #[cfg(feature = "ts")]
        if self.bun.is_some() {
            return true;
        }
        self.session.is_some()
    }
    fn has_rust_header(header: &Table) -> bool {
        header.contains_key("rust")
    }
    fn continues(input: &str) -> bool {
        syntax::trailing_pipe(input)
    }
    fn reset(&mut self) -> Result<()> {
        if let Some(session) = self.session.as_mut() {
            session.reset()?;
        }
        #[cfg(feature = "ts")]
        if let Some(worker) = &mut self.bun {
            worker.reset()?;
        }
        self.history.clear();
        self.completions = Default::default();
        self.display = Default::default();
        self.line_ends.clear();
        self.statements = 0;
        self.slots.clear();
        self.slot_modules.clear();
        self.dropped.clear();
        self.published_records = 0;
        self.imported_records.clear();
        self.failed = false;
        Ok(())
    }
    fn eval(&mut self, source: &str) -> Result<Report> {
        ensure!(
            !self.failed,
            "startup failed, use :reset or start a new session"
        );
        let (mode, source) = commands::input(source)?;
        if matches!(mode, Mode::Drop) {
            let name = source.as_ref();
            ensure!(
                self.completions.is_frame(name),
                "no live Table or Query named {name}"
            );
            let session = self.session.as_mut().context("no session yet")?;
            let mut cell = session.cell();
            // Restore just this slot and let it go out of scope without saving
            // it again. Other bindings may still own shared snapshots.
            cell.preamble = "use airr_host_std as airr_std;".into();
            cell.consumed.insert(name.into());
            cell.inputs = Some(cell.consumed.clone());
            let report = session.submit(cell)?;
            if report.error.is_none() {
                self.dropped.push((self.statements, name.into()));
                std::rc::Rc::make_mut(&mut self.completions).remove_frame(name);
            }
            return Ok(report);
        }
        let (header, code) = split_header(&source)?;
        let mut init = Report::default();
        if !self.active() {
            self.start(header)?;
            if !self.startup.code.trim().is_empty() {
                self.failed = true;
                init = self
                    .submit(&self.startup.code.clone(), Mode::Eval)
                    .context("initializing AirR")?;
                if let Some(error) = &init.error {
                    bail!("initializing AirR: {}{error}", init.output);
                }
                self.failed = false;
            }
        } else {
            ensure!(
                header.is_none(),
                "dependencies are fixed, open a new session to change them"
            );
        }
        let mut report = if matches!(mode, Mode::Display) {
            self.display.configure(code)?;
            Report::default()
        } else if code.trim().is_empty() {
            Report::default()
        } else {
            self.submit(code, mode).map_err(|e| {
                if init.output.is_empty() {
                    e
                } else {
                    e.context(init.output.clone())
                }
            })?
        };
        report.prepend(init);
        Ok(report)
    }
}
