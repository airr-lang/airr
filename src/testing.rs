use crate::{check, diagnostic::Diagnostic, modules::Project};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

const USAGE: &str = "Usage: airr test [FILE.airr] [NAME_FILTER] [--list] [--exact] [--ignored | --include-ignored] [--doc] [--offline] [--backend=bun] [--cfg FLAG]";

#[derive(Default, PartialEq)]
enum Ignored {
    #[default]
    Skip,
    Only,
    Include,
}

#[derive(Default)]
struct Options {
    file: Option<PathBuf>,
    filter: Option<String>,
    list: bool,
    exact: bool,
    doc: bool,
    offline: bool,
    #[cfg(feature = "ts")]
    bun: bool,
    ignored: Ignored,
}

impl Options {
    fn parse(args: &[OsString]) -> Result<Self, String> {
        let mut options = Self::default();
        for arg in args {
            match arg.to_str() {
                Some("--ignored") if options.ignored != Ignored::Include => {
                    options.ignored = Ignored::Only
                }
                Some("--include-ignored") if options.ignored != Ignored::Only => {
                    options.ignored = Ignored::Include
                }
                Some("--exact") => options.exact = true,
                Some("--doc") => options.doc = true,
                Some("--list") => options.list = true,
                Some("--offline") => options.offline = true,
                #[cfg(feature = "ts")]
                Some("--backend=bun") if !options.bun => options.bun = true,
                Some(flag) if flag.starts_with('-') => {
                    return Err(format!("unknown option {flag}"));
                }
                _ if Path::new(arg).extension() == Some(OsStr::new("airr")) => {
                    if options.file.replace(PathBuf::from(arg)).is_some() {
                        return Err("expected one test file".into());
                    }
                }
                Some(filter) if options.filter.is_none() => options.filter = Some(filter.into()),
                _ => return Err("expected one UTF-8 test name filter".into()),
            }
        }
        Ok(options)
    }

    fn files(&self) -> Result<Vec<PathBuf>, Diagnostic> {
        if let Some(path) = &self.file {
            return Ok(vec![path.clone()]);
        }
        let cwd = env::current_dir()?;
        let (manifest, _) = crate::modules::Manifest::for_source(&cwd)?;
        let root = manifest.as_ref().map(|m| m.dir.as_path()).unwrap_or(&cwd);
        let mut files: Vec<_> = crate::modules::library_entry(root)?.into_iter().collect();
        let main = root.join("src/main.airr");
        if main.try_exists()? {
            files.push(main);
        }
        let tests = root.join("tests");
        if tests.try_exists()? {
            for entry in fs::read_dir(&tests)? {
                let path = entry?.path();
                if path.extension() == Some(OsStr::new("airr")) && path.is_file() {
                    files.push(path);
                }
            }
        }
        files.sort();
        files.dedup();
        Ok(files)
    }
}

fn suite_name(path: &Path) -> String {
    let stem = path.file_stem().unwrap_or_default().to_string_lossy();
    if path.parent().and_then(Path::file_name) == Some(OsStr::new("tests")) {
        format!("tests.{stem}")
    } else {
        stem.into_owned()
    }
}

#[derive(Default)]
struct Summary {
    selected: usize,
    failed: usize,
    filtered: usize,
    file_errors: usize,
    ignored: usize,
}

fn run(
    options: Options,
    cfg: &crate::cfg::Cfg,
    out: &mut impl Write,
    err: &mut impl Write,
) -> io::Result<bool> {
    let mut summary = Summary::default();
    let files = match options.files() {
        Ok(files) => files,
        Err(e) => {
            writeln!(err, "{}", e.at("AirR.toml"))?;
            return Ok(false);
        }
    };
    for path in files {
        let source_name = path.to_string_lossy();
        let arena = typed_arena::Arena::new();
        let suite = suite_name(&std::path::absolute(&path)?);
        let project = match Project::open(&path, None, suite, &arena, true, cfg) {
            Ok(project) => project,
            Err(error) => {
                writeln!(err, "{}", error.at(&source_name))?;
                summary.file_errors += 1;
                continue;
            }
        };
        for (index, module) in project.modules.iter().enumerate().filter(|(_, m)| m.owned) {
            // Generate tests only in this runner. A normal build never
            // appends assertion code to the script or function body.
            let mut samples = Vec::new();
            for f in &module.file.functions {
                for (i, row) in f.contract.samples.iter().enumerate() {
                    let input = arena.alloc(row.assertion(f));
                    let body = crate::parser::parse_from_line(input, row.pos.line, cfg, true)
                        .map(|file| file.script.statements)
                        .map_err(|e| e.diagnostic);
                    samples.push(crate::parser::TestCase {
                        name: arena.alloc(format!("{}::plan[{}]", f.name, i + 1)),
                        pos: row.pos,
                        is_async: false,
                        returns: None,
                        ignored: false,
                        doc: false,
                        expected_error: None,
                        imports: vec![],
                        body,
                    });
                }
            }
            for case in module.file.tests.iter().chain(&samples) {
                let name = format!("{}.{}", module.name, case.name);
                if (options.doc && !case.doc)
                    || (options.ignored == Ignored::Only && !case.ignored)
                    || options.filter.as_ref().is_some_and(|filter| {
                        if options.exact {
                            name != *filter
                        } else {
                            !name.contains(filter)
                        }
                    })
                {
                    summary.filtered += 1;
                    continue;
                }
                if options.list {
                    summary.selected += 1;
                    writeln!(out, "{name}")?;
                    continue;
                }
                if case.ignored && options.ignored == Ignored::Skip {
                    summary.ignored += 1;
                    writeln!(out, "test {name} ... ignored")?;
                    continue;
                }
                summary.selected += 1;
                let mut captured = crate::runtime::CapturedOutput::default();
                let result =
                    check::check_file(&project, index, Some(case)).and_then(|mut program| {
                        let Some(p) = program.as_mut() else { return Ok(()) };
                        #[cfg(feature = "mlir")]
                        if !cfg.is_ts() && !p.needs_rust(&project) {
                            return crate::execute(
                                program,
                                &module.source,
                                summary.selected,
                                crate::runtime::Host {
                                    process: &mut crate::runtime::Process::capturing(captured.clone()),
                                    input: None,
                                    output: &mut captured,
                                    error: &mut std::io::stderr(),
                                },
                            ).map(|_| ());
                        }
                        crate::aot::run_test(&project, p, &module.source, case.pos, &mut captured)
                    });
                let failure = match (result, case.expected_error) {
                    (Ok(_), None) => None,
                    (Ok(_), Some(kind)) => Some(Diagnostic::new(
                        "AssertionError",
                        case.pos,
                        format!("expected {kind}, test completed successfully"),
                    )),
                    (Err(e), Some(kind)) if e.test_body_error && e.kind == kind => None,
                    (Err(mut e), Some(kind)) => {
                        e.message
                            .push_str(&format!(" (expected {kind} from the test body)"));
                        Some(e)
                    }
                    (Err(e), None) => Some(e),
                };
                if let Some(error) = failure {
                    summary.failed += 1;
                    writeln!(out, "test {name} ... FAILED")?;
                    writeln!(err, "{name}\n{}", error.at(&module.source))?;
                    let captured = captured.bytes();
                    if !captured.is_empty() {
                        writeln!(err, "captured stdout")?;
                        err.write_all(&captured)?;
                    }
                } else {
                    writeln!(out, "test {name} ... ok")?;
                }
            }
        }
    }
    if options.list {
        write!(out, "{} listed", summary.selected)?;
    } else {
        write!(
            out,
            "{} passed, {} failed",
            summary.selected - summary.failed,
            summary.failed
        )?;
    }
    if summary.ignored > 0 {
        write!(out, ", {} ignored", summary.ignored)?;
    }
    write!(out, ", {} filtered out", summary.filtered)?;
    if summary.file_errors > 0 {
        let label = if summary.file_errors == 1 {
            "file error"
        } else {
            "file errors"
        };
        write!(out, ", {} {label}", summary.file_errors)?;
    }
    writeln!(out)?;
    Ok(summary.failed == 0 && summary.file_errors == 0)
}

pub fn command(args: &[OsString], cfg: &crate::cfg::Cfg) -> ExitCode {
    if matches!(args, [flag] if flag == "--help" || flag == "-h") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    #[cfg(not(feature = "ts"))]
    if args.iter().any(|arg| arg == "--backend=bun") {
        eprintln!("{}", crate::TS_DISABLED);
        return ExitCode::FAILURE;
    }
    let options = match Options::parse(args) {
        Ok(options) => options,
        Err(reason) => {
            eprintln!("{reason}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let mut cfg = cfg.clone();
    #[cfg(feature = "ts")]
    if options.bun {
        cfg.runtime = crate::cfg::Runtime::Bun;
    }
    cfg.offline |= options.offline;
    match run(options, &cfg, &mut io::stdout(), &mut io::stderr()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("IoError  {error}");
            ExitCode::FAILURE
        }
    }
}
