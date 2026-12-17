mod measure;
mod report;
use crate::cfg::Cfg;
use report::Report;
use std::{
    collections::BTreeMap,
    env,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
};

const USAGE: &str = "Usage: airr bench [--dir DIR] [--list | --case NAME] [--jit] [--input N] [--build-samples N] [--samples N] [--save FILE | --compare FILE] [--threshold PERCENT]";

struct Options {
    dir: PathBuf,
    case: Option<String>,
    list: bool,
    jit: bool,
    input: i64,
    build_samples: usize,
    samples: usize,
    save: Option<PathBuf>,
    compare: Option<PathBuf>,
    threshold: f64,
}

impl Options {
    fn parse(args: &[OsString]) -> Result<Self, String> {
        let mut opts = Self {
            dir: "benchmarks".into(),
            case: None,
            list: false,
            jit: false,
            input: 65536,
            build_samples: 3,
            samples: 21,
            save: None,
            compare: None,
            threshold: 20.0,
        };
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            if arg == "--list" {
                opts.list = true;
                continue;
            }
            if arg == "--jit" {
                if !cfg!(feature = "mlir") {
                    return Err("--jit requires --features mlir".into());
                }
                opts.jit = true;
                continue;
            }
            let value = args.next().ok_or_else(|| {
                format!("unexpected or incomplete option {}", arg.to_string_lossy())
            })?;
            match arg.to_str() {
                Some("--dir") => opts.dir = value.into(),
                Some("--case") => {
                    opts.case = Some(
                        value
                            .to_str()
                            .ok_or("expected a UTF-8 benchmark name")?
                            .into(),
                    )
                }
                Some("--input") => {
                    opts.input = value
                        .to_str()
                        .and_then(|v| v.parse().ok())
                        .filter(|n| *n >= 0)
                        .ok_or("expected nonnegative --input")?
                }
                Some("--samples" | "--build-samples") => {
                    let count = value
                        .to_str()
                        .and_then(|v| v.parse::<usize>().ok())
                        .filter(|n| (1..=100_000).contains(n))
                        .ok_or("expected a sample count between 1 and 100000")?;
                    if arg == "--samples" {
                        opts.samples = count;
                    } else {
                        opts.build_samples = count;
                    }
                }
                Some("--save") => opts.save = Some(value.into()),
                Some("--compare") => opts.compare = Some(value.into()),
                Some("--threshold") => {
                    opts.threshold = value
                        .to_str()
                        .and_then(|v| v.parse::<f64>().ok())
                        .filter(|n| n.is_finite() && *n >= 0.0)
                        .ok_or("expected a finite nonnegative percentage")?
                }
                _ => return Err(format!("unknown option {}", arg.to_string_lossy())),
            }
        }
        if opts.save.is_some() && opts.compare.is_some() {
            return Err("--save and --compare are separate operations".into());
        }
        if opts.list && opts.case.is_some() {
            return Err("select either --list or --case".into());
        }
        Ok(opts)
    }
}

fn pairs(dir: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    let mut pairs = BTreeMap::new();
    for e in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let p = e.map_err(|e| e.to_string())?.path();
        if !p.is_dir() {
            continue;
        }
        let name = p
            .file_name()
            .and_then(OsStr::to_str)
            .ok_or("pair name must be UTF-8")?
            .to_owned();
        if !p.join("workload.rs").is_file() || !p.join("workload.airr").is_file() {
            return Err(format!(
                "{} needs workload.airr and workload.rs",
                p.display()
            ));
        }
        pairs.insert(name, p);
    }
    if pairs.is_empty() {
        return Err(format!("no benchmark pairs in {}", dir.display()));
    }
    Ok(pairs)
}

fn version(tool: &OsStr) -> Result<String, String> {
    let out = crate::rust_crates::toolchain_command(tool)
        .arg("--version")
        .output()
        .map_err(|e| format!("{tool:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{tool:?} --version returned {}", out.status));
    }
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .next()
        .unwrap_or("")
        .into())
}

pub fn command(args: &[OsString], cfg: &Cfg) -> Result<(), crate::CommandError> {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        println!("{USAGE}");
        return Ok(());
    }
    let opts = Options::parse(args)
        .map_err(|reason| crate::CommandError::Usage(format!("{reason}\n{USAGE}")))?;
    run(opts, cfg).map_err(Into::into)
}

fn run(opts: Options, cfg: &Cfg) -> Result<(), String> {
    let mut pairs = pairs(&opts.dir)?;
    if let Some(name) = &opts.case {
        pairs.retain(|n, _| n == name);
        if pairs.is_empty() {
            return Err(format!("unknown benchmark {name}"));
        }
    }
    if opts.list {
        for name in pairs.keys() {
            println!("{name}");
        }
        return Ok(());
    }
    let old = opts.compare.as_deref().map(Report::load).transpose()?;
    let compiler = env::current_exe().map_err(|e| e.to_string())?;
    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    #[cfg(unix)]
    let host = rustix::system::uname()
        .nodename()
        .to_string_lossy()
        .into_owned();
    #[cfg(windows)]
    let host = env::var("COMPUTERNAME").unwrap_or_else(|_| "unknown".into());
    #[cfg(target_os = "linux")]
    let status = fs::read_to_string("/proc/self/status").map_err(|e| e.to_string())?;
    #[cfg(target_os = "linux")]
    let cpus = status
        .lines()
        .find_map(|line| line.strip_prefix("Cpus_allowed_list:"))
        .ok_or("missing CPU affinity from /proc/self/status")?
        .trim()
        .to_owned();
    #[cfg(not(target_os = "linux"))]
    let cpus = format!(
        "{} available",
        std::thread::available_parallelism().map_err(|e| e.to_string())?
    );
    let mut report = Report {
        version: 2,
        jit: opts.jit,
        machine: format!("{}-{}@{}", env::consts::ARCH, env::consts::OS, host.trim()),
        cpus,
        profile: if cfg!(debug_assertions) {
            "debug"
        } else {
            "release"
        }
        .into(),
        cfg: cfg.flags(),
        rustc: version(&rustc)?,
        input: opts.input,
        cases: BTreeMap::new(),
    };
    println!(
        "{}  cpus={}  input={}  builds={}  warm samples={}  compiler={}",
        report.machine, report.cpus, opts.input, opts.build_samples, opts.samples, report.profile
    );
    for (name, dir) in pairs {
        let case = measure::measure(&name, &dir, &opts, &cfg.for_build(true), &compiler, &rustc)?;
        case.print(&name);
        report.cases.insert(name, case);
    }
    if let Some(old) = &old {
        report.compare(old, opts.threshold, opts.case.is_some())?;
    }
    if let Some(path) = opts.save {
        report.save(&path)?;
        println!("saved {}", path.display());
    }
    Ok(())
}
