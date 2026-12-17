use super::{Options, report::Case};
use crate::cfg::Cfg;
use crate::rust_crates::toolchain_command;
#[cfg(feature = "mlir")]
use crate::{check, cpu::JitWorkload, dialect, modules::Project, value::Ty};
use libloading::Library;
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    ffi::OsStr,
    fs,
    hint::black_box,
    path::Path,
    process::{Command, Output},
    time::Instant,
};

#[derive(Deserialize)]
struct BuildInfo {
    stages_ns: BTreeMap<String, u64>,
    inputs: Vec<String>,
    result: Option<String>,
}

fn checked(command: &mut Command) -> Result<(Output, u64), String> {
    let start = Instant::now();
    let output = command.output().map_err(|e| format!("{command:?}: {e}"))?;
    let ns = nanos(start);
    if !output.status.success() {
        return Err(format!(
            "{command:?} returned {}\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok((output, ns))
}

fn nanos(start: Instant) -> u64 {
    start.elapsed().as_nanos() as u64
}

type Function = unsafe extern "C" fn(i64, *mut i64) -> i32;

struct Native {
    call: Function,
    #[cfg(not(target_os = "macos"))]
    _library: Library,
}

impl Native {
    fn open(path: &Path) -> Result<Self, String> {
        // SAFETY: this is a freshly built trusted benchmark module. The AirR
        // signature was checked against the Rust adapter before loading it.
        let library = unsafe { Library::new(path) }.map_err(|e| e.to_string())?;
        // SAFETY: both adapters export exactly this C signature. Keep the
        // library alive in Self until every synchronous call has returned.
        let call = unsafe {
            *library
                .get::<Function>(b"workload\0")
                .map_err(|e| e.to_string())?
        };
        // Darwin's linker lacks -z nodelete. A parallel workload may leave
        // detached workers alive until this benchmark process exits.
        #[cfg(target_os = "macos")]
        std::mem::forget(library);
        Ok(Self {
            call,
            #[cfg(not(target_os = "macos"))]
            _library: library,
        })
    }

    fn sample(&self, n: i64) -> Result<(i64, u64), String> {
        let n = black_box(n);
        let mut result = 0;
        let start = Instant::now();
        // SAFETY: result is aligned, writable and lives across the call.
        let status = unsafe { (self.call)(n, &raw mut result) };
        let duration = nanos(start);
        if status != 0 {
            return Err(format!("workload returned status {status}"));
        }
        Ok((black_box(result), duration))
    }
}

// Stable fingerprint for detecting edits to a pair, including its Rust wrapper.
fn fingerprint(parts: &[&[u8]]) -> String {
    let mut hash = 0xcbf29ce484222325_u64;
    for part in parts {
        for byte in (part.len() as u64).to_le_bytes().iter().chain(part.iter()) {
            hash = (hash ^ u64::from(*byte)).wrapping_mul(0x100000001b3);
        }
    }
    format!("{hash:016x}")
}

const WRAPPER: &str = r#"
#[unsafe(no_mangle)]
pub extern "C" fn workload(n: i64, out: &mut i64) -> i32 {
    match std::panic::catch_unwind(|| reference::workload(n)) {
        Ok(value) => { *out = value; 0 }
        Err(_) => 1,
    }
}
"#;

/// Compile a paired Rust workload that has Cargo dependencies. Each sample
/// rebuilds the workload and ABI wrapper; only dependencies share a target dir.
fn cargo_reference(
    manifest: &toml::Table,
    dir: &Path,
    wrapper: &str,
    cfg: &Cfg,
    output: &Path,
) -> Result<u64, String> {
    let sample = tempfile::tempdir().map_err(|e| e.to_string())?;
    let mut manifest = manifest.clone();
    if let Some(deps) = manifest
        .get_mut("dependencies")
        .and_then(toml::Value::as_table_mut)
    {
        for (_, dep) in deps.iter_mut() {
            if let Some(path) = dep.get("path").and_then(toml::Value::as_str) {
                dep["path"] = dir
                    .join(path)
                    .canonicalize()
                    .map_err(|e| e.to_string())?
                    .to_string_lossy()
                    .as_ref()
                    .into();
            }
        }
    }
    manifest.insert("workspace".into(), toml::Table::new().into());
    manifest.insert(
        "lib".into(),
        toml::Table::from_iter([
            ("name".into(), "airr_bench_reference".into()),
            ("path".into(), "reference.rs".into()),
            (
                "crate-type".into(),
                vec![toml::Value::String("cdylib".into())].into(),
            ),
        ])
        .into(),
    );
    let path = sample.path().join("Cargo.toml");
    fs::write(
        &path,
        toml::to_string(&manifest).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    let lock = dir.join("Cargo.lock");
    let lock = if lock.is_file() {
        fs::read(lock).map_err(|e| e.to_string())?
    } else {
        include_bytes!("../../Cargo.lock").to_vec()
    };
    fs::write(sample.path().join("Cargo.lock"), lock).map_err(|e| e.to_string())?;
    fs::write(sample.path().join("reference.rs"), wrapper).map_err(|e| e.to_string())?;
    let cache = crate::rust_crates::cache_dir().map_err(|e| e.to_string())?;
    let mut cmd = toolchain_command(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    cmd.current_dir(dir)
        .args([
            "rustc",
            "--release",
            "--lib",
            "--message-format=json-render-diagnostics",
            "--manifest-path",
        ])
        .arg(path)
        .arg("--target-dir")
        .arg(sample.path().join("target"))
        .env("CARGO_BUILD_BUILD_DIR", cache.join("bench-rust"));
    if cfg.offline {
        cmd.arg("--offline");
    }
    cmd.args(["--", "-Coverflow-checks=yes"]);
    if cfg!(target_os = "linux") {
        cmd.arg("-Clink-arg=-Wl,-z,nodelete");
    }
    for flag in cfg.flags() {
        cmd.arg("--cfg").arg(flag);
    }
    let (built, elapsed) = checked(&mut cmd)?;
    for item in serde_json::Deserializer::from_slice(&built.stdout).into_iter::<serde_json::Value>()
    {
        let item = item.map_err(|e| e.to_string())?;
        if item["reason"] == "compiler-artifact" && item["target"]["name"] == "airr_bench_reference"
        {
            let from = item["filenames"][0]
                .as_str()
                .ok_or("missing Rust benchmark library")?;
            fs::copy(from, output).map_err(|e| e.to_string())?;
            return Ok(elapsed);
        }
    }
    Err("Cargo did not report the Rust benchmark library".into())
}

#[cfg(feature = "mlir")]
fn compile_jit(path: &Path, cfg: &Cfg) -> Result<JitWorkload, String> {
    let source = path.to_string_lossy();
    let arena = typed_arena::Arena::new();
    let project = Project::open(path, None, source.to_string(), &arena, false, cfg)
        .map_err(|e| e.at(&source))?;
    let (params, checked) = check::native_entry(&project, "workload").map_err(|e| e.at(&source))?;
    let output = &checked.steps[checked.outputs[0]].ty;
    let scalar = project
        .result_items(output, crate::diagnostic::Position::START)
        .map_or(output, |(ok, _)| ok);
    if params != [Ty::I64] || scalar != &Ty::I64 {
        return Err("paired workload needs one i64 parameter and an i64 success value".into());
    }
    let unit = dialect::Unit::build(&checked, &source).map_err(|e| e.at(&source))?;
    JitWorkload::compile(&unit, &source).map_err(|e| e.at(&source))
}

pub(super) fn measure(
    name: &str,
    dir: &Path,
    opts: &Options,
    cfg: &Cfg,
    compiler: &Path,
    rustc: &OsStr,
) -> Result<Case, String> {
    let airr = dir.join("workload.airr");
    let rust = dir
        .join("workload.rs")
        .canonicalize()
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    let a_source = fs::read(&airr).map_err(|e| format!("{}: {e}", airr.display()))?;
    let r_source = fs::read(&rust).map_err(|e| format!("{}: {e}", rust.display()))?;
    let manifest = dir.join("Cargo.toml");
    let manifest = if manifest.is_file() {
        Some(fs::read_to_string(manifest).map_err(|e| e.to_string())?)
    } else {
        None
    };
    let mut sources = vec![a_source.as_slice(), r_source.as_slice(), WRAPPER.as_bytes()];
    if let Some(m) = &manifest {
        sources.push(m.as_bytes());
    }
    let mut case = Case {
        sources: fingerprint(&sources),
        ..Case::default()
    };
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let wrapper = temp.path().join("reference.rs");
    let rust_path = rust.to_str().ok_or("Rust benchmark path must be UTF-8")?;
    let reference = format!("#[path = {rust_path:?}] mod reference;\n{WRAPPER}");
    let manifest: Option<toml::Table> = manifest
        .map(|s| toml::from_str(&s).map_err(|e| e.to_string()))
        .transpose()?;
    fs::write(&wrapper, &reference).map_err(|e| e.to_string())?;
    let a_lib = temp
        .path()
        .join("airr")
        .with_extension(std::env::consts::DLL_EXTENSION);
    let r_lib = temp
        .path()
        .join("rust")
        .with_extension(std::env::consts::DLL_EXTENSION);
    for i in 0..opts.build_samples {
        for is_airr in [i % 2 == 0, i % 2 != 0] {
            if is_airr {
                let mut cmd = Command::new(compiler);
                cmd.env_remove("AIRR_TEST_IR_DIR")
                    .args([
                        "build",
                        "--release",
                        "--emit=cdylib",
                        "--entry",
                        "workload",
                        "--timings",
                    ])
                    .arg(&airr)
                    .arg("-o")
                    .arg(&a_lib);
                for flag in cfg.flags() {
                    cmd.arg("--cfg").arg(flag);
                }
                let (out, elapsed) = checked(&mut cmd)?;
                let info: BuildInfo = serde_json::from_slice(&out.stdout)
                    .map_err(|e| format!("invalid AirR build report: {e}"))?;
                if info.inputs != ["i64"] || info.result.as_deref() != Some("i64") {
                    return Err(
                        "paired workload needs one i64 parameter and an i64 success value".into(),
                    );
                }
                case.record("airr.build", elapsed);
                case.record(
                    "airr.build.process_overhead",
                    elapsed.saturating_sub(info.stages_ns.values().sum()),
                );
                for (phase, ns) in info.stages_ns {
                    case.record(&format!("airr.build.{phase}"), ns);
                }
            } else if let Some(manifest) = &manifest {
                case.record(
                    "rust.build",
                    cargo_reference(manifest, dir, &reference, cfg, &r_lib)?,
                );
            } else {
                let mut cmd = toolchain_command(rustc);
                cmd.args([
                    "--edition=2024",
                    "--crate-type=cdylib",
                    "-Copt-level=3",
                    "-Coverflow-checks=yes",
                ]);
                for flag in cfg.flags() {
                    cmd.arg("--cfg").arg(flag);
                }
                let (_, elapsed) = checked(cmd.arg(&wrapper).arg("-o").arg(&r_lib))?;
                case.record("rust.build", elapsed);
            }
        }
    }
    let modes = if opts.jit { 3 } else { 2 };
    #[cfg(feature = "mlir")]
    let mut jit = None;
    #[cfg(feature = "mlir")]
    if opts.jit {
        for _ in 0..opts.build_samples {
            let start = Instant::now();
            let compiled = compile_jit(&airr, cfg)?;
            case.record("jit.build", nanos(start));
            jit = Some(compiled);
        }
    }
    let start = Instant::now();
    let a = Native::open(&a_lib)?;
    case.record("airr.load", nanos(start));
    let start = Instant::now();
    let r = Native::open(&r_lib)?;
    case.record("rust.load", nanos(start));
    let mut expected = None;
    for round in 0..(opts.samples + 3) {
        for offset in 0..modes {
            let (mode, (value, ns)) = match (round + offset) % modes {
                0 => ("airr", a.sample(opts.input)?),
                1 => ("rust", r.sample(opts.input)?),
                #[cfg(not(feature = "mlir"))]
                _ => unreachable!("JIT unavailable"),
                #[cfg(feature = "mlir")]
                _ => {
                    let start = Instant::now();
                    let value = jit
                        .as_ref()
                        .unwrap()
                        .call(black_box(opts.input))
                        .map_err(|e| e.at(&airr.to_string_lossy()))?;
                    ("jit", (black_box(value), nanos(start)))
                }
            };
            if let Some(prior) = expected
                && value != prior
            {
                return Err(format!(
                    "{name}: checksum mismatch for input {}: {mode} returned {value}, expected {prior}",
                    opts.input
                ));
            }
            expected = Some(value);
            if round == 0 {
                case.record(&format!("{mode}.first_call"), ns);
            }
            if round >= 3 {
                case.record(&format!("{mode}.run"), ns);
            }
        }
    }
    case.checksum = expected.unwrap();
    Ok(case)
}
