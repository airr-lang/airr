use crate::{check, modules::Project, value::Ty};
use std::{collections::{BTreeMap, BTreeSet}, fmt::Write};
#[cfg(feature = "compiler")]
use crate::{cfg::Cfg, rust_crates::CargoProject, snapshots::Snapshots};
#[cfg(feature = "compiler")]
use std::{ffi::{OsStr, OsString}, fs, path::{Path, PathBuf}, process::Command, time::Instant};

mod adapter;
mod airr {
    airr_embed::compiler_modules!();
}
#[cfg(feature = "compiler")]
mod cargo;
mod chunks;
mod columns;
#[cfg(any(feature = "cpp", all(feature = "web-packages", target_arch = "wasm32")))]
pub(crate) mod cpp;
mod directory;
#[cfg(feature = "compiler")]
pub(crate) mod extract;
mod flow;
mod host;
mod numeric;
pub(crate) mod preview;
pub use preview::Preview;
mod record_views;
mod slice_loop;
pub(crate) mod source_map;
mod structured;
#[cfg(feature = "compiler")]
pub(crate) use structured::{repl_cell, package_cell};

#[derive(Clone, Copy, Default, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Lowering {
    #[default]
    Auto,
    Structured,
    Checked,
}

fn source_header(file: &str) -> String {
    let file = serde_json::to_string(file).unwrap();
    format!("// airr-source {file}")
}

impl Project<'_> {
    // Keep compiler markers distinct from comments supplied by embedded Rust.
    // Compact output consumes them only after the structured emitter has finished.
    fn marker_prefix(&self) -> &'static str {
        if self.compact { "// airr @" } else { "// airr " }
    }

    fn source_comment(&self, module: usize, pos: crate::diagnostic::Position) -> String {
        self.file_comment(&self.modules[module].artifact_source, pos)
    }

    fn file_comment(&self, file: &str, pos: crate::diagnostic::Position) -> String {
        let prefix = self.marker_prefix();
        let (line, column) = (pos.line, pos.column);
        if file == self.modules[0].artifact_source.as_ref() {
            format!("{prefix}{line}:{column}")
        } else {
            let file = serde_json::to_string(file).unwrap();
            format!("{prefix}{file}:{line}:{column}")
        }
    }
}

#[cfg(feature = "compiler")]
const USAGE: &str = "Usage: airr build FILE [--offline] [--release] [--emit=exe|staticlib|cdylib] [--emit=rust|cargo|source-map] [--entry FUNCTION] [-o PATH] [--timings]
       airr build FILE --emit=rust [--source-map] [-o PATH]
       airr build FILE --emit=cpp [--entry FUNCTION] [-o PATH.cpp] (cpp feature, FILE may be a library directory, pub fn in .hpp, pub extern \"C\" fn in .h)
       airr build FILE --emit=cpp-single [--cpp-headers] [--entry MODULE::FUNCTION] [-o PATH.cpp] (one self-contained source with optional .hpp and .h)
       airr build FILE --emit=cpp-split [--entry MODULE::FUNCTION] [-o PATH.cpp] (one source per public module and shared .hpp and .h)
       Add --source-map to any C++ output for AirR #line directives and local names (embeds local paths, compile with -g -O0).
       airr build FILE --emit=ts|ts-module|npm [--backend=bun|browser] [-o PATH] [--timings] (ts feature)
       airr build FILE --emit=ts|ts-module --source-map [-o PATH] (ts feature)
       airr build --backend=bun FILE [--emit=exe] [-o PATH] [--timings] (Bun AOT)
       airr build FILE --emit=proof-worker --entry FUNCTION [-o PATH] [--offline] [--release]
       airr build FILE --emit=rust-module [-o PATH] [--offline] [--release]
       airr build FILE --emit=proof-ir [--entry DECLARATION[,IMPORT...]] [--proof-library [--depth N] [--local-frames N] [--local-terms N] [--expansion N]] [-o PATH] [--offline] [--release]
       airr build FILE --emit=proof-ir --proof-target EXPORT --entry THEOREM --strategy FUNCTION [-o PATH] [--offline]
       airr build [DIRECTORY] [--offline] [--release] [--layout=in-place|staged]
Proof options: --proof-depth N, --proof-memory SIZE, --proof-axioms=airr-strict|lean-compatible, --proof-report, --proof-worker NAME@DEVICE=PATH, --locked (proof locks are always read-only).
Host Rust preview: --lower=auto|structured|checked with --emit=rust.
With --emit=cargo, use --allow-local-paths to keep machine-specific relative paths without prompting.
Host rewrites: --rewrite=direct|known|search, --explain-rewrites (checked i64 expressions).
Local compiler plugins: --trust-plugins (authorize native code), --explain-plugins.
Directory builds require both AirR.toml and Cargo.toml.
Use --resource-report for loop storage diagnostics in generated host scripts.
Use --emit-vc PATH or --replay-vc PATH to bind verification evidence to generated Rust.
Use --reuse-vc PATH to recheck matching units and prove misses, optionally with --emit-vc.
Use --reuse-goals PATH for individual goals, --vc-profile for timings, --contract PATH for a checked task.
Use --lean-validator EXE to require a trusted Lean checker for integer rewrites, SIMT sums and CuTe groups.
Use --use-lean FUNC:OP FILE.lean for a trusted local script or --use-proof FUNC:OP FILE.ndjson for a readA proof.
Replace FUNC:OP with a proof fn name to finish its open goals, including with --emit=proof-ir.
Use --vc-report for proof counts. --vc=smt checks solver hints during generation.
--vc=z3_without_native (default) tries native proofs first and trusts Z3 for unresolved goals.
--vc=z3_only uses trusted Z3 answers for VC solving.
All modes accept --vc=z3_without_native|native|smt|z3_only, --compact (omit Rust source location comments) or --no-compact.";

#[cfg(feature = "compiler")]
fn usage(reason: impl std::fmt::Display) -> crate::CommandError {
    crate::CommandError::Usage(format!("{reason}\n{USAGE}"))
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Exe,
    ProofWorker,
    #[cfg(feature = "compiler")]
    Static,
    #[cfg(feature = "compiler")]
    Shared,
}

#[cfg(feature = "compiler")]
pub fn command(args: &[OsString], cfg: &Cfg) -> Result<(), crate::CommandError> {
    let (mut file, mut output, mut entry) = (None, None, None);
    let (mut proof_target, mut strategy) = (None, None);
    let mut layout = None;
    let mut kind = Kind::Exe;
    let mut lowering = Lowering::Auto;
    let mut emit_target = false;
    let mut emit_cargo = false;
    let mut allow_local_paths = false;
    let mut emit_module = false;
    #[cfg(feature = "cpp")]
    let mut cpp_layout = cpp::Layout::Headers;
    #[cfg(feature = "cpp")]
    let mut cpp_headers = false;
    #[cfg(feature = "ts")]
    let mut ts_output = None;
    let mut emit_proof = false;
    let mut proof_library = false;
    let mut proof_limits = Vec::new();
    let mut emit_map = false;
    let mut sidecar = false;
    let native_debug = false;
    let (mut release, mut timings, mut emit_rust) = (false, false, false);
    let mut cfg = cfg.clone();
    let mut plugins = crate::plugins::Options::default();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("-o") => output = Some(PathBuf::from(args.next().ok_or_else(|| usage("-o requires a path"))?)),
            Some("--entry") => entry = Some(args.next().and_then(|s| s.to_str()).ok_or_else(|| usage("--entry requires a function name"))?),
            Some("--proof-target") => proof_target = Some(PathBuf::from(args.next().ok_or_else(|| usage("--proof-target requires a path"))?)),
            Some("--strategy") => strategy = Some(args.next().and_then(|s| s.to_str()).ok_or_else(|| usage("--strategy requires a function name"))?),
            Some("--layout") => {
                let value = args.next().and_then(|s| s.to_str()).ok_or_else(|| usage("--layout requires in-place or staged"))?;
                layout = Some(crate::rust_crates::Layout::parse(value).map_err(usage)?);
            }
            Some(flag) if flag.starts_with("--layout=") => {
                layout = Some(crate::rust_crates::Layout::parse(
                    &flag["--layout=".len()..],
                ).map_err(usage)?);
            }
            Some("--lower=auto") => lowering = Lowering::Auto,
            Some("--lower=structured") => lowering = Lowering::Structured,
            Some("--lower=checked") => lowering = Lowering::Checked,
            Some("--release") => release = true,
            Some("--offline") => cfg.offline = true,
            Some("--vc=z3_without_native") => cfg.vc = crate::cfg::VcMode::Z3WithoutNative,
            Some("--vc=native") => cfg.vc = crate::cfg::VcMode::Native,
            Some("--vc=smt") => cfg.vc = crate::cfg::VcMode::Smt,
            Some("--vc=z3_only") => cfg.vc = crate::cfg::VcMode::Z3Only,
            Some("--vc-report") => cfg.vc_report = true,
            Some("--use-lean" | "--use-proof") => {
                let site = args.next().ok_or_else(|| usage("expected proof name or FUNC:OP"))?;
                let path = args.next().ok_or_else(|| usage("expected proof path"))?;
                cfg.select_evidence(arg, site, path).map_err(usage)?;
            }
            Some("--vc-profile") => cfg.vc_profile = true,
            Some("--contract" | "--lean-validator") => {
                let path = args
                    .next()
                    .ok_or_else(|| usage("expected proof option path"))?;
                cfg.proof_option(arg, path, None).map_err(usage)?;
            }
            Some("--emit-vc" | "--replay-vc" | "--reuse-vc" | "--reuse-goals") => {
                let path = args
                    .next()
                    .ok_or_else(|| usage("expected VC archive path"))?;
                cfg.vc_archive(arg, path).map_err(usage)?;
            }
            Some("--compact") => cfg.compact = Some(true),
            Some("--no-compact") => cfg.compact = Some(false),
            Some("--emit=cargo") => emit_cargo = true,
            Some("--allow-local-paths") => allow_local_paths = true,
            Some("--emit=source-map") => emit_map = true,
            Some("--source-map") => sidecar = true,
            Some("--emit=rust") => emit_rust = true,
            #[cfg(feature = "cpp")]
            Some("--cpp-headers") => cpp_headers = true,
            #[cfg(feature = "cpp")]
            Some(flag @ ("--emit=cpp" | "--emit=cpp-single" | "--emit=cpp-split")) => {
                if cfg.cpp { return Err(usage("select one C++ output")); }
                cfg.cpp = true;
                cpp_layout = match flag {
                    "--emit=cpp-single" => cpp::Layout::Single,
                    "--emit=cpp-split" => cpp::Layout::Split,
                    _ => cpp::Layout::Headers,
                };
            }
            #[cfg(not(feature = "cpp"))]
            Some("--emit=cpp" | "--emit=cpp-single" | "--emit=cpp-split" | "--cpp-headers") => return Err("C++ backend unavailable. Rebuild with tools/build-airr.rs core --cpp".to_owned().into()),
            Some("--emit=rust-module") => emit_module = true,
            #[cfg(not(feature = "ts"))]
            Some("--backend=bun" | "--backend=browser" | "--emit=ts" | "--emit=ts-module" | "--emit=npm") =>
                return Err(crate::TS_DISABLED.to_owned().into()),
            #[cfg(feature = "ts")]
            Some(backend @ ("--backend=bun" | "--backend=browser")) => {
                if cfg.is_ts() { return Err(usage("select one backend")); }
                cfg.runtime = if backend == "--backend=bun" {
                    crate::cfg::Runtime::Bun
                } else {
                    crate::cfg::Runtime::Browser
                };
            }
            #[cfg(feature = "ts")]
            Some(flag @ ("--emit=ts" | "--emit=ts-module" | "--emit=npm")) => {
                if ts_output.replace(flag).is_some() { return Err(usage("select one TypeScript output")); }
            }
            Some("--emit=proof-ir") => emit_proof = true,
            Some("--proof-worker") => {
                let value = args.next().and_then(|s| s.to_str())
                    .ok_or_else(|| usage("missing --proof-worker value"))?;
                cfg.proof_worker(value).map_err(usage)?;
            }
            Some(s) if s.starts_with("--proof-worker=") => {
                cfg.proof_worker(&s["--proof-worker=".len()..]).map_err(usage)?;
            }
            Some("--proof-library") => proof_library = true,
            Some(flag @ ("--proof-depth" | "--proof-memory")) => {
                let value = args.next().and_then(|s| s.to_str())
                    .ok_or_else(|| usage(format!("missing {flag} value")))?;
                cfg.set_proof_limit(flag, value).map_err(usage)?;
            }
            Some(s) if s.starts_with("--proof-depth=") || s.starts_with("--proof-memory=") => {
                let (flag, value) = s.split_once('=').unwrap();
                cfg.set_proof_limit(flag, value).map_err(usage)?;
            }
            Some(flag @ ("--depth" | "--local-frames" | "--local-terms" | "--expansion")) => {
                let value = args.next().and_then(|s| s.to_str())
                    .ok_or_else(|| usage(format!("missing {flag} value")))?;
                proof_limits.push((flag, value));
            }
            Some("--locked") => plugins.locked = true,
            Some("--trust-plugins") => plugins.trust = true,
            Some("--explain-plugins") => plugins.explain = true,
            Some("--explain-rewrites") => cfg.explain_rewrites = true,
            Some("--rewrite=direct") => cfg.rewrite_mode = crate::cfg::RewriteMode::Direct,
            Some("--rewrite=known") => cfg.rewrite_mode = crate::cfg::RewriteMode::Known,
            Some("--rewrite=search") => cfg.rewrite_mode = crate::cfg::RewriteMode::Search,
            Some("--proof-report") => cfg.proof_report = true,
            Some("--resource-report") => cfg.resource_report = true,
            Some(s) if s.starts_with("--proof-axioms=") => {
                cfg.set_proof_policy(&s["--proof-axioms=".len()..])
                    .map_err(usage)?;
            }
            Some("--timings") => timings = true,
            Some("--emit=exe" | "--emit=executable" | "--emit=staticlib" | "--emit=cdylib" | "--emit=proof-worker") => {
                if emit_target && (kind == Kind::ProofWorker || arg == "--emit=proof-worker") {
                    return Err(usage("--emit=proof-worker cannot be combined with another binary format"));
                }
                emit_target = true;
                kind = match arg.to_str().unwrap() {
                    "--emit=proof-worker" => Kind::ProofWorker,
                    "--emit=staticlib" => Kind::Static,
                    "--emit=cdylib" => Kind::Shared,
                    _ => Kind::Exe,
                };
            }
            Some("--help" | "-h") => {
                println!("{USAGE}");
                return Ok(());
            }
            _ if !arg.as_encoded_bytes().starts_with(b"-") && file.is_none() => {
                file = Some(PathBuf::from(arg))
            }
            _ => return Err(usage(format!("unexpected argument {}", arg.to_string_lossy()))),
        }
    }
    if lowering != Lowering::Auto && !emit_rust && !native_debug {
        return Err(usage("--lower requires --emit=rust"));
    }
    if allow_local_paths && !emit_cargo {
        return Err(usage("--allow-local-paths requires --emit=cargo"));
    }
    if kind == Kind::ProofWorker && entry.is_none() {
        return Err(usage("--emit=proof-worker requires --entry FUNCTION"));
    }
    let proof_budget = airr_proof_ir::LibraryBudget::for_shared_options(proof_library, proof_limits.iter().copied())
        .map_err(usage)?;
    if let Some((_, depth)) = proof_limits.iter().find(|(flag, _)| *flag == "--depth") {
        cfg.set_proof_limit("--proof-depth", depth).map_err(usage)?;
    }
    if proof_library && (!emit_proof || entry.is_none() || proof_target.is_some() || strategy.is_some()) {
        return Err(usage("--proof-library requires --emit=proof-ir and --entry with a theorem import"));
    }
    if (proof_target.is_some() || strategy.is_some())
        && !(emit_proof && proof_target.is_some() && entry.is_some() && strategy.is_some())
    {
        return Err(usage("an imported goal requires --emit=proof-ir, --proof-target, --entry and --strategy"));
    }
    if emit_proof
        && (emit_target
            || emit_rust
            || emit_cargo
            || emit_module
            || emit_map
            || timings
            || file.as_ref().is_none_or(|p| p.is_dir()))
    {
        return Err(usage(
            "--emit=proof-ir requires one source file without --timings or other output formats",
        ));
    }
    if emit_map
        && (emit_rust || emit_cargo || emit_module || file.as_ref().is_none_or(|p| p.is_dir()))
    {
        return Err(usage("--emit=source-map requires one source file and a single output format"));
    }
    if emit_rust && emit_cargo {
        return Err(usage("select either --emit=rust or --emit=cargo"));
    }
    let file = file.unwrap_or_else(|| PathBuf::from("."));
    cfg.validate_read().map_err(usage)?;
    #[cfg(feature = "cpp")]
    if cpp_headers {
        if !cfg.cpp {
            return Err(usage("--cpp-headers requires a C++ output"));
        }
        if cpp_layout == cpp::Layout::Single {
            cpp_layout = cpp::Layout::SingleHeaders;
        }
    }
    #[cfg(feature = "cpp")]
    let file = if cfg.cpp && file.is_dir() {
        crate::modules::library_entry(&file)
            .map_err(|e| e.at(&file.to_string_lossy()))?
            .ok_or_else(|| usage("--emit=cpp needs a library root in AirR.toml or src/lib.airr"))?
    } else {
        file
    };
    #[cfg(feature = "cpp")]
    if cfg.cpp {
        cfg.cpp_debug = sidecar;
        #[cfg(feature = "ts")]
        if cfg.is_ts() || ts_output.is_some() {
            return Err(usage("--emit=cpp cannot be combined with TypeScript output"));
        }
        if file.is_dir() || emit_target || emit_rust || emit_module || emit_proof || emit_cargo
            || emit_map || native_debug || cfg.compact.is_some() || layout.is_some()
        {
            return Err(usage("--emit=cpp requires a source file or library and a single output format"));
        }
    }
    let source_output = emit_rust;
    #[cfg(feature = "cpp")]
    let source_output = source_output || cfg.cpp;
    #[cfg(feature = "ts")]
    let source_output = source_output || matches!(ts_output, Some("--emit=ts" | "--emit=ts-module"));
    if native_debug && (file.is_dir() || source_output || emit_map || emit_module || emit_proof
        || emit_cargo || kind != Kind::Exe || cfg.is_ts())
    {
        return Err(usage("native debugging requires a single AirR source and a native executable"));
    }
    if sidecar && !source_output && !native_debug {
        return Err(usage("--source-map requires generated source code"));
    }
    #[cfg(feature = "ts")]
    if cfg.is_ts() || ts_output.is_some() {
        if file.is_dir() || layout.is_some() || emit_module || emit_proof || emit_cargo
            || emit_rust || emit_map || native_debug || entry.is_some() || kind != Kind::Exe
            || (emit_target && ts_output.is_some()) || cfg.compact.is_some()
        {
            return Err(usage("TypeScript requires one source file and a single output format"));
        }
        if !cfg.is_ts() {
            cfg.runtime = crate::cfg::Runtime::Portable;
        }
        if ts_output.is_none() && cfg.runtime != crate::cfg::Runtime::Bun {
            return Err(usage("browser requires --emit=ts, --emit=ts-module or --emit=npm"));
        }
    }
    if cfg.proof_request.is_some() && file.is_dir() {
        return Err(usage("a selected proof requires a single source file"));
    }
    if cfg.contract_file.is_some() && plugins.trust {
        return Err(usage("protected checks do not allow native plugins"));
    }
    crate::plugins::prepare(&file, &mut cfg, &plugins).map_err(|why| format!("PluginError  {why:#}"))?;
    let evidence = cfg.vc_input.as_ref().or(cfg.vc_output.as_ref());
    if evidence.is_some()
        || cfg.read_request.is_some()
        || cfg.contract_file.is_some()
        || cfg.validator.is_some()
    {
        if file.is_dir() || emit_proof || emit_cargo || emit_map {
            return Err(usage(
                "VC archives require a single host source and Rust or binary output",
            ));
        }
        if cfg.vc == crate::cfg::VcMode::Z3Only {
            return Err(usage("VC certificates require native verification"));
        }
        if cfg.vc_input.is_some() || cfg.vc != crate::cfg::VcMode::Smt {
            cfg.vc = crate::cfg::VcMode::Native;
        }
    }
    if emit_module
        && (file.is_dir() || emit_target || emit_rust || emit_cargo || entry.is_some() || timings)
    {
        return Err(usage("--emit=rust-module requires one source file without --entry, --timings or other output formats"));
    }
    if file.is_dir() {
        if entry.is_some() || emit_cargo || emit_rust || emit_target || output.is_some() || timings
        {
            return Err(usage("airr build DIRECTORY accepts --offline, --release, --layout, --compact and --no-compact"));
        }
        return directory::build(&file, &cfg.for_build(release), layout).map_err(Into::into);
    }
    if layout.is_some() {
        return Err(usage("--layout applies to directory builds"));
    }
    let stem = file
        .file_stem()
        .and_then(OsStr::to_str)
        .ok_or_else(|| usage("expected an AirR source file"))?;
    let default_module_output = emit_module && output.is_none();
    if default_module_output {
        let source = std::path::absolute(&file).map_err(|e| e.to_string())?;
        output = Some(directory::module_path(&source));
    }
    let output = output.unwrap_or_else(|| {
        #[cfg(feature = "cpp")]
        if cfg.cpp { return PathBuf::from(format!("{stem}.cpp")); }
        #[cfg(feature = "ts")]
        if let Some(flag) = ts_output {
            return if flag == "--emit=npm" { PathBuf::from("dist") } else { PathBuf::from(format!("{stem}.ts")) };
        }
        if emit_proof { return PathBuf::from(format!("{stem}.proof.ndjson")); }
        if emit_map { return PathBuf::from(format!("{stem}.debug.mlir")); }
        if emit_cargo {
            return PathBuf::from(format!("{stem}.cargo"));
        }
        if emit_rust {
            return PathBuf::from(format!("{stem}.airr.rs"));
        }
        PathBuf::from(match kind {
            Kind::Exe | Kind::ProofWorker => format!("{stem}{}", std::env::consts::EXE_SUFFIX),
            Kind::Static if cfg!(target_env = "msvc") => format!("{stem}.lib"),
            Kind::Static => format!("lib{stem}.a"),
            Kind::Shared => format!(
                "{}{stem}{}",
                std::env::consts::DLL_PREFIX,
                std::env::consts::DLL_SUFFIX
            ),
        })
    });
    #[cfg(all(feature = "ts", windows))]
    let output = if cfg.runtime == crate::cfg::Runtime::Bun
        && ts_output.is_none()
        && output.extension().is_none()
        && !output.is_dir()
    {
        output.with_extension("exe")
    } else {
        output
    };
    if file
        .canonicalize()
        .ok()
        .is_some_and(|p| output.canonicalize().ok().as_ref() == Some(&p))
    {
        return Err(usage("output would overwrite the AirR source"));
    }
    for path in cfg
        .vc_input
        .iter()
        .chain(&cfg.vc_output)
        .chain(&cfg.contract_file)
        .chain(&cfg.validator)
        .chain(cfg.read_request.as_ref().map(|r| &r.file))
        .chain(cfg.proof_request.as_ref().map(|r| &r.file))
    {
        // The two outputs can alias through a symlinked directory even
        // when neither final path has been created yet.
        let destination = |p: &Path| {
            let parent = p
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            Some(parent.canonicalize().ok()?.join(p.file_name()?))
        };
        if path == &output
            || destination(path).is_some_and(|p| Some(p) == destination(&output))
            || path
                .canonicalize()
                .is_ok_and(|p| output.canonicalize().ok() == Some(p))
        {
            return Err(usage("VC archive or proof and build output must be distinct"));
        }
    }
    if emit_rust && !sidecar && !timings && entry.is_none() && kind == Kind::Exe
        && let Some(source) = crate::server::compile(&file, &cfg, Some(crate::server::Build {
            release, compact: cfg.compact, lower: lowering,
        }))
    {
        return publish_text(&output, &source).map_err(Into::into);
    }
    let mut stages = BTreeMap::new();
    let mut clock = Instant::now();
    let mut stage = |name| {
        let now = Instant::now();
        stages.insert(name, now.duration_since(clock).as_nanos() as u64);
        clock = now;
    };
    let source = file.to_string_lossy();
    let arena = typed_arena::Arena::new();
    let mut cfg = cfg.for_build(release);
    #[cfg(feature = "ts")]
    if cfg.is_ts() {
        let artifact = crate::ts::cli::build(&file, &cfg, ts_output, &output, sidecar, &mut stage)?;
        stage("publish");
        if timings {
            println!("{}", serde_json::json!({"stages_ns": stages, "artifact": artifact.to_string_lossy()}));
        } else if ts_output == Some("--emit=npm") {
            println!("{}", artifact.display());
        }
        return Ok(());
    }
    if emit_module {
        cfg.prefix_rewrites = release && cfg.vc != crate::cfg::VcMode::Z3Only;
        let rust = directory::source(&file, &cfg)?;
        if default_module_output {
            return directory::write_expansion(&output, &rust).map_err(Into::into);
        }
        return publish_text(&output, &rust).map_err(Into::into);
    }
    let mut project = Project::open(&file, None, source.to_string(), &arena, false, &cfg)
        .map_err(|e| e.at(&source))?;
    #[cfg(feature = "cpp")]
    if cfg.cpp {
        stage("load_parse");
        project.record_native_calls = cfg.cpp_debug;
        cpp::build(&project, entry, &output, cpp_layout, &mut stage)?;
        stage("publish");
        if timings {
            println!("{}", serde_json::json!({"stages_ns": stages, "artifact": output.to_string_lossy()}));
        }
        return Ok(());
    }
    if emit_proof {
        check::check_file(&project, 0, None).map_err(|e| e.at(&source))?;
        let proof = if let (Some(path), Some(name), Some(tactic)) = (proof_target, entry, strategy) {
            if path.canonicalize().ok().is_some_and(|p| output.canonicalize().ok().as_ref() == Some(&p)) {
                return Err(usage("output would overwrite the proof target"));
            }
            let goal = airr_proof_ir::Pending::open_roots(&path, &[name.to_owned()])
                .and_then(|env| env.into_goal_with_policy(name, project.proof_options()))
                .inspect_err(|e| project.rejected_proof(name, e))
                .map_err(|e| format!("ProofError  {}: {name}: {e:#}", path.display()))?;
            check::prove_target(&project, goal, name, tactic)
        } else {
            let budget = proof_budget.map(|local| airr_proof_ir::LibraryBudget {
                depth: project.proof_budget.depth,
                arena_bytes: project.proof_budget.arena_bytes,
                ..local
            });
            proof_export(&project, entry, budget)
        }.map_err(|e| e.at(&source))?;
        return publish_text(&output, &proof).map_err(Into::into);
    }
    project.record_native_calls = true;
    stage("load_parse");
    let (inputs, checked) = if let Some(name) = entry {
        adapter::check_name(name)?;
        let (inputs, checked) = check::native_entry(&project, name).map_err(|e| e.at(&source))?;
        (inputs, Some(checked))
    } else {
        (
            vec![],
            check::check_file(&project, 0, None).map_err(|e| e.at(&source))?,
        )
    };
    stage("check");
    let symbol = entry.unwrap_or("airr_run");
    let directory = output
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let debug_source = if native_debug {
        let name = output.file_name().and_then(OsStr::to_str).ok_or_else(|| usage("expected a UTF-8 executable name"))?;
        let path = directory.canonicalize().map_err(|e| e.to_string())?.join(format!("{name}.lldb.rs"));
        if path.exists() && !fs::read_to_string(&path).is_ok_and(|s| s.starts_with("// airr-source ")) {
            return Err(format!("refusing to overwrite {}", path.display()).into());
        }
        let map = path.with_extension("rs.map");
        if map.exists() && !fs::read(&map).ok()
            .and_then(|bytes| serde_json::from_slice::<serde_json::Value>(&bytes).ok())
            .is_some_and(|v| v["version"] == 3 && v["file"].as_str() == path.file_name().and_then(OsStr::to_str))
        {
            return Err(format!("refusing to overwrite {}", map.display()).into());
        }
        Some(path)
    } else {
        None
    };
    let temp;
    let cached = project
        .rust
        .build
        .as_deref()
        .and_then(CargoProject::publication_dir);
    let work = if let Some(dir) = cached.as_deref()
        && same_volume(dir.parent().unwrap(), directory)
    {
        fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        dir
    } else {
        temp = tempfile::Builder::new()
            .prefix(".airr-build-")
            .tempdir_in(directory)
            .map_err(|e| format!("{}: {e}", directory.display()))?;
        temp.path()
    };
    let result = entry.and_then(|_| checked.as_ref().map(|p| &p.steps[p.outputs[0]].ty));
    if kind == Kind::ProofWorker {
        let output = result.map(|ty| host::result_items(ty).map_or(ty, |(ok, _)| ok));
        if inputs != [Ty::I64] || output != Some(&Ty::I64) {
            return Err(usage("proof worker requires an i64 -> i64 entry"));
        }
    }
    let mut host = generate(
        &project,
        checked.as_ref(),
        symbol,
        &inputs,
        result,
        kind,
        lowering,
        if emit_rust && entry.is_none() && kind == Kind::Exe {
            Purpose::Source
        } else {
            Purpose::Run
        },
    )
    .map_err(|e| e.at(&source))?;
    let snapshots = Snapshots::new(1);
    let map = || source_map::emit(&project, checked.as_ref(), &host.rust);
    let debug = if emit_map {
        Some(map().map_err(|e| e.at(&source))?)
    } else {
        #[cfg(feature = "mlir")]
        snapshots.write("debug.mlir", map).map_err(|e| e.at(&source))?;
        None
    };
    let mut locations = source_map::Locations::default();
    if sidecar || native_debug || project.compact && !host.sites.is_empty() {
        host.rust = source_map::render_sites(&project, &host.rust, &mut host.sites, true, |at, file, line, column| {
            locations.record(at, file, crate::diagnostic::Position { line, column });
        }).into_owned();
        locations.track(&host.rust, std::mem::take(&mut host.sites));
    } else {
        source_map::finish(&project, &mut host.rust);
    }
    if cfg.resource_report || cfg.vc_report || cfg.vc_input.is_some() || cfg.vc_output.is_some() {
        project
            .contracts
            .borrow()
            .finish_build(&project, &host.rust, None)?;
    }
    snapshots
        .write("rs", || Ok(host.rust.as_bytes()))
        .map_err(|e| e.at(&source))?;
    if let Some(map) = debug {
        let path = work.join("source-map.mlir");
        fs::write(&path, map).map_err(|e| e.to_string())?;
        stage("source_map");
        return publish(&path, &output, timings.then_some(&stages), &inputs, result).map_err(Into::into);
    }
    stage("rust_source");
    if emit_rust {
        if sidecar {
            locations.write(&project, &output)?;
        }
        let source_file = work.join("source.rs");
        fs::write(&source_file, &host.rust).map_err(|e| e.to_string())?;
        return publish(
            &source_file,
            &output,
            timings.then_some(&stages),
            &inputs,
            result,
        ).map_err(Into::into);
    }
    let local;
    let cargo_project = match &project.rust.build {
        Some(project) => project,
        None => {
            local = CargoProject::new(
                file.parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .unwrap_or(Path::new(".")),
                cfg.offline,
            )?;
            &local
        }
    };
    if emit_cargo {
        cargo::export(cargo_project, &host, release, work, &output, allow_local_paths)?;
        if timings {
            println!("{}", serde_json::json!({"stages_ns": stages}));
        }
        return Ok(());
    }
    let product = cargo::build(cargo_project, &host, release, output.file_name(), debug_source.as_deref())?;
    stage("cargo_build");
    let local_product = work.join("product");
    fs::copy(product, &local_product).map_err(|e| format!("copying Cargo output: {e}"))?;
    if let Some(path) = debug_source {
        locations.write_debug(&project, &path)?;
        publish_text(&path, &host.rust)?;
    }
    publish(
        &local_product,
        &output,
        timings.then_some(&stages),
        &inputs,
        result,
    ).map_err(Into::into)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Emission {
    Structured,
    Mixed,
    Checked,
}

struct HostSource {
    lowering: Emission,
    rust: String,
    #[cfg(feature = "compiler")]
    sites: Vec<source_map::Site>,
    #[cfg(feature = "compiler")]
    kind: Kind,
    #[cfg(feature = "compiler")]
    features: BTreeSet<&'static str>,
}

#[cfg(feature = "compiler")]
fn same_volume(a: &Path, b: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        fs::metadata(a)
            .ok()
            .zip(fs::metadata(b).ok())
            .is_some_and(|(a, b)| a.dev() == b.dev())
    }
    #[cfg(windows)]
    {
        a.canonicalize()
            .ok()
            .zip(b.canonicalize().ok())
            .is_some_and(|(a, b)| a.components().next() == b.components().next())
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Purpose {
    Source,
    #[cfg(feature = "compiler")]
    Run,
    Test,
}

fn generate(
    project: &Project<'_>,
    checked: Option<&check::Checked>,
    symbol: &str,
    inputs: &[Ty],
    result: Option<&Ty>,
    kind: Kind,
    lowering: Lowering,
    purpose: Purpose,
) -> Result<HostSource, crate::diagnostic::Diagnostic> {
    let mut direct = None;
    let mut actual = Emission::Checked;
    let mut features = BTreeSet::new();
    let mut shared = BTreeMap::new();
    let exports = if purpose == Purpose::Source {
        directory::script_items(project, &mut features, &mut shared)
            .map_err(crate::diagnostic::Diagnostic::compiler)?
    } else {
        String::new()
    };
    let body = match checked {
        None if !exports.is_empty() => {
            actual = Emission::Structured;
            String::new()
        }
        None => "fn program(_: &std::cell::Cell<u8>) -> Result<(), String> { Ok(()) }\n".into(),
        Some(p)
            if lowering != Lowering::Checked
                && let Some(source) = structured::source(
                    project, p, result.map(|_| symbol), inputs, lowering == Lowering::Auto, shared,
                )? =>
        {
            actual = if source.mixed { Emission::Mixed } else { Emission::Structured };
            let script = result.is_none() && kind == Kind::Exe && exports.is_empty();
            #[cfg(feature = "compiler")]
            let script = script && project.rust.local_source().is_none();
            let (rust, name, fallible) = source.program(script);
            if p.frames()
                .any(|frame| frame.steps.iter().any(|step| step.ty == Ty::Nat))
            {
                features.insert("num-bigint");
            }
            if p.is_async || host::script_awaits(p) {
                features.insert("async-runtime");
            }
            direct = Some((name, fallible));
            rust
        }
        Some(p) => host::source(
            p,
            result.is_some(),
            purpose == Purpose::Test,
            project,
            &mut features,
        )?,
    };
    let mut rust = source_header(&project.modules[0].artifact_source);
    rust.push('\n');
    rust.push_str(if actual == Emission::Structured {
        "#![allow(unused_parens)]\n\n"
    } else {
        "#![allow(dead_code, unused_variables, unused_assignments, unused_mut, unused_parens, unused_imports)]\n"
    });
    #[cfg(feature = "compiler")]
    if let Some(source) = project.rust.local_source() {
        rust.push_str(source);
        rust.push('\n');
    }
    if !exports.is_empty() {
        rust.push_str(&exports);
        rust.push('\n');
    }
    // Checked scripts define private items such as `program`. Keep them
    // inside main when a public AirR function can have the same name.
    let local_items = !exports.is_empty() && actual == Emission::Checked;
    if !local_items && !body.is_empty() {
        rust.push_str(&body);
        rust.push('\n');
    }
    if checked.is_none() && !exports.is_empty() {
        rust.push_str("fn main() {}\n");
    } else {
        adapter::emit(
            &mut rust,
            symbol,
            inputs,
            result,
            kind,
            checked.is_some_and(|p| p.is_async),
            direct
                .as_ref()
                .map(|(name, fallible)| (name.as_str(), *fallible)),
            result
                .and_then(host::result_items)
                .is_some_and(|(_, err)| project.is_overflow_error(err)),
            local_items.then_some(body.as_str()),
        );
    }
    let mut _sites = Vec::new();
    if let Some(program) = checked {
        std_features(program, &mut features);
        _sites = emit_rust_blocks(&mut rust, program).map_err(crate::diagnostic::Diagnostic::compiler)?;
        if program.frames().any(|frame| {
            !frame.workers.is_empty()
                && frame.steps.iter().any(|s| {
                    matches!(
                        s.instruction,
                        check::Instruction::Apply(crate::value::Operator::Thread(_), _)
                    )
                })
        }) {
            features.insert("parallel");
        }
    }
    Ok(HostSource {
        lowering: actual,
        rust,
        #[cfg(feature = "compiler")]
        sites: _sites,
        #[cfg(feature = "compiler")]
        kind,
        #[cfg(feature = "compiler")]
        features,
    })
}

#[cfg(feature = "compiler")]
/// Check an offline project once and emit one independent proof IR stream
/// per entry, in argument order. Use the same qualified names as `--entry`.
/// Nothing is returned if any entry fails to resolve or emit.
pub fn export_strict_proofs(
    file: &Path,
    entries: &[String],
) -> Result<Vec<String>, crate::diagnostic::Diagnostic> {
    let arena = typed_arena::Arena::new();
    let mut cfg = Cfg::default().for_build(false);
    cfg.offline = true;
    cfg.proof_policy = Some(airr_proof_ir::AxiomPolicy::AirrStrict);
    let source = file.to_string_lossy().into_owned();
    let project = Project::open(file, None, source, &arena, false, &cfg)?;
    check::check_file(&project, 0, None)?;
    entries.iter().map(|name| proof_export(&project, Some(name), None)).collect()
}

#[cfg(feature = "compiler")]
fn proof_export(
    project: &Project<'_>,
    entry: Option<&str>,
    budget: Option<airr_proof_ir::LibraryBudget>,
) -> Result<String, crate::diagnostic::Diagnostic> {
    use crate::diagnostic::{Diagnostic, Position};
    use crate::modules::Item;
    use crate::check::inductive;
    let error = |message| Diagnostic::new("ProofError", Position::START, message);
    if let (Some(names), Some(limits)) = (entry, budget) && names.contains(',') {
        let mut package = None;
        let mut files = vec![];
        let mut roots = vec![];
        let mut aliases = vec![];
        for name in names.split(',') {
            let Some(Item::ProofImport(id)) = project.resolve_item(0, name, Position::START, None)? else {
                return Err(error(format!("expected theorem import {name}")));
            };
            let (owner, source, root) = project.proof_symbol(id).map_err(|e| error(format!("{e:#}")))?;
            if package.replace(owner).is_some_and(|old| old != owner) {
                return Err(error("batch imports must share one proof package".into()));
            }
            files.push(source);
            roots.push(root.to_owned());
            aliases.push(project.proof_name(0, name.rsplit("::").next().unwrap()));
        }
        let entries = roots.iter().zip(&aliases)
            .map(|(r, a)| (r.as_str(), a.as_str())).collect::<Vec<_>>();
        if project.cfg.proof_report || !project.proof_policy.is_strict() {
            eprintln!("proof-budget {}", serde_json::to_string(&limits).expect("serializable budget"));
        }
        let (output, reports) = project.proof_selection(files, &roots)
            .and_then(|env| env.export_library_references(&entries, limits, project.proof_policy.clone()))
            .inspect_err(|err| {
                if project.cfg.proof_report {
                    // Report only the rejected alias. No prefix has completed
                    // independent verification of the exported stream yet.
                    let mut row = airr_proof_ir::AxiomReport::rejected(project.proof_policy.clone(), "", err);
                    if let Some(alias) = row.path.first().filter(|name| aliases.contains(name)) {
                        row.root.clone_from(alias);
                        project.report_axioms(&row);
                    }
                }
            })
            .map_err(|e| error(format!("{e:#}")))?;
        for report in reports {
            project.report_axioms(&report);
        }
        return Ok(output);
    }
    let (owner, index) = if let Some(name) = entry {
        match project.resolve_item(0, name, Position::START, None)? {
            item if budget.is_some() && !matches!(item, Some(Item::ProofImport(_))) => {
                return Err(error("--proof-library requires an imported theorem".into()));
            }
            Some(Item::Proof(owner, index)) => (owner, index),
            Some(Item::ProofImport(id)) => {
                let limits = budget.unwrap_or(project.proof_budget);
                if project.cfg.proof_report || !project.proof_policy.is_strict() {
                    eprintln!("proof-budget {}", serde_json::to_string(&limits).expect("serializable budget"));
                }
                let (_, file, root) = project
                    .proof_symbol(id)
                    .map_err(|e| error(format!("{e:#}")))?;
                let alias = project.proof_name(0, name.rsplit("::").next().unwrap());
                return project
                    .proof_environment(file, root)
                    .and_then(|env| {
                        env.export_reference_with_policy(
                            root,
                            &alias,
                            Some(limits),
                            project.proof_policy.clone(),
                        )
                    })
                    .map(|(output, report)| {
                        project.report_axioms(&report);
                        output
                    })
                    .inspect_err(|e| project.rejected_proof(&alias, e))
                    .map_err(|e| error(format!("{name}: {e:#}")));
            }
            Some(Item::Predicate(owner, index)) => {
                let module = &project.modules[owner];
                let p = &module.file.predicates[index];
                let export = match &p.family {
                    crate::parser::PredicateFamily::Lists(_) => {
                        project.with_list_predicate(owner, index, airr_proof_ir::ListPredicate::emit_with)
                    }
                    _ => p.family.emit(&project.proof_name(owner, p.name)),
                };
                return export.map_err(|e| {
                    Diagnostic::new("ProofError", p.pos, e.to_string()).in_file(&module.source)
                });
            }
            Some(Item::Enum(owner, index)) => return inductive::family(project, owner, index),
            Some(Item::Constant(owner, index)) => return inductive::constant(project, owner, index),
            Some(Item::Function(owner, index)) => return inductive::function(project, owner, index),
            _ => return Err(error(format!("expected a proof fn, enum or data definition named {name}"))),
        }
    } else {
        match project.modules[0].file.proofs.as_slice() {
            [_] => (0, 0),
            [] => return Err(error("no proof fn in entry file".into())),
            _ => return Err(error("multiple proof declarations, select one with --entry".into())),
        }
    };
    let decl = &project.modules[owner].file.proofs[index];
    project.modules[owner].checked_proofs[index]
        .emit()
        .map_err(|e| {
            Diagnostic::new("ProofError", decl.evidence, e.root_cause().to_string())
                .in_file(&project.modules[owner].source)
        })
}

#[cfg(feature = "compiler")]
pub(crate) fn resident_rust(
    project: &Project<'_>, checked: Option<&check::Checked>, lowering: Lowering,
) -> Result<String, crate::diagnostic::Diagnostic> {
    let mut host = generate(project, checked, "airr_run", &[], None, Kind::Exe, lowering, Purpose::Source)?;
    source_map::finish(project, &mut host.rust);
    Ok(host.rust)
}

#[cfg(feature = "compiler")]
pub(crate) fn publish_text(output: &Path, text: &str) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let stage = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let path = stage.path().join("output");
    fs::write(&path, text).map_err(|e| e.to_string())?;
    publish(&path, output, None, &[], None)
}

#[cfg(feature = "compiler")]
fn publish(
    product: &Path,
    output: &Path,
    stages: Option<&BTreeMap<&str, u64>>,
    inputs: &[Ty],
    result: Option<&Ty>,
) -> Result<(), String> {
    fs::rename(product, output).map_err(|e| format!("{}: {e}", output.display()))?;
    if let Some(stages) = stages {
        let inputs: Vec<_> = inputs.iter().map(|ty| format!("{ty:?}")).collect();
        let result =
            result.map(|ty| format!("{:?}", host::result_items(ty).map_or(ty, |(ok, _)| ok)));
        println!(
            "{}",
            serde_json::json!({"stages_ns": stages, "inputs": inputs, "result": result})
        );
    }
    Ok(())
}

fn std_features(program: &check::Checked, features: &mut BTreeSet<&'static str>) {
    for step in program.frames().flat_map(|frame| &frame.steps) {
        let check::Instruction::RustCall(..) = &step.instruction else {
            continue;
        };
        let feature = match step.source.as_ref() {
            "std/src/python/calendar.airr"
            | "std/src/python/datetime.airr"
            | "std/src/python/zoneinfo.airr" => "calendar",
            "std/src/python/json.airr" | "std/src/python/pprint.airr" => "json",
            "std/src/python/time.airr" => "clocks",
            "std/src/python/random.airr" => "fastrand",
            "std/src/python/shutil.airr" => "shutil",
            "std/src/python/subprocess.airr" => "subprocess",
            "std/src/python/tempfile.airr" => "tempfile",
            "std/src/python/base64.airr" => "base64",
            "std/src/python/csv.airr" => "csv",
            "std/src/python/hashlib.airr" => "hashlib",
            "std/src/python/tomllib.airr" => "tomllib",
            "std/src/python/uuid.airr" => "uuid",
            "std/src/python/textwrap.airr" => "textwrap",
            "std/src/python/unicodedata.airr" => "unicode",
            "std/src/python/difflib.airr" => "similar",
            "std/src/python/urllib/parse.airr" => "url",
            "std/src/python/html.airr" => "entities",
            "std/src/python/pydoc.airr" => "pydoc",
            "std/src/python/gzip.airr" => "compression",
            "std/src/python/zlib.airr" | "std/src/python/binascii.airr" => "compression",
            "std/src/python/zipfile.airr" => "archives",
            "std/src/python/tarfile.airr" => "archives",
            "std/src/python/argparse.airr" => "shell",
            "std/src/python/shlex.airr" => "shell",
            "std/src/python/logging.airr" => "shell",
            "std/src/python/platform.airr" => "shell",
            "std/src/python/collections.airr" => "containers",
            "std/src/compat.airr" => "containers",
            "std/src/python/bisect.airr" => "containers",
            "std/src/python/heapq.airr" => "containers",
            "std/src/python/re.airr" => "regex",
            "std/src/python/glob.airr"
            | "std/src/python/fnmatch.airr"
            | "std/src/python/pathlib.airr"
            | "std/src/python/os/mod.airr" => "glob",
            _ => continue,
        };
        features.insert(feature);
    }
}

fn emit_rust_blocks(rust: &mut String, program: &check::Checked) -> Result<Vec<source_map::Site>, String> {
    use std::fmt::Write;
    let mut sites = Vec::new();
    let mut blocks = BTreeMap::new();
    for step in program.frames().flat_map(|f| &f.steps) {
        if let check::Instruction::RustCall(f, _) = &step.instruction
            && let Some(body) = &f.body
        {
            blocks.insert(f.name.as_str(), (f, body, &step.artifact_source));
        }
    }
    if blocks.is_empty() {
        return Ok(sites);
    }
    let mut append = |rust: &mut String, f: &crate::rust_crates::RustFunction, body: &str, file: &std::rc::Rc<str>| {
        if let Some((pos, range)) = &f.body_span {
            sites.push(source_map::Site {
                offset: rust.len() + range.start,
                len: range.len(),
                file: file.clone(),
                pos: *pos,
            });
        }
        rust.push_str(body);
    };
    // Substitute after indenting generated code: whitespace inside a raw string
    // literal belongs to the Rust author. Never scan substituted text again.
    let template = std::mem::take(rust);
    let mut parts = template.split('\0');
    while let Some(text) = parts.next() {
        rust.push_str(text);
        if let Some(key) = parts.next() {
            let &(f, body, file) = blocks.get(key).ok_or("missing inline Rust source")?;
            append(rust, f, body, file);
        }
    }
    for (name, (f, body, file)) in blocks {
        if !template.contains(&f.path) {
            continue;
        }
        let sig = f.signature.as_ref().map_err(Clone::clone)?;
        let params = sig
            .inputs
            .iter()
            .map(|(n, t)| Some(format!("r#{n}: {}", host::rust_api_type(t)?)))
            .collect::<Option<Vec<_>>>()
            .ok_or("unsupported Rust operands")?;
        writeln!(
            rust,
            "
#[inline]
fn {name}({}) -> {} {{",
            params.join(", "),
            host::rust_api_type(&sig.output).ok_or("unsupported Rust output")?
        )
        .unwrap();
        append(rust, f, body, file);
        rust.push_str("\n}\n");
    }
    Ok(sites)
}

#[cfg(feature = "compiler")]
pub(crate) fn run_test(
    airr: &Project<'_>,
    checked: &mut check::Checked,
    source: &str,
    pos: crate::diagnostic::Position,
    out: &mut impl std::io::Write,
) -> Result<(), crate::diagnostic::Diagnostic> {
    use crate::diagnostic::Diagnostic;
    // A runtime error can originate at the same source location in setup and
    // in the test. Mark the checked instances before compiling the test binary.
    const BODY: &str = "<airr-test-body>";
    fn mark_body(frame: &mut check::Checked) {
        for step in &mut frame.steps[frame.setup_steps..] {
            step.artifact_source = format!("{BODY}{}", step.artifact_source).into();
        }
        for child in frame.functions.iter_mut().chain(&mut frame.workers) {
            mark_body(child);
        }
    }
    mark_body(checked);
    let result = execute_test(airr, checked, source, pos)?;
    out.write_all(&result.stdout)?;
    if result.status.success() {
        return Ok(());
    }
    let stderr = String::from_utf8_lossy(&result.stderr);
    if let Some((kind, details)) = stderr.trim_end().split_once("  ")
        && let Some((location, message)) = details.split_once("  ")
        && let Some((file, column)) = location.rsplit_once(':')
        && let Some((file, line)) = file.rsplit_once(':')
        && let (Ok(line), Ok(column)) = (line.parse(), column.parse())
    {
        let path = file.strip_prefix(BODY);
        let label = path.unwrap_or(file);
        let file = airr
            .modules
            .iter()
            .find(|m| &*m.artifact_source == label)
            .map_or(label, |m| &*m.source);
        let mut error = Diagnostic::new(
            "RuntimeError",
            crate::diagnostic::Position { line, column },
            message,
        )
        .in_file(file);
        error.kind = kind.into();
        error.test_body_error = path.is_some();
        return Err(error);
    }
    Err(Diagnostic::new("RuntimeError", pos, stderr.trim()).in_file(source))
}

#[cfg(feature = "compiler")]
fn execute_test(
    airr: &Project<'_>, checked: &check::Checked, source: &str, pos: crate::diagnostic::Position,
) -> Result<std::process::Output, crate::diagnostic::Diagnostic> {
    let build = |e: String| crate::diagnostic::Diagnostic::new("BackendError", pos, e).in_file(source);
    #[cfg(feature = "ts")]
    if airr.cfg.is_ts() {
        return crate::ts::cli::test(checked, source).map_err(build);
    }
    let local;
    let cargo = if let Some(cargo) = &airr.rust.build {
        cargo
    } else {
        local = CargoProject::new(
            Path::new(source).parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")),
            airr.cfg.offline,
        ).map_err(build)?;
        &local
    };
    let mut host = generate(
        airr, Some(checked), "airr_test", &[], None, Kind::Exe, Lowering::Checked, Purpose::Test,
    )?;
    source_map::finish(airr, &mut host.rust);
    let executable = cargo::build(cargo, &host, false, None, None).map_err(build)?;
    Ok(Command::new(executable).output()?)
}

#[cfg(feature = "compiler")]
pub(crate) fn run_host(
    airr: &Project<'_>,
    project: &crate::rust_crates::CargoProject,
    checked: Option<&check::Checked>,
    name: &OsStr,
    args: &[OsString],
) -> Result<std::process::ExitCode, String> {
    #[cfg(unix)]
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    let executable = preview_executable(airr, project, checked)?;
    let mut command = Command::new(executable);
    if airr.cfg.sync_after_launch {
        command.env("AIRR_CUDA_SYNC_AFTER_LAUNCH", "1");
    }
    #[cfg(unix)]
    command.arg0(name);
    #[cfg(windows)]
    command.env("AIRR_SCRIPT_ARG0", name);
    let status = command.args(args).status().map_err(|e| e.to_string())?;
    #[cfg(windows)]
    let code = status.code().unwrap_or(1);
    #[cfg(unix)]
    let code = status
        .code()
        .unwrap_or_else(|| 128 + status.signal().unwrap_or_default());
    Ok(std::process::ExitCode::from(code as u8))
}

/// Build a script inside the caller-owned temporary Cargo project. The
/// executable disappears with that project and is never exported.
#[cfg(feature = "compiler")]
pub(crate) fn preview_executable(
    airr: &Project<'_>,
    project: &crate::rust_crates::CargoProject,
    checked: Option<&check::Checked>,
) -> Result<std::path::PathBuf, String> {
    let mut host = generate(airr, checked, "airr_run", &[], None, Kind::Exe, Lowering::Auto, Purpose::Run)
        .map_err(|e| e.at(&airr.modules[0].source))?;
    source_map::finish(airr, &mut host.rust);
    cargo::build(project, &host, false, None, None)
}
