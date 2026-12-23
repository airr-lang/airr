//! Native tooling for the TypeScript backend.
mod artifact;
mod cache;
mod npm;

use super::*;
use crate::{aot, modules::Project};
use artifact::LocalPaths;
use cache::Cache;
use std::{
    ffi::{OsStr, OsString},
    fs, io,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

pub(super) fn bun() -> Command {
    let mut command = Command::new("bun");
    command.arg("--no-install");
    command
}

fn invoke(dir: &Path, args: &[&str]) -> Result<(), String> {
    invoke_output(dir, args).map(drop)
}

fn invoke_output(dir: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let out = bun()
        .current_dir(dir)
        .args(args)
        .output()
        .map_err(|e| format!("cannot run Bun: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!(
            "bun {} failed ({}):\n{stdout}{stderr}",
            args[0], out.status
        ));
    }
    // Bun 1.5 allows an unresolved dynamic import or Worker entry through
    // --aot with just a warning. A standalone product cannot load it later.
    if args.contains(&"--aot")
        && let Some(message) = stdout.lines().chain(stderr.lines()).find(|line| {
            ["TS100064:", "TS100082:"]
                .iter()
                .any(|code| line.contains(code))
        })
    {
        return Err(format!(
            "Bun AOT requires a static module or Worker path:\n{message}"
        ));
    }
    Ok(out.stdout)
}

fn io_error(e: io::Error) -> String {
    e.to_string()
}

fn node_modules(root: &Path) -> Option<PathBuf> {
    root.ancestors()
        .map(|p| p.join("node_modules"))
        .find(|p| p.is_dir())
}

pub(super) fn check_ts(dir: &Path, product: &Module, aot: bool, root: &Path) -> Result<(), String> {
    // Generated modules can import host type predicates directly. A temporary
    // build lives outside the application, so give it the same package lookup.
    if product.host_imports
        && !dir.join("node_modules").exists()
        && let Some(packages) = node_modules(&root.canonicalize().map_err(io_error)?)
        && node_modules(&dir.canonicalize().map_err(io_error)?).as_ref() != Some(&packages)
    {
        #[cfg(unix)]
        std::os::unix::fs::symlink(packages, dir.join("node_modules")).map_err(io_error)?;
        #[cfg(windows)]
        std::os::windows::fs::symlink_dir(packages, dir.join("node_modules")).map_err(io_error)?;
    }
    fs::write(dir.join("index.ts"), &product.source).map_err(io_error)?;
    fs::write(
        dir.join("tsconfig.json"),
        r#"{"compilerOptions":{"strict":true,"target":"ES2022","module":"ESNext","moduleResolution":"bundler","allowImportingTsExtensions":true,"noEmit":true,"types":[]}}"#,
    )
    .map_err(io_error)?;
    let mut args = vec!["check", "--no-script"];
    if aot {
        args.push("--aot");
    }
    args.push("./index.ts");
    invoke(dir, &args).map_err(|why| {
        why.lines()
            .map(|message| {
                if let Some((line, details)) = message
                    .strip_prefix("index.ts(")
                    .and_then(|s| s.split_once(','))
                    && let Some((column, error)) = details.split_once("): ")
                    && let (Ok(line), Ok(column)) = (line.parse(), column.parse())
                    && let Some(place) = product.locations.original(line, column)
                {
                    return format!("TypeScriptError  {place}  {error}");
                }
                message.to_owned()
            })
            .collect::<Vec<_>>()
            .join("\n")
    })
}

impl Module {
    // ES imports are hoisted. Append them after the generated body so their
    // paths cannot affect the source locations recorded by the emitter.
    pub(crate) fn link(&mut self, dir: &Path) -> Result<(), String> {
        if self.imports.is_empty() {
            return Ok(());
        }
        let base = dir.canonicalize().map_err(io_error)?;
        for foreign::Import {
            module: path,
            name,
            local,
            ..
        } in &self.imports
        {
            let common = base
                .ancestors()
                .find(|p| path.starts_with(p))
                .ok_or("adapter and generated file must share a filesystem root")?;
            let up = base.strip_prefix(common).unwrap().components().count();
            let prefix = if up == 0 {
                "./".to_owned()
            } else {
                "../".repeat(up)
            };
            let relative = path
                .strip_prefix(common)
                .unwrap()
                .to_str()
                .ok_or("expected UTF-8 module path")?;
            #[cfg(windows)]
            let relative = relative.replace('\\', "/");
            if relative.contains(['?', '#', '%', '\\']) {
                return Err("unsupported characters in TypeScript adapter path".into());
            }
            let specifier = quote(&format!("{prefix}{relative}"));
            writeln!(
                self.source,
                "import {{ {name} as {local} }} from {specifier};"
            )
            .unwrap();
        }
        Ok(())
    }
}

pub(crate) fn run(
    mut product: Module,
    script: &OsStr,
    args: Option<&[OsString]>,
) -> Result<ExitCode, String> {
    let dir = tempfile::tempdir().map_err(io_error)?;
    product.link(dir.path())?;
    check_ts(dir.path(), &product, false, parent(Path::new(script)))?;
    let Some(args) = args else {
        return Ok(ExitCode::SUCCESS);
    };
    // Keep cwd and all three streams. The generated script skips Bun's own
    // argv[0..2], so the original AirR file name occupies slot zero.
    let result = bun()
        .arg("run")
        .arg(dir.path().join("index.ts"))
        .arg(script)
        .args(args)
        .status()
        .map_err(|e| format!("cannot run Bun: {e}"))?;
    Ok(ExitCode::from(result.code().unwrap_or(1) as u8))
}

pub(crate) fn test(checked: &Checked, source: &str) -> Result<std::process::Output, String> {
    let mut product = script_module(Some(checked), Some("[]")).map_err(|e| e.at("<test>"))?;
    let dir = tempfile::tempdir().map_err(io_error)?;
    product.link(dir.path())?;
    check_ts(dir.path(), &product, false, parent(Path::new(source)))?;
    bun()
        .arg("run")
        .arg(dir.path().join("index.ts"))
        .output()
        .map_err(io_error)
}

fn parent(file: &Path) -> &Path {
    file.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

// Editor previews share emission with the CLI, but never publish, package,
// type-check with Bun or execute the result.
pub(crate) fn generate(
    project: &Project<'_>,
    program: Option<&Checked>,
    library: bool,
    executable: bool,
) -> Result<Module, String> {
    let result = if library {
        exports::generate(project)
    } else {
        let argv = match (project.cfg.runtime, executable) {
            (Runtime::Bun, true) => Some("[process.execPath, ...process.argv.slice(2)]"),
            (Runtime::Bun, false) => Some("process.argv.slice(1)"),
            _ => None,
        };
        if executable {
            script_module(program, argv)
        } else {
            exports::emit(project, program, argv)
        }
    };
    let product = result.map_err(|e| e.at(&project.modules[0].source))?;
    project.contracts.borrow().finish(project)?;
    Ok(product)
}

pub(crate) fn build(
    file: &Path,
    cfg: &Cfg,
    emit: Option<&str>,
    output: &Path,
    sidecar: bool,
    stage: &mut dyn FnMut(&'static str),
) -> Result<PathBuf, String> {
    let source = file.to_string_lossy();
    let arena = typed_arena::Arena::new();
    let project = Project::open(file, None, source.to_string(), &arena, false, cfg)
        .map_err(|e| e.at(&source))?;
    let cfg = project.cfg.as_ref();
    stage("load_parse");
    let program = check::check_file(&project, 0, None).map_err(|e| e.at(&source))?;
    stage("check");
    let library = matches!(emit, Some("--emit=ts-module" | "--emit=npm"));
    let mut product = generate(&project, program.as_ref(), library, emit.is_none())?;
    stage("ts_source");
    let check_output = |path: &Path, product: &Module| -> Result<(), String> {
        if path.is_dir() {
            return Err(format!("{} is a directory", path.display()));
        }
        if let Ok(existing) = path.canonicalize() {
            if product
                .imports
                .iter()
                .any(|import| import.module == existing)
            {
                return Err("output would overwrite a TypeScript adapter".into());
            }
            if project
                .modules
                .iter()
                .any(|m| Path::new(&m.identity) == existing)
            {
                return Err("output would overwrite an AirR input".into());
            }
        }
        Ok(())
    };
    if emit == Some("--emit=npm") {
        return pack(file, output, cfg, &mut product, stage);
    }
    check_output(output, &product)?;
    fs::create_dir_all(parent(output)).map_err(io_error)?;
    let paths = LocalPaths::new(file, parent(output), &product)?;
    match emit {
        Some("--emit=ts" | "--emit=ts-module") => {
            if library
                && (output.extension() != Some(OsStr::new("ts"))
                    || output
                        .file_stem()
                        .is_some_and(|s| Path::new(s).extension() == Some(OsStr::new("d"))))
            {
                return Err("use a .ts output for the TypeScript module".into());
            }
            product.link(parent(output))?;
            paths.check("TypeScript", product.source.as_bytes())?;
            let declarations = output.with_extension("d.ts");
            if library {
                check_output(&declarations, &product)?;
                paths.check("declarations", product.declarations.as_bytes())?;
            }
            if sidecar {
                let url = product
                    .locations
                    .write_map(&project, output, false, |path, map| {
                        check_output(path, &product)?;
                        paths.check("source map", map.as_bytes())?;
                        aot::publish_text(path, map)
                    })?;
                writeln!(product.source, "//# sourceMappingURL={url}").unwrap();
            }
            if library {
                aot::publish_text(&declarations, &product.declarations)?;
            }
            aot::publish_text(output, &product.source)?;
        }
        None => {
            // Bun embeds module names relative to the generated entry. Keep
            // it beside the project's adapters even for an external -o.
            // A read-only project can still use the output staging area.
            let work = tempfile::tempdir_in(parent(output)).map_err(io_error)?;
            let source = if product.imports.is_empty() || parent(file) == parent(output) {
                None
            } else {
                tempfile::tempdir_in(parent(file)).ok()
            };
            let dir = source.as_ref().unwrap_or(&work).path();
            product.link(dir)?;
            stage("prepare");
            let mut cache = Cache::open(file, output, cfg, &product, None);
            let external = product.host_imports || !product.imports.is_empty();
            if external {
                stage("cache_key");
                // Type-only imports are absent from the bundler's metafile.
                check_ts(dir, &product, true, parent(file))?;
                stage("bun_check");
                cache = cache.and_then(|c| c.resolve_aot(dir));
            }
            if cache::hit(cache.as_ref(), dir, output, stage) {
                return Ok(output.to_owned());
            }
            if !external {
                check_ts(dir, &product, true, parent(file))?;
                stage("bun_check");
            }
            let mut args = vec!["build", "--compile", "--aot"];
            if cache.is_some() {
                args.push("--metafile=graph.json");
            }
            // A temporary link made by check_ts must resolve to the same
            // module instance as the adapter's import (e.g. instanceof).
            if !dir.join("node_modules").is_symlink() {
                args.push("--preserve-symlinks");
            }
            // Keep the candidate on the destination filesystem for rename.
            let name = format!("app{}", std::env::consts::EXE_SUFFIX);
            let candidate = work.path().canonicalize().map_err(io_error)?.join(&name);
            args.extend([
                "./index.ts",
                "--outfile",
                candidate
                    .to_str()
                    .ok_or("expected UTF-8 output directory")?,
            ]);
            invoke(dir, &args)?;
            stage("bun_build");
            paths.check_file(work.path(), &name)?;
            stage("inspect");
            cache::publish(cache, dir, &candidate, output).map_err(io_error)?;
        }
        _ => unreachable!(),
    }
    Ok(output.to_owned())
}

// Build in isolation, then pack a second directory containing only the
// approved ES module, declarations and metadata. No project lifecycle scripts.
fn pack(
    file: &Path,
    output: &Path,
    cfg: &Cfg,
    product: &mut Module,
    stage: &mut dyn FnMut(&'static str),
) -> Result<PathBuf, String> {
    let path = parent(file).join("package.json");
    let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let manifest: serde_json::Value =
        serde_json::from_slice(&bytes).map_err(|e| format!("package.json: {e}"))?;
    let field = |key: &str| {
        manifest[key]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("package.json needs {key}"))
    };
    let name = field("name")?;
    let version = field("version")?;
    let segment = |s: &str| {
        !s.is_empty()
            && !s.starts_with(['.', '_'])
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-_.".contains(&c))
    };
    let unscoped = if let Some(scoped) = name.strip_prefix('@') {
        let (scope, pkg) = scoped.split_once('/').ok_or("expected @scope/name")?;
        if !segment(scope) || !segment(pkg) {
            return Err("invalid npm package name".into());
        }
        format!("{scope}-{pkg}")
    } else if segment(name) {
        name.to_string()
    } else {
        return Err("invalid npm package name".into());
    };
    if !version
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || b".-+".contains(&c))
    {
        return Err("invalid npm package version".into());
    }
    fs::create_dir_all(output).map_err(io_error)?;
    let work = tempfile::tempdir_in(output).map_err(io_error)?;
    let dir = work.path();
    product.link(dir)?;
    stage("prepare");
    let destination = output.join(format!("{unscoped}-{version}.tgz"));
    let external = product.host_imports || !product.imports.is_empty();
    let mut cache = Cache::open(file, &destination, cfg, product, Some(&bytes));
    if external {
        stage("cache_key");
    } else if cache::hit(cache.as_ref(), dir, &destination, stage) {
        return Ok(destination);
    }
    check_ts(dir, product, false, parent(file))?;
    stage("bun_check");
    invoke(
        dir,
        &[
            "build",
            "--library",
            "--packages=external",
            "--minify-whitespace",
            "--metafile=graph.json",
            "./index.ts",
            "--outdir",
            "./lib",
        ],
    )?;
    stage("bun_build");
    if external {
        cache =
            cache.and_then(|c| c.with_bundle(&dir.join("lib/index.js"), &dir.join("graph.json")));
        if cache::hit(cache.as_ref(), dir, &destination, stage) {
            return Ok(destination);
        }
    }
    let pkg = dir.join("package");
    fs::create_dir(&pkg).map_err(io_error)?;
    fs::copy(dir.join("lib/index.js"), pkg.join("index.js")).map_err(io_error)?;
    fs::write(pkg.join("index.d.ts"), &product.declarations).map_err(io_error)?;
    let mut json = serde_json::json!({
        "name":name, "version":version, "type":"module",
        "exports":{".":{"types":"./index.d.ts","import":"./index.js"}},
        "types":"./index.d.ts","files":["index.js","index.d.ts"]
    });
    npm::dependencies(
        dir,
        cfg.runtime,
        &product.type_imports,
        &manifest,
        &mut json,
    )?;
    if let Some(private) = manifest.get("private") {
        if !private.is_boolean() {
            return Err("package.json private must be a boolean".into());
        }
        json["private"] = private.clone();
    }
    fs::write(pkg.join("package.json"), json.to_string()).map_err(io_error)?;
    let paths = LocalPaths::new(file, output, product)?;
    for name in ["index.js", "index.d.ts", "package.json"] {
        paths.check_file(&pkg, name)?;
    }
    stage("package");
    invoke(
        &pkg,
        &[
            "pm",
            "pack",
            "--ignore-scripts",
            "--filename",
            "package.tgz",
        ],
    )?;
    stage("bun_pack");
    artifact::verify_package(&pkg)?;
    stage("inspect");
    cache::publish(cache, dir, &pkg.join("package.tgz"), &destination).map_err(io_error)?;
    Ok(destination)
}
