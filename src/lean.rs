//! A Lean source supplies names at import time and proof terms on demand.
//! Cache only the exported data. Every consumer still checks its own goals.
pub(crate) mod evidence;
use airr_proof_ir::{Bundle, BundleInput, Pending, QualifiedName, bundle};
use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const ORIGINS: &str = include_str!("../compiler/proof-ir/Origins.lean");
const DEFAULT: &str = "leanprover/lean4:v4.37.0-rc2";

fn optional(path: &Path) -> Result<Option<Vec<u8>>> {
    match fs::read(path) {
        Ok(v) => Ok(Some(v)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).with_context(|| path.display().to_string()),
    }
}

/// Keep the compiler, Lake and the exporter on one installation. In
/// particular, do not let an elan proxy fetch a missing toolchain offline.
pub(crate) fn bin(lake: Option<&Path>) -> Result<PathBuf> {
    if let Some(bin) = env::var_os("AIRR_LEAN_BIN") {
        return fs::canonicalize(bin).context("invalid AIRR_LEAN_BIN");
    }
    let file = lake
        .map(|dir| optional(&dir.join("lean-toolchain")))
        .transpose()?
        .flatten();
    let toolchain = std::str::from_utf8(file.as_deref().unwrap_or(DEFAULT.as_bytes()))?.trim();
    ensure!(
        !toolchain.is_empty() && !toolchain.contains(".."),
        "invalid lean-toolchain"
    );
    let home = env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|p| PathBuf::from(p).join(".elan")));
    if let Some(home) = home {
        let name = toolchain.replace('/', "--").replace(':', "---");
        let bin = home.join("toolchains").join(name).join("bin");
        if bin.join("leanexport").is_file() {
            return Ok(bin.canonicalize()?);
        }
    }
    bail!(
        "install {toolchain} or set AIRR_LEAN_BIN to its bin directory containing lean and leanexport"
    )
}

fn tool(bin: &Path, program: &str, dir: &Path) -> Result<Command> {
    let path = env::join_paths(
        std::iter::once(bin.to_owned())
            .chain(env::split_paths(&env::var_os("PATH").unwrap_or_default())),
    )?;
    let mut cmd = Command::new(bin.join(program));
    cmd.current_dir(dir)
        .stdin(Stdio::null())
        .env("PATH", path)
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_PATH");
    Ok(cmd)
}

fn run(cmd: &mut Command) -> Result<String> {
    let program = Path::new(cmd.get_program()).display().to_string();
    let output = cmd.output().with_context(|| format!("running {program}"))?;
    if !output.status.success() {
        bail!(
            "{program} failed ({}): {}{}",
            output.status,
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        );
    }
    Ok(String::from_utf8(output.stdout)?)
}

fn field(hash: &mut Sha256, data: &[u8]) {
    hash.update((data.len() as u64).to_le_bytes());
    hash.update(data);
}

fn module_path(name: &str) -> Result<PathBuf> {
    ensure!(
        name.split('.').all(|s| !s.is_empty()
            && s.chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))),
        "invalid Lean module name {name:?}"
    );
    Ok(name.split('.').collect::<PathBuf>().with_extension("olean"))
}

// Query the selected module, never the default targets of the workspace.
// A public interface may be unchanged while an imported theorem's body
// changes. Include the build traces of all transitive Lake modules as well.
fn lake_path(
    bin: &Path,
    dir: &Path,
    name: &str,
    offline: bool,
    hash: &mut Sha256,
) -> Result<OsString> {
    let lake = || -> Result<Command> {
        let mut cmd = tool(bin, "lake", dir)?;
        cmd.arg("--quiet");
        if offline {
            cmd.arg("--offline");
        }
        Ok(cmd)
    };
    let output = run(lake()?.args([
        "--json",
        "query",
        &format!("+{name}:olean"),
        &format!("+{name}:transImports"),
    ]))?;
    let mut lines = output.lines();
    let file: PathBuf = serde_json::from_str(lines.next().context("missing Lake module output")?)?;
    let imports: Vec<String> = serde_json::from_str(lines.next().context("missing Lake imports")?)?;
    let search = run(lake()?.args(["env", "printenv", "LEAN_PATH"]))?;
    let paths = env::split_paths(search.trim_end())
        .map(|p| dir.join(p))
        .collect::<Vec<_>>();
    let find = |name: &str| -> Result<PathBuf> {
        let relative = module_path(name)?;
        paths
            .iter()
            .map(|p| p.join(&relative))
            .find(|p| p.is_file())
            .with_context(|| format!("missing Lake output for {name}"))
    };
    ensure!(
        find(name)?.canonicalize()? == dir.join(file).canonicalize()?,
        "conflicting Lake outputs for {name}"
    );
    field(hash, search.as_bytes());
    for input in [
        "lean-toolchain",
        "lakefile.toml",
        "lakefile.lean",
        "lake-manifest.json",
    ] {
        field(hash, &optional(&dir.join(input))?.unwrap_or_default());
    }
    for module in std::iter::once(name).chain(imports.iter().map(String::as_str)) {
        let path = find(module)?;
        field(hash, module.as_bytes());
        if let Some(trace) = optional(&path.with_extension("trace"))? {
            field(hash, &trace);
        } else {
            field(hash, &fs::read(&path)?);
            field(
                hash,
                &optional(&path.with_extension("olean.private"))?.unwrap_or_default(),
            );
        }
    }
    Ok(env::join_paths(paths)?)
}

pub(crate) struct Module {
    bin: PathBuf,
    dir: PathBuf,
    search: OsString,
    name: String,
}

impl Module {
    pub(crate) fn open(
        path: &Path,
        module: Option<&str>,
        offline: bool,
    ) -> Result<(Self, Vec<QualifiedName>)> {
        // A standalone filename need not be a valid Lean module name.
        // Compile the exact bytes that identify the cache entry, away from
        // any adjacent .olean files left by the user's other builds.
        let name = module.unwrap_or("AirrSource");
        module_path(name)?;
        let bin = bin(module.map(|_| path))?;
        let cache = crate::rust_crates::cache_dir()?.join("lean-v1");
        fs::create_dir_all(&cache)?;
        let mut hash = Sha256::new();
        for part in [
            path.as_os_str(),
            bin.as_os_str(),
            OsStr::new(name),
            OsStr::new(ORIGINS),
        ] {
            field(&mut hash, part.as_encoded_bytes());
        }
        field(
            &mut hash,
            run(tool(&bin, "lean", &cache)?.arg("--version"))?.as_bytes(),
        );
        // A locally rebuilt exporter may keep the same Lean version string.
        let exporter = bin.join("leanexport");
        field(
            &mut hash,
            &fs::read(&exporter).with_context(|| exporter.display().to_string())?,
        );
        let (search, source) = if module.is_some() {
            (Some(lake_path(&bin, path, name, offline, &mut hash)?), None)
        } else {
            let source = fs::read(path)?;
            field(&mut hash, &source);
            (None, Some(source))
        };
        let dir = cache.join(format!("{:x}", hash.finalize()));
        let catalog = dir.join("public.jsonl");
        if !catalog.is_file() {
            let tmp = tempfile::tempdir_in(&cache)?;
            let build = tmp.path();
            if let Some(source) = source {
                fs::write(build.join("AirrSource.lean"), source)?;
                run(tool(&bin, "lean", build)?.args(["-o", "AirrSource.olean", "AirrSource.lean"]))
                    .map_err(|why| {
                        anyhow::Error::msg(
                            format!("{why:#}").replace("AirrSource.lean", &path.to_string_lossy()),
                        )
                    })?;
                fs::remove_file(build.join("AirrSource.lean"))?;
            }
            fs::write(build.join("Origins.lean"), ORIGINS)?;
            let names = run(tool(&bin, "lean", build)?
                .env("LEAN_PATH", search.as_deref().unwrap_or(build.as_os_str()))
                .args(["--run", "Origins.lean", "--module", name]))?;
            fs::remove_file(build.join("Origins.lean"))?;
            fs::write(build.join("public.jsonl"), names)?;
            // Publish the compiled file and name list together. A concurrent
            // process may already have published the same immutable input.
            if let Err(e) = fs::rename(build, &dir)
                && !catalog.is_file()
            {
                return Err(e.into());
            }
        }
        let names = fs::read_to_string(catalog)?
            .lines()
            .map(serde_json::from_str)
            .collect::<serde_json::Result<_>>()?;
        let search = search.unwrap_or_else(|| dir.as_os_str().to_owned());
        Ok((
            Self {
                bin,
                dir,
                search,
                name: name.into(),
            },
            names,
        ))
    }

    pub(crate) fn select(&self, names: &[String]) -> Result<Pending> {
        self.select_with_source(names, None)
    }

    /// Elaborate monomorphic bindings in the selected Lake environment. The
    /// bindings share the ordinary import cache and its transitive input key.
    pub(crate) fn select_with_source(
        &self,
        names: &[String],
        source: Option<(&str, &str)>,
    ) -> Result<Pending> {
        let mut exports = names.to_vec();
        exports.sort_unstable();
        exports.dedup();
        ensure!(!exports.is_empty(), "expected a Lean declaration");
        let key = match source {
            Some(bindings) => Sha256::digest(serde_json::to_vec(&(&exports, bindings))?),
            None => Sha256::digest(serde_json::to_vec(&exports)?),
        };
        let index = self.dir.join(format!("{key:x}.airpi"));
        if !index.is_file() {
            let raw = tempfile::Builder::new()
                .suffix(".ndjson")
                .tempfile_in(&self.dir)?;
            let errors = tempfile::NamedTempFile::new_in(&self.dir)?;
            let bindings;
            let (module, search) = if let Some((name, text)) = source {
                module_path(name)?;
                bindings = tempfile::tempdir_in(&self.dir)?;
                let dir = bindings.path();
                let input = format!("{name}.lean");
                fs::write(dir.join(&input), text)?;
                run(tool(&self.bin, "lean", dir)?
                    .env("LEAN_PATH", &self.search)
                    .args(["-o", &format!("{name}.olean"), &input]))?;
                let search = env::join_paths(
                    std::iter::once(dir.to_owned()).chain(env::split_paths(&self.search)),
                )?;
                (name, search)
            } else {
                (self.name.as_str(), self.search.clone())
            };
            let status = tool(&self.bin, "leanexport", &self.dir)?
                .env("LEAN_PATH", search)
                .args([module, "--"])
                .args(&exports)
                .stdout(raw.reopen()?)
                .stderr(errors.reopen()?)
                .status()
                .context("running leanexport")?;
            if !status.success() {
                let mut message = String::new();
                errors.reopen()?.take(16384).read_to_string(&mut message)?;
                bail!("leanexport failed ({status}): {message}");
            }
            bundle(
                &index,
                8 << 20,
                &[BundleInput {
                    module: module.to_owned(),
                    path: raw.path().into(),
                    exports,
                }],
            )?;
        }
        Bundle::open(index)?.load(names)
    }
}
