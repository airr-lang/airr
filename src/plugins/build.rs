use super::Options;
use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
};

fn save(path: &Path, data: &[u8]) -> Result<()> {
    if fs::read(path).is_ok_and(|bytes| bytes == data) {
        return Ok(());
    }
    let mut file = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
    file.write_all(data)?;
    file.persist(path)?;
    Ok(())
}

// Pin local package contents as well as Cargo's dependency resolution.
fn digest(root: &Path, dir: &Path, hash: &mut Sha256) -> Result<()> {
    let mut paths = fs::read_dir(dir)?
        .map(|e| e.map(|e| e.path()))
        .collect::<Result<Vec<_>, _>>()?;
    paths.sort();
    for path in paths {
        if matches!(path.file_name().unwrap().to_str(), Some("target" | ".git")) {
            continue;
        }
        ensure!(
            !path.is_symlink(),
            "plugin source symlink: {}",
            path.display()
        );
        if path.is_dir() {
            digest(root, &path, hash)?;
        } else {
            ensure!(path.is_file(), "unexpected plugin file {}", path.display());
            hash.update(Sha256::digest(
                path.strip_prefix(root)?.as_os_str().as_encoded_bytes(),
            ));
            hash.update(Sha256::digest(fs::read(path)?));
        }
    }
    Ok(())
}

// A relocated binary can still use the matching source checkout explicitly.
// Never pick up a compiler from the project being compiled.
fn compiler_root() -> Result<PathBuf> {
    let checkout = |dir: &Path| {
        dir.join("compiler/plugin/Cargo.toml").is_file()
            && dir.join("src/driver.rs").is_file()
            && dir.join("Cargo.lock").is_file()
    };
    if let Some(root) = env::var_os("AIRR_SOURCE_ROOT") {
        let root = fs::canonicalize(root).context("invalid AIRR_SOURCE_ROOT")?;
        ensure!(
            checkout(&root),
            "AIRR_SOURCE_ROOT must name an AirR source checkout"
        );
        return Ok(root);
    }
    env::current_exe()?
        .ancestors()
        .skip(1)
        .find(|dir| checkout(dir))
        .map(Path::to_owned)
        .context("compiler plugins need the AirR source checkout; set AIRR_SOURCE_ROOT")
}

pub(super) fn launch(
    root: &Path,
    packages: &BTreeMap<String, (String, PathBuf)>,
    options: &Options,
    offline: bool,
) -> Result<()> {
    let start = Instant::now();
    let compiler = compiler_root()?;
    let sdk = compiler.join("compiler/plugin");
    let quote = |p: &Path| -> Result<_> {
        Ok(
            toml::Value::String(p.to_str().context("plugin path must be UTF-8")?.into())
                .to_string(),
        )
    };
    let mut features = vec!["core"];
    if cfg!(feature = "cuda") {
        features.push("cuda");
    }
    if cfg!(feature = "pjrt") {
        features.push("pjrt");
    }
    if cfg!(feature = "mlir") {
        features.push("mlir");
    }
    let mut cargo = format!(
        r#"[workspace]
[package]
name = "airr-specialized"
version = "0.1.0"
edition = "2024"
[profile.dev]
debug = 0
trim-paths = "all"
[dependencies]
airr-compiler = {{ package = "airr", path = {}, default-features = false, features = {features:?} }}
airr-plugin = {{ path = {} }}
"#,
        quote(&compiler)?,
        quote(&sdk)?
    );
    let mut entry = String::from(
        "fn main() -> airr_plugin::Result<std::process::ExitCode> {\nlet mut registry = airr_plugin::Registry::new();\n",
    );
    let mut selection = toml::Table::new();
    for (i, (alias, (name, dir))) in packages.iter().enumerate() {
        let manifest = fs::read_to_string(dir.join("Cargo.toml"))?.parse::<toml::Table>()?;
        if let Some(other) = manifest
            .get("dependencies")
            .and_then(|d| d.get("airr-plugin"))
            .and_then(|d| d.get("path"))
            .and_then(|p| p.as_str())
        {
            ensure!(
                dir.join(other).canonicalize()? == sdk.canonicalize()?,
                "SDK conflict: {} vs {}",
                dir.join(other).display(),
                sdk.display()
            );
        }
        let mut hash = Sha256::new();
        digest(dir, dir, &mut hash)?;
        selection.insert(
            alias.clone(),
            format!("{name}:{:x}", hash.finalize()).into(),
        );
        cargo.push_str(&format!(
            "plugin{i} = {{ package = {}, path = {} }}\n",
            toml::Value::String(name.clone()),
            quote(dir)?
        ));
        entry.push_str(&format!(
            "registry.scope({alias:?}, plugin{i}::register)?;\n"
        ));
    }
    entry.push_str("Ok(airr_compiler::run(Some(registry)))\n}\n");
    let key = format!("{:x}", Sha256::digest(format!("{cargo}{entry}")));
    let home = env::var_os("AIRR_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".airr")))
        .context("missing AIRR_HOME or HOME")?;
    let cache = std::path::absolute(home)?.join("compilers").join(&key);
    fs::create_dir_all(cache.join("src"))?;
    let guard = fs::File::open(&cache)?;
    guard.lock()?;
    let root_guard = fs::File::open(root)?;
    root_guard.lock()?;
    let path = root.join("AirR.lock");
    ensure!(!path.is_symlink(), "refusing symbolic link AirR.lock");
    let mut lock = if path.try_exists()? {
        fs::read_to_string(&path)?.parse::<toml::Table>()?
    } else {
        toml::Table::new()
    };
    let previous = lock.get("compiler");
    let selected = toml::Value::Table(selection);
    if options.locked {
        ensure!(
            previous.and_then(|m| m.get("plugins")) == Some(&selected),
            "--locked: plugin selection or source changed"
        );
    }
    save(&cache.join("Cargo.toml"), cargo.as_bytes())?;
    save(&cache.join("src/main.rs"), entry.as_bytes())?;
    let resolved = cache.join("Cargo.lock");
    if let Some(text) = previous
        .and_then(|m| m.get("cargo"))
        .and_then(|v| v.as_str())
    {
        save(&resolved, text.as_bytes())?;
    } else {
        ensure!(!options.locked, "missing locked plugin dependencies");
        save(&resolved, &fs::read(compiler.join("Cargo.lock"))?)?;
    }
    let mut cmd = Command::new("cargo");
    cmd.current_dir(compiler)
        .arg("build")
        .arg("--manifest-path")
        .arg(cache.join("Cargo.toml"))
        .args(["--message-format=json-render-diagnostics", "--target-dir"])
        .arg(cache.join("target"));
    if options.locked {
        cmd.arg("--locked");
    }
    if offline {
        cmd.arg("--offline");
    }
    let output = cmd.output()?;
    ensure!(
        output.status.success(),
        "specialized compiler build failed\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let artifact = String::from_utf8(output.stdout)?
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|e| e["target"]["name"] == "airr-specialized" && e["executable"].is_string())
        .context("Cargo returned no specialized compiler")?;
    if !options.locked {
        let mut table = toml::Table::new();
        table.insert("plugins".into(), selected);
        table.insert("cargo".into(), fs::read_to_string(resolved)?.into());
        lock.insert("compiler".into(), table.into());
        save(&path, toml::to_string(&lock)?.as_bytes())?;
    }
    if options.explain {
        eprintln!(
            "plugins compiler={key} fresh={} elapsed_us={}",
            artifact["fresh"],
            start.elapsed().as_micros()
        );
    }
    drop(root_guard);
    let mut command = Command::new(artifact["executable"].as_str().unwrap());
    command.args(env::args_os().skip(1));
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        Err(command.exec().into())
    }
    #[cfg(windows)]
    std::process::exit(command.status()?.code().unwrap_or(1))
}
