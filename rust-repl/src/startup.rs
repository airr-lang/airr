//! File discovery belongs to the calling frontend. Embedded users opt in.
use anyhow::{Context, Result, ensure};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Default, Clone)]
pub struct Startup {
    pub path: Option<PathBuf>,
    pub manifest: Option<toml::Table>,
    pub code: String,
}

impl Startup {
    /// Only look in the user's home, never in the current repository.
    pub fn home(filename: &str) -> Result<Self> {
        ensure!(
            Path::new(filename).file_name() == Some(filename.as_ref()),
            "expected one file name"
        );
        let Some(home) = std::env::var_os("HOME").filter(|p| !p.is_empty()) else {
            return Ok(Self::default());
        };
        let path = PathBuf::from(home).join(filename);
        if !path.try_exists()? {
            return Ok(Self::default());
        }
        Self::read(path)
    }

    pub fn read(path: impl AsRef<Path>) -> Result<Self> {
        let path = std::path::absolute(path)?;
        let text =
            fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let (manifest, code) =
            split_header(&text).with_context(|| format!("parsing {}", path.display()))?;
        Ok(Self {
            path: Some(path),
            manifest,
            code: code.into(),
        })
    }
}

/// Separate a leading Cargo-style TOML block from the source following it.
pub fn split_header(text: &str) -> Result<(Option<toml::Table>, &str)> {
    let source = text.trim_start();
    let mut lines = source.split_inclusive('\n');
    let Some(open) = lines.next().filter(|line| line.trim_end() == "---") else {
        return Ok((None, text));
    };
    let start = open.len();
    let mut end = start;
    for line in lines {
        if line.trim_end() == "---" {
            return Ok((
                Some(toml::from_str(&source[start..end]).context("invalid dependency header")?),
                &source[end + line.len()..],
            ));
        }
        end += line.len();
    }
    anyhow::bail!("unterminated dependency header, expected ---")
}

pub(crate) fn dependencies(manifest: Option<toml::Table>, base: &Path) -> Result<toml::Table> {
    let mut doc = manifest.unwrap_or_default();
    let mut deps = match doc.remove("dependencies") {
        Some(toml::Value::Table(deps)) => deps,
        None => toml::Table::new(),
        _ => anyhow::bail!("expected a [dependencies] table"),
    };
    ensure!(
        doc.is_empty(),
        "only [dependencies] is allowed in a Rust REPL header"
    );
    resolve_paths(&mut deps, base)?;
    Ok(deps)
}

/// Resolve Cargo dependency paths relative to the file which declared them.
pub fn resolve_paths(deps: &mut toml::Table, base: &Path) -> Result<()> {
    for (_, spec) in deps {
        if let Some(path) = spec.get_mut("path") {
            let value = path.as_str().context("dependency path must be a string")?;
            *path = toml::Value::String(
                base.join(value)
                    .to_str()
                    .context("non-UTF8 dependency path")?
                    .to_owned(),
            );
        }
    }
    Ok(())
}

/// Add only missing names. A user-supplied spec replaces the entire default,
/// including its version, source, and features.
pub fn append_defaults(deps: &mut toml::Table, defaults: &toml::Table) {
    let names: BTreeSet<_> = deps.keys().map(|name| name.replace('-', "_")).collect();
    for (name, value) in defaults {
        if !names.contains(&name.replace('-', "_")) {
            deps.insert(name.clone(), value.clone());
        }
    }
}
