mod files;

use super::{Json, cargo_manifest_command, run};
use std::{
    collections::BTreeSet,
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    io,
    path::{Path, PathBuf},
};
use toml::{Table, Value};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Layout {
    InPlace,
    Staged,
}

impl Layout {
    pub(crate) fn parse(value: &str) -> Result<Self, String> {
        match value {
            "in-place" => Ok(Self::InPlace),
            "staged" => Ok(Self::Staged),
            _ => Err(format!(
                "unknown build layout {value:?}, expected in-place or staged"
            )),
        }
    }
}

pub(crate) struct Package {
    dir: PathBuf,
    lock: Option<PathBuf>,
    cache: PathBuf,
    pub(super) cargo_target: PathBuf,
    pub(crate) layout: Layout,
    pub(super) manifest: Table,
    pub(super) root: String,
    pub(super) source_dir: PathBuf,
    pub(super) target: String,
    pub(super) binary: Option<String>,
    source_dirs: BTreeSet<PathBuf>,
    generated: BTreeSet<PathBuf>,
    files: files::Files,
}

fn read_manifest(path: &Path) -> Result<Table, String> {
    fs::read_to_string(path)
        .map_err(|e| format!("{}: {e}", path.display()))?
        .parse()
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn absolute_path(value: &mut Value, dir: &Path) {
    if let Some(path) = value.as_str() {
        *value = dir.join(path).to_string_lossy().as_ref().into();
    }
}

// Only rewrite fields that Cargo interprets as paths. Package metadata and
// string literals in user sources may deliberately contain absolute paths.
fn dependency_paths(table: &mut Table, rewrite: &mut impl FnMut(&mut Value)) {
    for spec in table.iter_mut().filter_map(|(_, spec)| spec.as_table_mut()) {
        if let Some(path) = spec.get_mut("path") {
            rewrite(path);
        }
    }
}

fn package_paths(manifest: &mut Table, mut rewrite: impl FnMut(&mut Value)) {
    let mut dependencies = |table: &mut Table| {
        for key in [
            "dependencies",
            "dev-dependencies",
            "build-dependencies",
            "dev_dependencies",
            "build_dependencies",
        ] {
            if let Some(deps) = table.get_mut(key).and_then(Value::as_table_mut) {
                dependency_paths(deps, &mut rewrite);
            }
        }
    };
    dependencies(manifest);
    if let Some(targets) = manifest.get_mut("target").and_then(Value::as_table_mut) {
        for (_, target) in targets {
            if let Some(table) = target.as_table_mut() {
                dependencies(table);
            }
        }
    }
}

fn workspace_paths(manifest: &mut Table, inherited: bool, mut rewrite: impl FnMut(&mut Value)) {
    if let Some(ws) = manifest.get_mut("workspace").and_then(Value::as_table_mut) {
        if let Some(deps) = ws.get_mut("dependencies").and_then(Value::as_table_mut) {
            dependency_paths(deps, &mut rewrite);
        }
        if inherited && let Some(fields) = ws.get_mut("package").and_then(Value::as_table_mut) {
            for key in ["license-file", "readme"] {
                if let Some(value) = fields.get_mut(key) {
                    rewrite(value);
                }
            }
        }
    }
    if let Some(patches) = manifest.get_mut("patch").and_then(Value::as_table_mut) {
        for (_, registry) in patches {
            if let Some(table) = registry.as_table_mut() {
                dependency_paths(table, &mut rewrite);
            }
        }
    }
    if let Some(replacements) = manifest.get_mut("replace").and_then(Value::as_table_mut) {
        dependency_paths(replacements, &mut rewrite);
    }
}

/// Rebase staged paths on the final output directory. Return whether the
/// resulting manifest would reveal the build user's home directory.
pub(crate) fn export_paths(manifest: &mut Table, output: &Path) -> io::Result<bool> {
    let output = std::path::absolute(output)?;
    let parent = output
        .parent()
        .ok_or(io::ErrorKind::InvalidInput)?
        .canonicalize()?;
    let base = parent.join(output.file_name().ok_or(io::ErrorKind::InvalidInput)?);
    // A relative path from outside the home directory can still spell out its name.
    let outside_home = std::env::home_dir()
        .map(|p| p.canonicalize().unwrap_or(p))
        .filter(|home| !base.starts_with(home));
    let mut exposes_home = false;
    let mut relative = |value: &mut Value| {
        let Some(path) = value.as_str().map(Path::new).filter(|p| p.is_absolute()) else {
            return;
        };
        let path = path.canonicalize().unwrap_or_else(|_| path.to_owned());
        exposes_home |= outside_home
            .as_ref()
            .is_some_and(|home| path.starts_with(home));
        let mut result = PathBuf::new();
        for ancestor in base.ancestors() {
            if let Ok(rest) = path.strip_prefix(ancestor) {
                result.push(rest);
                if result.as_os_str().is_empty() {
                    result.push(".");
                }
                *value = result.to_string_lossy().as_ref().into();
                return;
            }
            result.push("..");
        }
    };
    package_paths(manifest, &mut relative);
    workspace_paths(manifest, true, relative);
    Ok(exposes_home)
}

fn original_bin(target: &Json) -> bool {
    target["kind"]
        .as_array()
        .is_some_and(|kinds| kinds.iter().any(|k| k == "bin"))
        && !(target["name"]
            .as_str()
            .is_some_and(|name| name.ends_with(".airr"))
            && target["src_path"]
                .as_str()
                .is_some_and(|path| path.ends_with(".airr.rs")))
}

// Cargo auto-discovers every .rs directly under src/bin. Keep the original
// executable targets when adding either spelling of a generated module there.
fn keep_binary_targets(package: &Json, dir: &Path, manifest: &mut Table) -> Result<(), String> {
    manifest
        .get_mut("package")
        .and_then(Value::as_table_mut)
        .ok_or("missing Cargo package")?
        .insert("autobins".into(), false.into());
    let bins = manifest
        .entry("bin")
        .or_insert_with(|| Value::Array(Vec::new()))
        .as_array_mut()
        .ok_or("invalid Cargo bin targets")?;
    for target in package["targets"]
        .as_array()
        .ok_or("missing Cargo targets")?
        .iter()
        .filter(|t| original_bin(t))
    {
        let name = target["name"].as_str().ok_or("missing Cargo binary name")?;
        let path = Path::new(
            target["src_path"]
                .as_str()
                .ok_or("missing Cargo binary source")?,
        );
        let path = path.strip_prefix(dir).unwrap_or(path).to_string_lossy();
        if let Some(bin) = bins
            .iter_mut()
            .find(|b| b.get("name").and_then(Value::as_str) == Some(name))
        {
            bin.as_table_mut()
                .ok_or("invalid Cargo bin target")?
                .entry("path")
                .or_insert_with(|| path.as_ref().into());
        } else {
            bins.push(
                Table::from_iter([
                    ("name".into(), name.into()),
                    ("path".into(), path.as_ref().into()),
                ])
                .into(),
            );
        }
    }
    Ok(())
}

fn target<'a>(
    package: &'a Json,
    manifest: &Table,
    directory: bool,
) -> Result<(&'a Json, bool), String> {
    let targets = package["targets"]
        .as_array()
        .ok_or("Cargo package has no targets")?;
    if let Some(lib) = targets.iter().find(|t| {
        t["kind"].as_array().is_some_and(|kinds| {
            kinds.iter().any(|kind| {
                matches!(
                    kind.as_str(),
                    Some("lib" | "rlib" | "staticlib" | "cdylib" | "dylib")
                )
            })
        })
    }) {
        return Ok((lib, false));
    }
    let mut bins = targets.iter().filter(|t| original_bin(t));
    let first = bins
        .next()
        .ok_or("mixed Cargo package needs a library or executable target")?;
    let selected = match manifest["package"].get("default-run") {
        Some(name) => std::iter::once(first)
            .chain(bins)
            .find(|t| t["name"].as_str() == name.as_str()),
        None if directory || bins.next().is_none() => Some(first),
        None => None,
    };
    selected
        .map(|t| (t, true))
        .ok_or_else(|| "mixed Cargo package with several binaries needs package.default-run".into())
}

// Keep the original binary entry as a Rust function in the generated crate.
fn rename_main(source: &mut String) {
    use rustc_lexer::TokenKind;
    let mut offset = 0;
    let mut depth = 0;
    let mut function = false;
    let mut entries = Vec::new();
    for token in rustc_lexer::tokenize(source, rustc_lexer::FrontmatterAllowed::No) {
        let start = offset;
        offset += token.len as usize;
        match token.kind {
            TokenKind::OpenBrace | TokenKind::OpenBracket | TokenKind::OpenParen => depth += 1,
            TokenKind::CloseBrace | TokenKind::CloseBracket | TokenKind::CloseParen => depth -= 1,
            TokenKind::Ident | TokenKind::RawIdent if depth == 0 => {
                let name = &source[start..offset];
                if function && matches!(name, "main" | "r#main") {
                    entries.push(start..offset);
                }
                function = name == "fn";
            }
            TokenKind::Whitespace
            | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. } => {}
            _ => function = false,
        }
    }
    for range in entries.into_iter().rev() {
        source.replace_range(range, "__airr_original_main");
    }
}

impl Package {
    pub(crate) fn read(
        dir: &Path,
        offline: bool,
        directory: bool,
        layout_override: Option<Layout>,
    ) -> Result<Self, String> {
        let canonical = dir.canonicalize().map_err(|e| e.to_string())?;
        let dir = canonical.as_path();
        let manifest_path = dir.join("Cargo.toml");
        let mut cargo = cargo_manifest_command(dir, dir, offline, "metadata");
        let info: Json =
            serde_json::from_slice(&run(cargo.args(["--format-version", "1", "--no-deps"]))?)
                .map_err(|e| e.to_string())?;
        let package = info["packages"]
            .as_array()
            .and_then(|packages| {
                packages.iter().find(|p| {
                    p["manifest_path"]
                        .as_str()
                        .is_some_and(|p| Path::new(p) == manifest_path)
                })
            })
            .ok_or_else(|| format!("{} must define a Cargo package", manifest_path.display()))?;
        let mut manifest = read_manifest(&manifest_path)?;
        if directory {
            keep_binary_targets(package, dir, &mut manifest)?;
        }
        let (target, binary) = target(package, &manifest, directory)?;
        let name = target["name"].as_str().ok_or("Cargo target has no name")?;
        let target_name = name.replace('-', "_");
        let source = Path::new(
            target["src_path"]
                .as_str()
                .ok_or("Cargo target has no source path")?,
        );
        let source_dir = source
            .parent()
            .and_then(|p| p.strip_prefix(dir).ok())
            .ok_or("Cargo target source must be inside its package directory")?
            .to_owned();
        let root = if directory {
            String::new()
        } else {
            let mut root =
                fs::read_to_string(source).map_err(|e| format!("{}: {e}", source.display()))?;
            if binary {
                rename_main(&mut root);
            }
            root
        };
        let workspace = Path::new(
            info["workspace_root"]
                .as_str()
                .ok_or("Cargo did not report its workspace root")?,
        );
        let top = if workspace == dir {
            manifest.clone()
        } else {
            read_manifest(&workspace.join("Cargo.toml"))?
        };
        let mut inherited = top
            .get("workspace")
            .and_then(Value::as_table)
            .cloned()
            .unwrap_or_default();
        for key in ["members", "exclude", "default-members"] {
            inherited.remove(key);
        }
        if !inherited.contains_key("resolver") && workspace != dir {
            let resolver = match top
                .get("package")
                .and_then(|p| p.get("edition"))
                .and_then(Value::as_str)
            {
                Some("2024") => "3",
                Some("2021") => "2",
                _ => "1",
            };
            inherited.insert("resolver".into(), resolver.into());
        }
        manifest.insert("workspace".into(), inherited.into());
        for key in ["profile", "patch", "replace"] {
            manifest.remove(key);
            if let Some(section) = top.get(key) {
                manifest.insert(key.into(), section.clone());
            }
        }
        workspace_paths(&mut manifest, workspace != dir, |v| absolute_path(v, workspace));
        package_paths(&mut manifest, |v| absolute_path(v, dir));
        let fields = manifest["package"]
            .as_table_mut()
            .ok_or("invalid Cargo package")?;
        fields.remove("workspace");
        let target_dir = PathBuf::from(
            info["target_directory"]
                .as_str()
                .ok_or("Cargo did not report its target directory")?,
        );
        let mut hash = DefaultHasher::new();
        dir.hash(&mut hash);
        let source_dirs = package["targets"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|target| {
                target["kind"].as_array().is_some_and(|kinds| {
                    kinds.iter().any(|kind| {
                        !matches!(
                            kind.as_str(),
                            Some("custom-build" | "test" | "bench" | "example")
                        )
                    })
                })
            })
            .filter_map(|target| Path::new(target["src_path"].as_str()?).parent())
            .filter_map(|path| path.strip_prefix(dir).ok().map(Path::to_owned))
            .collect();
        let airr_manifest = dir.join("AirR.toml");
        let config = if airr_manifest.try_exists().map_err(|e| e.to_string())? {
            read_manifest(&airr_manifest)?
        } else {
            Table::new()
        };
        let layout = if directory {
            match layout_override {
                Some(layout) => layout,
                None => match config.get("workspace").and_then(|w| w.get("layout")) {
                    Some(value) => {
                        Layout::parse(value.as_str().ok_or("workspace.layout expects a string")?)?
                    }
                    None => Layout::InPlace,
                },
            }
        } else {
            Layout::Staged
        };
        let cache_root = match layout {
            Layout::InPlace => workspace.join("target/.airr"),
            Layout::Staged => workspace.join("target/airr"),
        };
        let cache = cache_root.join(format!("{target_name}-{:016x}", hash.finish()));
        let roots = (layout == Layout::InPlace).then_some(&source_dirs);
        let files = files::Files::read(dir, &target_dir, &config, roots)?;
        // An external workspace lock belongs to Cargo resolution. A package-local
        // lock is seeded only if it passes the same ignore rules as other inputs.
        let lock = workspace.join("Cargo.lock");
        let lock = (workspace != dir || files.contains(Path::new("Cargo.lock"))).then_some(lock);
        Ok(Self {
            dir: dir.into(),
            lock,
            cache,
            cargo_target: target_dir,
            layout,
            manifest,
            root,
            source_dir,
            target: target_name,
            binary: binary.then(|| name.to_owned()),
            source_dirs,
            generated: BTreeSet::new(),
            files,
        })
    }

    pub(super) fn entry_manifest(&self) -> Table {
        let mut manifest = self.manifest.clone();
        for key in ["lib", "bin", "example", "test", "bench"] {
            manifest.remove(key);
        }
        let fields = manifest["package"].as_table_mut().unwrap();
        fields.remove("default-run");
        for key in [
            "autolib",
            "autobins",
            "autoexamples",
            "autotests",
            "autobenches",
        ] {
            fields.insert(key.into(), false.into());
        }
        manifest
    }

    pub(crate) fn modules(&self) -> impl Iterator<Item = &Path> {
        self.files.modules(&self.source_dirs)
    }

    pub(crate) fn includes(&self, path: &Path) -> bool {
        self.files.contains(path)
    }

    pub(super) fn directory(&mut self, generated: BTreeSet<PathBuf>) {
        self.cache.push("directory");
        self.generated = generated;
    }

    pub(super) fn stage_temporary(&self, out: &Path) -> io::Result<()> {
        self.files.sync(&self.dir, out, &self.generated, None)?;
        if let Some(lock) = &self.lock
            && lock.is_file()
        {
            fs::copy(lock, out.join("Cargo.lock"))?;
        }
        Ok(())
    }

    pub(super) fn stage_cached(&self) -> io::Result<(PathBuf, fs::File)> {
        fs::create_dir_all(&self.cache)?;
        let guard = fs::OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(false)
            .open(self.cache.join(".lock"))?;
        guard.lock()?;
        let out = self.cache.join("project");
        match self.layout {
            #[cfg(unix)]
            Layout::InPlace => self.files.link(&self.dir, &out, &self.generated)?,
            // Windows installations may not grant symlink privileges.
            _ => self.files.sync(
                &self.dir,
                &out,
                &self.generated,
                Some(&self.cache.join("source-times.json")),
            )?,
        }
        let seed = match self.lock.as_ref().map(fs::read).transpose() {
            Ok(seed) => seed.unwrap_or_default(),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Vec::new(),
            Err(e) => return Err(e),
        };
        let previous = self.cache.join("source.lock");
        if fs::read(&previous).ok().as_deref() != Some(seed.as_slice()) {
            if seed.is_empty() {
                match fs::remove_file(out.join("Cargo.lock")) {
                    Ok(()) => {}
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            } else {
                fs::write(out.join("Cargo.lock"), &seed)?;
            }
            fs::write(previous, seed)?;
        }
        Ok((out, guard))
    }
}

pub(crate) fn write_if_changed(path: &Path, contents: &[u8]) -> io::Result<()> {
    if fs::read(path).ok().as_deref() != Some(contents) {
        fs::write(path, contents)?;
    }
    Ok(())
}
