//! The directory compiler discovers modules and stages Cargo inputs from the same file set.
use ignore::{WalkBuilder, gitignore::GitignoreBuilder};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::{Path, PathBuf},
};
use toml::Value;

pub(super) struct Files(BTreeMap<PathBuf, fs::FileType>);

fn patterns<'a>(workspace: Option<&'a Value>, key: &str) -> Result<Vec<&'a str>, String> {
    let Some(value) = workspace.and_then(|table| table.get(key)) else {
        return Ok(Vec::new());
    };
    value
        .as_array()
        .ok_or_else(|| format!("workspace.{key} must be an array"))?
        .iter()
        .map(|value| {
            value
                .as_str()
                .ok_or_else(|| format!("workspace.{key} expects strings"))
        })
        .collect()
}

impl Files {
    pub(super) fn read(
        root: &Path,
        target: &Path,
        config: &toml::Table,
        source_dirs: Option<&BTreeSet<PathBuf>>,
    ) -> Result<Self, String> {
        let workspace = config.get("workspace");
        let inputs = patterns(workspace, "inputs")?;
        let mut selected = BTreeSet::new();
        for input in inputs {
            let path = Path::new(input);
            if path.file_name() != Some(path.as_os_str()) {
                return Err("workspace.inputs expects top-level file or directory names".into());
            }
            selected.insert(path.to_owned());
        }
        let restrict = workspace.and_then(|v| v.get("inputs")).is_some();
        let mut ignore = GitignoreBuilder::new(root);
        for pattern in patterns(workspace, "ignore")? {
            ignore
                .add_line(None, pattern)
                .map_err(|e| format!("workspace.ignore: {e}"))?;
        }
        let ignore = ignore
            .build()
            .map_err(|e| format!("workspace.ignore: {e}"))?;
        // Start at the repository boundary so anchored parent .gitignore
        // patterns see their actual paths when building a workspace member.
        let repo = root.ancestors().find(|dir| dir.join(".git").exists());
        let mut walk = WalkBuilder::new(repo.unwrap_or(root));
        let package_root = root.to_owned();
        let source_dirs = source_dirs.cloned();
        let target = target.to_owned();
        // Keep the link for an unrelated directory but prune it before the walker reads it.
        let opaque = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let skipped = opaque.clone();
        walk.standard_filters(false)
            .git_ignore(true)
            .require_git(repo.is_some())
            .filter_entry(move |entry| {
                let name = entry.file_name();
                let path = entry.path();
                let Ok(rel) = path.strip_prefix(&package_root) else {
                    return package_root.starts_with(path);
                };
                if rel.as_os_str().is_empty() {
                    return true;
                }
                let kind = entry.file_type();
                if name == ".git"
                    || path == target
                    || rel == Path::new("target")
                    || name.to_string_lossy().starts_with(".airr-")
                    || (rel.parent() == Some(Path::new(""))
                        && restrict
                        && !matches!(
                            name.to_str(),
                            Some("AirR.toml" | "Cargo.toml" | "Cargo.lock")
                        )
                        && !selected.contains(rel))
                    || ignore
                        .matched(path, kind.is_some_and(|t| t.is_dir()))
                        .is_ignore()
                {
                    return false;
                }
                if let Some(kind) = kind.filter(|t| t.is_dir())
                    && source_dirs.as_ref().is_some_and(|dirs| {
                        !dirs
                            .iter()
                            .any(|dir| rel.starts_with(dir) || dir.starts_with(rel))
                    })
                {
                    skipped.lock().unwrap().push((rel.to_owned(), kind));
                    return false;
                }
                true
            });
        let mut entries = BTreeMap::new();
        for result in walk.build() {
            let entry = result.map_err(|e| e.to_string())?;
            if let Some(err) = entry.error() {
                return Err(err.to_string());
            }
            if let Ok(rel) = entry.path().strip_prefix(root)
                && !rel.as_os_str().is_empty()
            {
                let kind = entry
                    .file_type()
                    .ok_or_else(|| format!("missing file type: {}", entry.path().display()))?;
                entries.insert(rel.to_owned(), kind);
            }
        }
        entries.extend(opaque.lock().unwrap().drain(..));
        Ok(Self(entries))
    }

    pub(super) fn contains(&self, path: &Path) -> bool {
        self.0.contains_key(path)
    }

    pub(super) fn modules<'a>(
        &'a self,
        dirs: &'a BTreeSet<PathBuf>,
    ) -> impl Iterator<Item = &'a Path> {
        self.0.iter().filter_map(move |(path, kind)| {
            if !kind.is_file() || path.extension().is_none_or(|ext| ext != "airr") {
                return None;
            }
            dirs.iter()
                .any(|root| {
                    path.starts_with(root)
                        && path
                            .parent()
                            .unwrap()
                            .ancestors()
                            .take_while(|dir| *dir != root)
                            .all(|dir| {
                                let name = dir.file_name().unwrap();
                                !name.to_string_lossy().starts_with('.')
                                    && name != "target"
                                    && !self.contains(&dir.join("Cargo.toml"))
                                    && !self.contains(&dir.join("AirR.toml"))
                            })
                })
                .then_some(path.as_path())
        })
    }

    /// Cargo resolves bare `mod foo;` relative to the parent Rust file. Only
    /// directories containing generated modules need a private module namespace.
    /// Everything else points at the source, including entire asset trees.
    #[cfg(unix)]
    pub(super) fn link(
        &self,
        root: &Path,
        out: &Path,
        generated: &BTreeSet<PathBuf>,
    ) -> io::Result<()> {
        let mut dirs = BTreeSet::from([Path::new("")]);
        for path in generated {
            dirs.extend(path.parent().unwrap().ancestors());
        }
        let mut links = BTreeMap::<&Path, Vec<&Path>>::new();
        for path in self.0.keys() {
            if let Some(parent) = path.parent()
                && dirs.contains(parent)
                && !cargo_manifest(path)
                && !generated.contains(path)
                && !dirs.contains(path.as_path())
            {
                links.entry(parent).or_default().push(path);
            }
        }
        for &dir in &dirs {
            let folder = out.join(dir);
            if folder.is_symlink() {
                fs::remove_file(&folder)?;
            }
            fs::create_dir_all(&folder)?;
            let children = links.remove(dir).unwrap_or_default();
            for entry in fs::read_dir(&folder)? {
                let entry = entry?;
                let rel = dir.join(entry.file_name());
                let kind = entry.file_type()?;
                if cargo_manifest(&rel)
                    || (generated.contains(&rel) && kind.is_file())
                    || (dirs.contains(rel.as_path()) && kind.is_dir())
                    || (kind.is_symlink()
                        && children.binary_search(&rel.as_path()).is_ok()
                        && fs::read_link(entry.path())? == root.join(&rel))
                {
                    continue;
                }
                if kind.is_dir() {
                    fs::remove_dir_all(entry.path())?;
                } else {
                    fs::remove_file(entry.path())?;
                }
            }
            for rel in children {
                let dst = out.join(rel);
                if !dst.is_symlink() {
                    std::os::unix::fs::symlink(root.join(rel), dst)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn sync(
        &self,
        root: &Path,
        out: &Path,
        generated: &BTreeSet<PathBuf>,
        stamps: Option<&Path>,
    ) -> io::Result<()> {
        fs::create_dir_all(out)?;
        self.prune(out, Path::new(""), generated)?;
        // Cargo needs a fresh destination mtime on replacement even when a source
        // was restored from a backup with an older timestamp.
        let mut previous: Stamps = match stamps {
            Some(path) => match fs::read(path) {
                Ok(data) => serde_json::from_slice(&data).unwrap_or_default(),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Stamps::new(),
                Err(e) => return Err(e),
            },
            None => Stamps::new(),
        };
        let mut current = Stamps::new();
        let mut changed = false;
        for (rel, kind) in &self.0 {
            if generated.contains(rel) || cargo_manifest(rel) {
                continue;
            }
            let src = root.join(rel);
            let dst = out.join(rel);
            if kind.is_dir() {
                fs::create_dir_all(&dst)?;
            } else if kind.is_file() {
                if stamps.is_none() {
                    // A private temporary project starts empty and has no reusable state.
                    fs::copy(src, dst)?;
                    continue;
                }
                let key = rel
                    .as_os_str()
                    .as_encoded_bytes()
                    .escape_ascii()
                    .to_string();
                let saved = previous.remove(&key);
                let stamp = sync_file(&src, &dst, saved)?;
                changed |= Some(stamp) != saved;
                current.insert(key, stamp);
            } else if kind.is_symlink() {
                let link = fs::read_link(&src)?;
                if fs::read_link(&dst).ok().as_ref() != Some(&link) {
                    if dst.is_symlink() {
                        fs::remove_file(&dst)?;
                    }
                    crate::rust_crates::copy_link(&src, &dst)?;
                }
            }
        }
        if let Some(path) = stamps
            && (changed || !previous.is_empty())
        {
            let file = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
            serde_json::to_writer(file.as_file(), &current)?;
            file.persist(path)?;
        }
        Ok(())
    }

    fn prune(&self, out: &Path, dir: &Path, generated: &BTreeSet<PathBuf>) -> io::Result<()> {
        for entry in fs::read_dir(out.join(dir))? {
            let entry = entry?;
            let name = entry.file_name();
            let rel = dir.join(&name);
            let kind = entry.file_type()?;
            if cargo_manifest(&rel) {
                continue;
            }
            let name = name.to_string_lossy();
            if generated.contains(&rel)
                || name
                    .strip_prefix(".airr-body-")
                    .or_else(|| name.strip_prefix(".airr-signature-"))
                    .is_some_and(|sibling| generated.contains(&dir.join(sibling)))
            {
                if kind.is_file() {
                    continue;
                }
            } else if matches!(
                name.as_ref(),
                ".airr-main.rs" | ".airr-lib.rs" | ".airr-rustdoc.rs"
            ) && kind.is_file()
            {
                continue;
            } else if self.0.get(&rel) == Some(&kind) {
                if kind.is_dir() {
                    self.prune(out, &rel, generated)?;
                }
                continue;
            }
            if kind.is_dir() {
                fs::remove_dir_all(entry.path())?;
            } else {
                fs::remove_file(entry.path())?;
            }
        }
        Ok(())
    }
}

fn cargo_manifest(path: &Path) -> bool {
    path == Path::new("Cargo.toml") || path == Path::new("Cargo.lock")
}

type Mtime = (i64, i64);
type Stamp = (Mtime, Mtime);
type Stamps = BTreeMap<String, Stamp>;

fn sync_file(src: &Path, dst: &Path, saved: Option<Stamp>) -> io::Result<Stamp> {
    let source = fs::metadata(src)?;
    let source_time = mtime(&source);
    match fs::symlink_metadata(dst) {
        Ok(cached) => {
            let stamp = (source_time, mtime(&cached));
            if saved == Some(stamp) && source.len() == cached.len() {
                if source.permissions() != cached.permissions() {
                    fs::set_permissions(dst, source.permissions())?;
                }
                return Ok(stamp);
            }
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    let file = tempfile::NamedTempFile::new_in(dst.parent().unwrap())?;
    fs::copy(src, file.path())?;
    let stamp = (source_time, mtime(&file.as_file().metadata()?));
    file.persist(dst)?;
    Ok(stamp)
}

fn mtime(meta: &fs::Metadata) -> Mtime {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        (meta.mtime(), meta.mtime_nsec())
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        (meta.last_write_time() as i64, 0)
    }
}
