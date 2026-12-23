//! A project revision is a sorted map of relative names to archive objects.
//! Never traverse a link when taking a draft or writing back into a project.
use super::*;

pub type Tree = BTreeMap<String, String>;

pub fn relative(name: &str) -> Result<()> {
    ensure!(
        !name.is_empty()
            && !name.starts_with('-')
            && name.split('/').all(|c| !c.is_empty()
                && !c.starts_with('.')
                && c != "target"
                && !c.contains(['*', '?', '\\', '\n', '\r', '\0'])),
        "invalid project path {name:?}"
    );
    Ok(())
}

pub fn path(dir: &Path, name: &str) -> Result<PathBuf> {
    relative(name)?;
    let mut p = dir.to_owned();
    for part in name.split('/') {
        p.push(part);
        ensure!(!p.is_symlink(), "refusing symbolic link at {}", p.display());
    }
    Ok(p)
}

fn source(name: &str) -> bool {
    name.ends_with(".airr") || name.ends_with(".rs") && !name.ends_with(".airr.rs")
}

fn input(name: &str) -> bool {
    source(name)
        || matches!(
            name.rsplit('/').next().unwrap(),
            "AirR.toml" | "AirR.lock" | "Cargo.toml" | "Cargo.lock" | "AGENTS.md" | "README.md"
        )
}

pub fn capture(root: &Path, dir: &Path, config: &Config, initial: bool) -> Result<Tree> {
    let mut files = Tree::new();
    ensure!(dir.is_dir() && !dir.is_symlink(), "missing draft directory");
    let mut walk = ignore::WalkBuilder::new(dir);
    let excluded = initial.then(|| root.to_path_buf());
    walk.standard_filters(false).filter_entry(move |e| {
        e.depth() == 0
            || (!e.file_name().as_encoded_bytes().starts_with(b".")
                && excluded.as_deref() != Some(e.path())
                && (!initial
                    || !e.file_type().is_some_and(|t| t.is_dir())
                    || !e.path().join(archive::DATABASE).is_file())
                && !matches!(
                    e.file_name().to_str(),
                    Some("target" | "node_modules" | "dist" | "build")
                ))
    });
    for entry in walk.build() {
        let e = entry?;
        if e.file_type().is_some_and(|t| t.is_dir()) {
            continue;
        }
        let name = e
            .path()
            .strip_prefix(dir)?
            .to_str()
            .context("non UTF-8 project path")?;
        let selected = if config.inputs.is_empty() {
            input(name)
        } else {
            config
                .inputs
                .iter()
                .any(|base| Path::new(name).starts_with(base))
        };
        if !selected && (initial || !source(name)) {
            continue;
        }
        relative(name)?;
        if initial && config.inputs.is_empty() && e.path().is_symlink() {
            continue;
        }
        ensure!(
            e.file_type().is_some_and(|t| t.is_file()),
            "expected regular file {name}"
        );
        let bytes = fs::read(e.path())?;
        files.insert(name.into(), archive::put(root, &bytes)?);
    }
    Ok(files)
}

pub fn materialize(root: &Path, dir: &Path, files: &Tree) -> Result<()> {
    fs::create_dir_all(dir)?;
    for (name, digest) in files {
        let file = path(dir, name)?;
        fs::create_dir_all(file.parent().unwrap())?;
        write(file, archive::object(root, digest)?)?;
    }
    Ok(())
}

pub fn changed<'a>(base: &'a Tree, next: &'a Tree) -> BTreeSet<&'a str> {
    base.keys()
        .chain(next.keys())
        .filter(|n| base.get(*n) != next.get(*n))
        .map(String::as_str)
        .collect()
}

pub fn writable(config: &Config, name: &str) -> bool {
    if let Some(e) = &config.experiment
        && config.writable.is_empty()
    {
        e.files.values().any(|n| n == name)
    } else if config.writable.is_empty() {
        source(name)
    } else {
        config
            .writable
            .iter()
            .any(|p| Path::new(name).starts_with(p))
    }
}

pub fn validate(base: &Tree, next: &Tree, config: &Config) -> Result<()> {
    for name in changed(base, next) {
        ensure!(writable(config, name), "read-only input changed: {name}");
        ensure!(
            next.contains_key(name),
            "file deletion is not supported: {name}"
        );
    }
    Ok(())
}

fn patch(name: &str, before: &[u8], after: &[u8]) -> Result<String> {
    let tmp = tempfile::tempdir()?;
    fs::write(tmp.path().join("old"), before)?;
    fs::write(tmp.path().join("new"), after)?;
    let output = Command::new("diff")
        .current_dir(tmp.path())
        .args([
            "-u",
            "--label",
            &format!("a/{name}"),
            "--label",
            &format!("b/{name}"),
            "old",
            "new",
        ])
        .output()?;
    ensure!(matches!(output.status.code(), Some(0 | 1)), "diff failed");
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

pub fn diff(root: &Path, base: &Tree, files: &Tree) -> Result<String> {
    let mut result = String::new();
    for name in changed(base, files) {
        let read = |tree: &Tree| -> Result<Vec<u8>> {
            Ok(tree
                .get(name)
                .map(|key| archive::object(root, key))
                .transpose()?
                .unwrap_or_default())
        };
        result.push_str(&patch(name, &read(base)?, &read(files)?)?);
    }
    Ok(result)
}

pub fn apply(h: &Harness, selected: Vec<String>) -> Result<Json> {
    let run = &h.run;
    ensure!(
        run.config.experiment.is_none() && run.status == "ready",
        "expected a checked project draft"
    );
    let candidate = run.candidate.as_ref().context("missing checked snapshot")?;
    validate(&run.baseline, candidate, &run.config)?;
    let changed = changed(&run.baseline, candidate);
    ensure!(
        selected.iter().all(|n| changed.contains(n.as_str())),
        "select changed files only"
    );
    let project = &run.project;
    ensure!(
        project.canonicalize()? == *project,
        "project location changed"
    );
    let mut pending = Vec::new();
    // Check the entire selection before creating a single file or directory.
    for name in changed {
        if !selected.is_empty() && !selected.iter().any(|s| s == name) {
            continue;
        }
        let file = path(project, name)?;
        let bytes = archive::object(&h.root, &candidate[name])?;
        let current = if file.try_exists()? {
            Some(fs::read(&file)?)
        } else {
            None
        };
        if current.as_deref() == Some(&bytes) {
            continue;
        }
        ensure!(
            current.as_ref().map(hash).as_ref() == run.baseline.get(name),
            "baseline conflict in {name}\n{}",
            patch(name, current.as_deref().unwrap_or_default(), &bytes)?
        );
        pending.push((name, file, bytes, current));
    }
    let mut applied = vec![];
    for (name, file, bytes, current) in pending {
        let parent = file.parent().unwrap();
        fs::create_dir_all(parent)?;
        let mut staged = tempfile::NamedTempFile::new_in(parent)?;
        staged.write_all(&bytes)?;
        if let Some(old) = current {
            ensure!(
                fs::read(path(project, name)?)? == old,
                "concurrent edit in {name}"
            );
            staged
                .as_file()
                .set_permissions(fs::metadata(&file)?.permissions())?;
            staged.persist(&file)?;
        } else {
            staged.persist_noclobber(&file)?;
        }
        applied.push(name);
    }
    let detail = json!({"applied":applied});
    h.event("operator", "apply", "ok", &detail)?;
    Ok(detail)
}
