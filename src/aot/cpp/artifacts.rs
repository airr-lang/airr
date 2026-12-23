//! Publish all translation units and headers as one recoverable update.
use super::{MARKER, Project, part_start};
use sha2::{Digest, Sha256};
use std::{
    fs, io,
    path::{Path, PathBuf},
};
use tempfile::TempDir;

const FOOTER: &str = "// airr-sha256 ";

// Only the signed root records siblings. Never interpret a recorded suffix
// as a path or scan for other files that happen to share the output prefix.
fn previous_files(output: &Path, old: &str) -> std::collections::BTreeSet<PathBuf> {
    let mut paths = std::collections::BTreeSet::new();
    for ext in ["h", "hpp"] {
        let path = output.with_extension(ext);
        if let Some(file) = path.file_name().and_then(|n| n.to_str())
            && old
                .lines()
                .take(3)
                .any(|l| l == format!("#include \"{file}\""))
        {
            paths.insert(path);
        }
    }
    for suffix in old
        .lines()
        .skip(1)
        .map_while(|line| line.strip_prefix("// airr-part "))
    {
        if matches!(suffix, "hpp" | "h")
            || suffix.strip_suffix(".cpp").is_some_and(|path| {
                path.split('.').all(|part| {
                    !part.is_empty() && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                })
            })
        {
            paths.insert(output.with_extension(suffix));
        }
    }
    paths
}

// Bind the checksum to the local filename without embedding a build path.
fn checksum(path: &Path, body: &str) -> String {
    let mut hash = Sha256::new();
    hash.update(path.file_name().unwrap().as_encoded_bytes());
    hash.update([0]);
    hash.update(body);
    format!("{:x}\n", hash.finalize())
}

pub(super) fn sign(path: &Path, text: &mut String) {
    let sum = checksum(path, text);
    text.push_str(FOOTER);
    text.push_str(&sum);
}

fn intact(path: &Path, text: &str) -> bool {
    text.starts_with(MARKER)
        && text
            .rsplit_once(FOOTER)
            .is_some_and(|(body, sum)| body.ends_with('\n') && sum == checksum(path, body))
}

// Never follow an output symlink, including one with a missing target.
fn existing(path: &Path) -> io::Result<Option<String>> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => fs::read_to_string(path).map(Some),
        Ok(_) => Err(io::Error::other("expected a regular file")),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

struct Change {
    path: PathBuf,
    backup: Option<PathBuf>,
    staged: Option<PathBuf>,
}

impl Change {
    fn install(&self) -> io::Result<()> {
        match (&self.staged, &self.backup) {
            (Some(new), Some(_)) => fs::rename(new, &self.path),
            // Fail if another writer created this file after our checks.
            (Some(new), None) => fs::hard_link(new, &self.path),
            (None, _) => fs::remove_file(&self.path),
        }
    }

    fn restore(&self) -> io::Result<()> {
        match &self.backup {
            Some(old) => fs::rename(old, &self.path),
            None => fs::remove_file(&self.path),
        }
    }
}

fn commit(work: TempDir, changes: &[Change]) -> io::Result<()> {
    for (i, change) in changes.iter().enumerate() {
        if let Err(e) = change.install() {
            let mut reason = format!("{}: {e}", change.path.display());
            let mut keep = false;
            for done in changes[..i].iter().rev() {
                if let Err(restore) = done.restore() {
                    reason.push_str(&format!(
                        "\ncannot restore {}: {restore}",
                        done.path.display()
                    ));
                    keep = true;
                }
            }
            if keep {
                reason.push_str(&format!("\nbackups kept in {}", work.keep().display()));
            }
            return Err(io::Error::other(reason));
        }
    }
    Ok(())
}

pub(super) fn publish(
    project: &Project<'_>,
    output: &Path,
    source: String,
    files: Vec<(PathBuf, String)>,
) -> Result<(), String> {
    let dir = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let error = |e: io::Error| format!("{}: {e}", output.display());
    fs::create_dir_all(dir).map_err(error)?;
    // Serialize AirR writers, including builds that select different ABIs.
    #[cfg(target_os = "linux")]
    let _lock = {
        let directory = fs::File::open(dir).map_err(error)?;
        directory.lock().map_err(error)?;
        directory
    };
    let work = tempfile::tempdir_in(dir).map_err(error)?;
    let previous = existing(output).map_err(error)?;
    if previous.as_deref().is_some_and(|old| {
        old.strip_prefix(MARKER)
            .is_some_and(|s| s.starts_with("// airr-unit-of "))
    }) {
        return Err(error(io::Error::other(
            "output belongs to a split C++ build",
        )));
    }
    let mut changes = Vec::new();
    let mut stage = |path: &Path, old: Option<&str>, body: Option<String>| -> io::Result<()> {
        let mut staged = None;
        if let Some(mut text) = body {
            // An unsigned legacy file is safe to upgrade only if the current
            // generator can reproduce every byte of its original content.
            if let Some(old) = old
                && old != text
                && !intact(path, old)
            {
                let kind = if path.extension().is_some_and(|ext| ext == "cpp") {
                    "source"
                } else {
                    "header"
                };
                return Err(io::Error::other(format!(
                    "refusing to overwrite an existing {kind} {} (unverified or edited). Choose a different -o path",
                    path.display()
                )));
            }
            sign(path, &mut text);
            if old == Some(&text) {
                return Ok(());
            }
            let new = work.path().join(format!("new-{}", changes.len()));
            fs::write(&new, text)?;
            staged = Some(new);
        }
        let mut backup = None;
        if old.is_some() {
            let canonical = path.canonicalize()?;
            if project
                .modules
                .iter()
                .any(|m| Path::new(&m.identity) == canonical)
            {
                return Err(io::Error::other("output would overwrite an AirR input"));
            }
            let saved = work.path().join(format!("old-{}", changes.len()));
            fs::hard_link(path, &saved)?;
            if existing(&saved)?.as_deref() != old {
                return Err(io::Error::other("output changed during generation"));
            }
            backup = Some(saved);
        }
        changes.push(Change {
            path: path.to_owned(),
            backup,
            staged,
        });
        Ok(())
    };
    let owner = part_start(output);
    if let Some(old) = previous.as_deref().filter(|s| intact(output, s)) {
        let retained: std::collections::HashSet<_> = files.iter().map(|(path, _)| path).collect();
        for path in previous_files(output, old) {
            if retained.contains(&path) {
                continue;
            }
            let Some(contents) = existing(&path).map_err(error)? else {
                continue;
            };
            let verified = intact(&path, &contents);
            if path.extension().is_some_and(|ext| ext == "cpp")
                && !(verified && contents.starts_with(&owner))
            {
                return Err(format!(
                    "refusing to remove edited or unrelated C++ source {}",
                    path.display()
                ));
            }
            if verified {
                stage(&path, Some(&contents), None).map_err(error)?;
            }
        }
    }
    for (path, text) in files {
        let old = existing(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if path.extension().is_some_and(|ext| ext == "cpp")
            && old.as_ref().is_some_and(|s| !s.starts_with(&owner))
        {
            return Err(format!(
                "refusing to overwrite an unrelated C++ source {}",
                path.display()
            ));
        }
        stage(&path, old.as_deref(), Some(text)).map_err(error)?;
    }
    stage(output, previous.as_deref(), Some(source)).map_err(error)?;
    commit(work, &changes).map_err(|e| e.to_string())
}
