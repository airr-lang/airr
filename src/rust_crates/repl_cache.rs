//! Reuse the public API extracted from rustdoc only after Cargo has checked
//! the package artifacts. The snapshot pins their versions, flags and toolchain.
use super::{Dependency, signature::Exports};
use std::{
    collections::hash_map::DefaultHasher,
    fs,
    hash::{Hash, Hasher},
    io::Write,
    path::{Path, PathBuf},
};

pub(super) fn path(snapshot: &Path, deps: &[Dependency], aliases: &[String]) -> Option<PathBuf> {
    let exe = fs::metadata(std::env::current_exe().ok()?).ok()?;
    let mut key = DefaultHasher::new();
    crate::rust_crates::hash_metadata(&exe, &mut key);
    serde_json::to_vec(&(deps, aliases)).ok()?.hash(&mut key);
    Some(snapshot.join(format!("airr-api-{:016x}.json", key.finish())))
}

pub(super) fn read(path: &Path) -> Option<Vec<(Exports, bool)>> {
    serde_json::from_slice(&fs::read(path).ok()?).ok()
}

pub(super) fn write(path: &Path, exports: &[(Exports, bool)]) {
    // An interrupted write or a read-only cache must not break a good cell.
    if let Some(parent) = path.parent()
        && let Ok(mut temp) = tempfile::NamedTempFile::new_in(parent)
        && let Ok(bytes) = serde_json::to_vec(exports)
        && temp.write_all(&bytes).is_ok()
    {
        let _ = temp.persist(path);
    }
}
