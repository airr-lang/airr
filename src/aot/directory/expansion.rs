use super::{MODULE_HEADER, Module};
use std::{
    collections::BTreeMap,
    fs,
    hash::{DefaultHasher, Hasher},
    io::{self, Read, Write},
    path::{Component, Path, PathBuf},
};

fn native_module(path: &Path) -> bool {
    path.parent().is_some_and(|dir| dir.ends_with("airr"))
}

// Dedicated airr/ folders use Rust's normal module names. Mixed directories
// keep the distinct suffix so a hand-written sibling can coexist.
pub(in crate::aot) fn module_path(source: &Path) -> PathBuf {
    source.with_extension(if native_module(source) {
        "rs"
    } else {
        "airr.rs"
    })
}

fn expansion_path(path: &Path) -> bool {
    path.as_os_str().as_encoded_bytes().ends_with(b".airr.rs")
        || (native_module(path) && path.extension().is_some_and(|ext| ext == "rs"))
}

pub(super) fn available(path: &Path) -> Result<bool, String> {
    let check = || -> io::Result<bool> {
        match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => {
                let mut header = Vec::new();
                fs::File::open(path)?
                    .take(MODULE_HEADER.len() as u64 + 1)
                    .read_to_end(&mut header)?;
                Ok(header.strip_suffix(b"\n").unwrap_or(&header) == MODULE_HEADER.as_bytes())
            }
            Ok(_) => Ok(false),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(true),
            Err(e) => Err(e),
        }
    };
    check().map_err(|e| format!("{}: {e}", path.display()))
}

fn fingerprint(bytes: &[u8]) -> u64 {
    let mut hash = DefaultHasher::new();
    hash.write(bytes);
    hash.finish()
}

// Preserve Cargo's mtime on a cache hit. Readers always see a complete module.
fn replace(path: &Path, contents: &[u8]) -> io::Result<()> {
    match fs::read(path) {
        Ok(previous) if previous == contents => return Ok(()),
        Ok(_) => (),
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(e),
    }
    let builder = tempfile::Builder::new();
    #[cfg(unix)]
    let builder = {
        use std::os::unix::fs::PermissionsExt;
        let mut builder = builder;
        builder.permissions(fs::Permissions::from_mode(0o666));
        builder
    };
    let mut file = builder.tempfile_in(path.parent().unwrap())?;
    file.write_all(contents)?;
    file.persist(path)?;
    Ok(())
}

pub(in crate::aot) fn write_expansion(path: &Path, body: &str) -> Result<(), String> {
    if !available(path)? {
        return Err(format!("refusing to overwrite existing {}", path.display()));
    }
    replace(path, body.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))
}

pub(super) fn publish(
    root: &Path,
    cache: &Path,
    modules: &[Module],
    bodies: &[String],
) -> Result<(), String> {
    let index = cache.join("expansions.json");
    let previous: BTreeMap<PathBuf, u64> = match fs::read(&index) {
        Ok(bytes) => {
            serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", index.display()))?
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => BTreeMap::new(),
        Err(e) => return Err(format!("{}: {e}", index.display())),
    };
    let mut current = BTreeMap::new();
    for (module, body) in modules.iter().zip(bodies) {
        let relative = module.expanded();
        let path = root.join(&relative);
        write_expansion(&path, body)?;
        current.insert(relative, fingerprint(body.as_bytes()));
    }
    for (relative, hash) in &previous {
        if current.contains_key(relative)
            || !relative
                .components()
                .all(|c| matches!(c, Component::Normal(_)))
            || !expansion_path(relative)
        {
            continue;
        }
        let path = root.join(relative);
        // A renamed directory may now be a symlink. Only retire our own unchanged outputs.
        if path.parent().and_then(|p| p.canonicalize().ok()).as_deref() != path.parent()
            || !available(&path)?
        {
            continue;
        }
        match fs::read(&path) {
            Ok(bytes) if fingerprint(&bytes) == *hash => {
                fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            }
            Ok(_) => (),
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(format!("{}: {e}", path.display())),
        }
    }
    if current != previous {
        let bytes = serde_json::to_vec(&current).map_err(|e| e.to_string())?;
        replace(&index, &bytes).map_err(|e| format!("{}: {e}", index.display()))?;
    }
    Ok(())
}
