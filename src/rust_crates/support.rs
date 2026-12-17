use std::{
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    io,
    path::{Path, PathBuf},
};

const HOST_FILES: &[(&str, &[u8])] = airr_embed::host_sources!();

#[cfg(windows)]
pub(crate) fn cache_dir() -> io::Result<PathBuf> {
    use std::os::windows::fs::MetadataExt;
    // Inherit the per-user profile ACL. Never stage executable code in a
    // shared system temp directory or follow a reparse point at the cache.
    let local = std::env::var_os("LOCALAPPDATA")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .ok_or_else(|| io::Error::other("expected an absolute LOCALAPPDATA path"))?;
    let dir = local.join("airr-cargo");
    fs::create_dir_all(&dir)?;
    let meta = fs::symlink_metadata(&dir)?;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
    if !meta.is_dir() || meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        return Err(io::Error::other(format!(
            "invalid cache directory {}",
            dir.display()
        )));
    }
    Ok(dir)
}

/// Cache the immutable support source and Cargo intermediates per user. Each
/// invocation keeps its own manifest, lock file, final artifacts and output.
#[cfg(unix)]
pub(crate) fn cache_dir() -> io::Result<PathBuf> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    let uid = rustix::process::geteuid().as_raw();
    let dir = std::env::temp_dir().join(format!("airr-cargo-{uid}"));
    match fs::DirBuilder::new().mode(0o700).create(&dir) {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
        Err(e) => return Err(e),
    }
    let metadata = fs::symlink_metadata(&dir)?;
    if !metadata.is_dir() || metadata.uid() != uid || metadata.mode() & 0o077 != 0 {
        return Err(io::Error::other(format!(
            "expected a private Cargo cache at {}",
            dir.display()
        )));
    }
    Ok(dir)
}

pub(super) fn support_crate(cache: &Path, renamed: Option<&str>) -> Result<PathBuf, String> {
    let root: toml::Table =
        toml::from_str(include_str!("../../Cargo.toml")).map_err(|e| e.to_string())?;
    let manifest = toml::to_string(&toml::Table::from_iter([(
        "workspace".into(),
        toml::Table::from_iter([
            ("members".into(), toml::Value::Array(vec!["std".into()])),
            ("lints".into(), root["workspace"]["lints"].clone()),
        ])
        .into(),
    )]))
    .map_err(|e| e.to_string())?;
    let mut hash = DefaultHasher::new();
    manifest.hash(&mut hash);
    HOST_FILES.hash(&mut hash);
    crate::repl::python_docs().hash(&mut hash);
    if let Some(name) = renamed {
        name.hash(&mut hash);
    }
    let dir = cache.join(format!("support-{:016x}", hash.finish()));
    if dir.is_dir() {
        return Ok(dir);
    }
    let publish = || -> io::Result<()> {
        let temp = tempfile::tempdir_in(cache)?;
        fs::write(temp.path().join("Cargo.toml"), &manifest)?;
        for (name, bytes) in HOST_FILES {
            let path = temp.path().join(name);
            fs::create_dir_all(path.parent().unwrap())?;
            if *name == "std/Cargo.toml"
                && let Some(alias) = renamed
            {
                let mut package: toml::Table = include_str!("../../std/Cargo.toml")
                    .parse()
                    .map_err(io::Error::other)?;
                package["package"]["name"] = alias.into();
                fs::write(path, toml::to_string(&package).map_err(io::Error::other)?)?;
            } else if *name == "std/host.rs" {
                let mut host = bytes.to_vec();
                host.extend_from_slice(crate::repl::python_docs().as_bytes());
                fs::write(path, host)?;
            } else {
                fs::write(path, bytes)?;
            }
        }
        match fs::rename(temp.path(), &dir) {
            Err(_) if dir.is_dir() => Ok(()), // a concurrent build published the same files
            result => result,
        }
    };
    publish().map_err(|e| format!("writing Rust host support: {e}"))?;
    Ok(dir)
}
