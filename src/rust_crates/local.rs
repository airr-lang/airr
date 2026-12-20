use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    hash::Hash,
    path::{Path, PathBuf},
};

#[derive(Hash)]
pub(super) struct Sources {
    files: BTreeMap<PathBuf, Vec<u8>>,
    pub(super) root: String,
}

fn collect(base: &Path, dir: &Path, files: &mut BTreeMap<PathBuf, Vec<u8>>) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if kind.is_dir() {
            if !entry.file_name().to_string_lossy().starts_with('.')
                && entry.file_name() != "target"
                && !path.join("Cargo.toml").exists()
                && !path.join("AirR.toml").exists()
            {
                collect(base, &path, files)?;
            }
        } else if kind.is_file()
            && path.extension().is_some_and(|ext| ext == "rs")
            && !entry.file_name().to_string_lossy().ends_with(".airr.rs")
        {
            let source = fs::read(&path)?;
            if dir.ends_with("airr") && source.starts_with(super::MODULE_HEADER.as_bytes()) {
                continue;
            }
            // --emit=rust writes a standalone crate, sometimes beside its
            // AirR input. Do not rediscover that output as a sibling module.
            if source.starts_with(b"// airr-source \"")
                && source
                    .split(|&b| b == b'\n')
                    .nth(1)
                    .is_some_and(|line| line.starts_with(b"#![allow("))
            {
                continue;
            }
            files.insert(path.strip_prefix(base).unwrap().to_owned(), source);
        }
    }
    Ok(())
}

fn module_name(path: &Path) -> Option<&str> {
    match path.components().count() {
        1 => path.file_stem()?.to_str(),
        2 if path.file_name()? == "mod.rs" => path.parent()?.file_name()?.to_str(),
        _ => None,
    }
}

impl Sources {
    pub(super) fn read(
        dir: &Path,
        referenced: Option<&BTreeSet<&str>>,
    ) -> Result<Option<Self>, String> {
        // A standalone AirR file opts in by referring to a sibling module.
        // Other Rust files in its directory may belong to unrelated programs.
        if let Some(names) = referenced
            && !names.iter().any(|name| {
                dir.join(format!("{name}.rs")).is_file() || dir.join(name).join("mod.rs").is_file()
            })
        {
            return Ok(None);
        }
        let mut files = BTreeMap::new();
        collect(dir, dir, &mut files).map_err(|e| e.to_string())?;
        let root = if let Some(lib) = files.get(Path::new("lib.rs")) {
            String::from_utf8(lib.clone())
                .map_err(|e| format!("{}: {e}", dir.join("lib.rs").display()))?
        } else {
            let mut modules = BTreeSet::new();
            for name in files.keys().filter_map(|path| module_name(path)) {
                if matches!(name, "main" | "build" | "crate" | "self" | "super" | "Self")
                    || !rustc_lexer::is_ident(name)
                {
                    continue;
                }
                if !modules.insert(name) {
                    return Err(format!("duplicate Rust module {name}"));
                }
            }
            if modules.is_empty() {
                return Ok(None);
            }
            modules
                .into_iter()
                .map(|name| format!("pub mod r#{name};\n"))
                .collect()
        };
        Ok(Some(Self { files, root }))
    }

    pub(super) fn copy_to(&self, dir: &Path) -> std::io::Result<()> {
        for (rel, contents) in &self.files {
            let path = dir.join(rel);
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(path, contents)?;
        }
        Ok(())
    }
}
