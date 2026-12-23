//! Embed the compiler modules and standard library. Track directories as well as file
//! contents so adding or removing a module invalidates an incremental build.
#![feature(proc_macro_tracked_path)]

use proc_macro::{TokenStream, tracked};
use std::{
    collections::BTreeSet,
    fmt::Write,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

fn contents(dir: &Path) -> Vec<PathBuf> {
    tracked::path(dir);
    fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|entry| entry.expect("reading module directory entry").path())
        .collect()
}

fn package() -> PathBuf {
    std::env::var_os("CARGO_MANIFEST_DIR")
        .expect("Cargo package directory")
        .into()
}

/// Declare the compiler modules in the calling Rust module's airr/ directory.
/// A clean Cargo checkout has only the snapshots. Once AirR expands a module,
/// rustc resolves it normally. Tracking the directory catches both transitions.
#[proc_macro]
pub fn compiler_modules(_: TokenStream) -> TokenStream {
    let root = package();
    let span = proc_macro::Span::call_site();
    let caller = span.local_file().expect("compiler source file");
    let owner = root.join(caller).with_extension("");
    let relative = owner
        .strip_prefix(root.join("src"))
        .expect("compiler module below src/");
    let seeds = root.join("compiler/seed").join(relative);
    let mut files = contents(&owner.join("airr"));
    files.sort();
    let mut output = String::new();
    for source in files {
        if source.extension().is_none_or(|ext| ext != "airr") || !source.is_file() {
            continue;
        }
        let name = source
            .file_stem()
            .unwrap()
            .to_str()
            .expect("UTF-8 module name");
        let name = proc_macro::Ident::new(name, span);
        let rust = source.with_extension("rs");
        if !rust.try_exists().expect("checking compiler module") {
            let seed = seeds.join(rust.file_name().unwrap());
            writeln!(output, "#[path = {seed:?}]").unwrap();
        }
        writeln!(output, "pub(super) mod {name};").unwrap();
    }
    output.parse().expect("compiler modules")
}

fn table(root: &Path, files: Vec<PathBuf>, include: &str) -> TokenStream {
    // The compiler looks up virtual paths by binary search. Sort the same
    // slash-separated keys on every host, including mixed Windows paths.
    let mut names: Vec<_> = files
        .iter()
        .map(|path| {
            path.strip_prefix(root)
                .unwrap()
                .to_str()
                .expect("UTF-8 standard library path")
                .replace(std::path::MAIN_SEPARATOR, "/")
        })
        .collect();
    names.sort();
    let mut output = String::from("&[");
    for name in names {
        write!(
            output,
            "({name:?}, {include}!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/\", {name:?}))),"
        )
        .unwrap();
    }
    output.push(']');
    output.parse().expect("standard library file table")
}

#[proc_macro]
pub fn airr_sources(options: TokenStream) -> TokenStream {
    let root = package();
    let mut dirs = vec![root.join("std/src")];
    match options.to_string().as_str() {
        "" => dirs.push(root.join("airr_math/src")),
        "std" => {}
        _ => panic!("expected airr_sources!() or airr_sources!(std)"),
    }
    let mut files = Vec::new();
    while let Some(dir) = dirs.pop() {
        for path in contents(&dir) {
            if path
                .symlink_metadata()
                .expect("standard library source")
                .is_dir()
            {
                dirs.push(path);
            } else if path.extension().is_some_and(|ext| ext == "airr") {
                files.push(path);
            }
        }
    }
    table(&root, files, "include_str")
}

#[proc_macro]
pub fn host_sources(_: TokenStream) -> TokenStream {
    let root = package();
    let files = contents(&root.join("std"))
        .into_iter()
        .filter(|path| {
            path.is_file()
                && (path.file_name().is_some_and(|n| n == "Cargo.toml")
                    || path.extension().is_some_and(|ext| ext == "rs"))
        })
        .collect();
    table(&root, files, "include_bytes")
}

// Ask this toolchain which target predicates exist. Emit Rust cfg attributes
// so the consuming crate's actual target, panic profile and -C target-feature
// settings select the entries, even when they differ from rustc's defaults.
#[proc_macro]
pub fn target_cfg(_: TokenStream) -> TokenStream {
    let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let info = Command::new(compiler)
        .args([
            "-Zunstable-options",
            "--check-cfg=cfg()",
            "--print=check-cfg",
            "--print=cfg",
        ])
        .output()
        .expect("query rustc target predicates");
    assert!(
        info.status.success(),
        "rustc target predicates: {}",
        String::from_utf8_lossy(&info.stderr)
    );
    let text = String::from_utf8(info.stdout).expect("UTF-8 rustc target predicates");
    let mut predicates = BTreeSet::new();
    let target_key =
        |key: &str| key.starts_with("target_") || matches!(key, "panic" | "unix" | "windows");
    for line in text.lines() {
        if let Some((key, values)) = line
            .strip_prefix("cfg(")
            .and_then(|s| s.strip_suffix("))"))
            .and_then(|s| s.split_once(", values("))
        {
            if target_key(key) {
                for value in values.split(", ") {
                    predicates.insert((key, (value != "none()").then_some(value)));
                }
            }
        } else {
            // Some nightly target predicates appear only in --print=cfg.
            let (key, value) = line
                .split_once('=')
                .map_or((line, None), |(k, v)| (k, Some(v)));
            if target_key(key) {
                predicates.insert((key, value));
            }
        }
    }
    let mut table = String::from("&[");
    for (key, value) in predicates {
        if let Some(literal) = value {
            write!(table, "#[cfg({key}={literal})] ({key:?}, Some({literal})),").unwrap();
        } else {
            write!(table, "#[cfg({key})] ({key:?}, None),").unwrap();
        }
    }
    table.push(']');
    table.parse().expect("Rust target predicate table")
}
