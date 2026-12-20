use super::{HostSource, Kind};
use crate::rust_crates::{CargoProject, copy_tree, run, write_if_changed};
use std::{
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, IsTerminal, Write},
    path::{Path, PathBuf},
    process::Command,
};

const SEED_LOCK: &str = include_str!("../../Cargo.lock");

fn prepare(
    project: &CargoProject,
    host: &HostSource,
    release: bool,
) -> Result<(Command, String), String> {
    let kind = host.kind;
    let work = project.dir();
    let io_err = |e: io::Error| e.to_string();
    let path = work.join("Cargo.toml");
    let manifest = fs::read_to_string(&path).map_err(io_err)?;
    // Cargo gives roots at different temporary paths the same package identity
    // in a shared build directory. Distinguish their generated code even when
    // files from different builds have indistinguishable modification times.
    let mut hash = DefaultHasher::new();
    host.rust.hash(&mut hash);
    manifest.hash(&mut hash);
    project.local_revision.hash(&mut hash);
    let target_name = project
        .target
        .clone()
        .unwrap_or_else(|| format!("airr_host_{:016x}", hash.finish()));
    let mut manifest: toml::Table = toml::from_str(&manifest).map_err(|e| e.to_string())?;
    manifest.remove("lib");
    manifest.remove("bin");
    let mut cargo = project.command("rustc");
    if project.target.is_none() {
        cargo.env("CARGO_BUILD_BUILD_DIR", project.build_cache.join("build"));
    }
    support_features(&mut manifest, project, &host.features)?;
    if !host.features.is_empty() && !work.join("Cargo.lock").exists() {
        fs::write(work.join("Cargo.lock"), SEED_LOCK).map_err(io_err)?;
    } else if host.features.is_empty() && work.join("Cargo.lock").exists() {
        cargo.arg("--locked");
    }
    let target = match kind {
        Kind::Exe | Kind::ProofWorker => {
            let bin = toml::Table::from_iter([
                ("name".into(), target_name.clone().into()),
                (
                    "path".into(),
                    project.main_path.to_string_lossy().as_ref().into(),
                ),
            ]);
            manifest.insert("bin".into(), vec![toml::Value::Table(bin)].into());
            cargo.args(["--bin", &target_name]);
            &project.main_path
        }
        Kind::Static | Kind::Shared => {
            let kind = if kind == Kind::Static {
                "staticlib"
            } else {
                "cdylib"
            };
            let lib = toml::Table::from_iter([
                ("name".into(), target_name.clone().into()),
                (
                    "path".into(),
                    project.lib_path.to_string_lossy().as_ref().into(),
                ),
                ("crate-type".into(), toml::Value::Array(vec![kind.into()])),
            ]);
            manifest.insert("lib".into(), lib.into());
            cargo.arg("--lib");
            &project.lib_path
        }
    };
    project.write_manifest(&manifest)?;
    write_if_changed(&work.join(target), host.rust.as_bytes()).map_err(io_err)?;
    cargo.arg("--message-format=json-render-diagnostics");
    if release {
        cargo.arg("--release");
    }
    if cfg!(target_os = "linux") && kind == Kind::Shared && host.features.contains("parallel") {
        // Detached workers can still execute after the caller closes its library handle.
        cargo.args(["--", "-C", "link-arg=-Wl,-z,nodelete"]);
    }
    Ok((cargo, target_name))
}

pub(super) fn support_features(
    manifest: &mut toml::Table,
    project: &CargoProject,
    required: &std::collections::BTreeSet<&str>,
) -> Result<(), String> {
    if !required.is_empty() {
        let dep = &mut manifest["dependencies"][&project.support_alias];
        if let Some(version) = dep.as_str() {
            *dep = toml::Table::from_iter([("version".into(), version.into())]).into();
        }
        let features = dep
            .as_table_mut()
            .ok_or("invalid AirR host library dependency")?
            .entry("features")
            .or_insert_with(|| toml::Value::Array(vec![]))
            .as_array_mut()
            .ok_or("invalid AirR host library features")?;
        for &name in required {
            if !features
                .iter()
                .any(|feature| feature.as_str() == Some(name))
            {
                features.push(name.into());
            }
        }
    }
    Ok(())
}

pub(super) fn build(
    project: &CargoProject,
    host: &HostSource,
    release: bool,
    output_name: Option<&std::ffi::OsStr>,
    debug_source: Option<&Path>,
) -> Result<PathBuf, String> {
    let (mut cargo, target_name) = prepare(project, host, release)?;
    let kind = host.kind;
    if let Some(path) = debug_source {
        // Only the generated executable needs full DWARF. Cargo normally
        // deletes its source directory as soon as the build completes.
        cargo.args(["--", "-Cdebuginfo=2", "-Cstrip=none"]);
        for from in [project.main_path.clone(), project.dir().join(&project.main_path)] {
            cargo.arg(format!("--remap-path-prefix={}={}", from.display(), path.display()));
        }
    }
    if cfg!(target_os = "macos") && kind == Kind::Shared {
        // A linked client must not depend on the temporary Cargo artifact.
        let mut id = std::ffi::OsString::from("-Clink-arg=@rpath/");
        id.push(output_name.ok_or("missing dynamic library name")?);
        cargo
            .args([
                "--",
                "-Clink-arg=-Xlinker",
                "-Clink-arg=-install_name",
                "-Clink-arg=-Xlinker",
            ])
            .arg(id);
    }
    let stdout = run(&mut cargo)?;
    for item in serde_json::Deserializer::from_slice(&stdout).into_iter::<serde_json::Value>() {
        let item = item.map_err(|e| format!("invalid Cargo build message: {e}"))?;
        if item["reason"] != "compiler-artifact" || item["target"]["name"] != target_name {
            continue;
        }
        let product = match kind {
            Kind::Exe | Kind::ProofWorker => item["executable"].as_str(),
            Kind::Static | Kind::Shared => {
                let suffix = if kind == Kind::Static {
                    if cfg!(target_env = "msvc") {
                        ".lib"
                    } else {
                        ".a"
                    }
                } else {
                    std::env::consts::DLL_SUFFIX
                };
                item["filenames"].as_array().and_then(|paths| {
                    paths
                        .iter()
                        .filter_map(|p| p.as_str())
                        .find(|p| p.ends_with(suffix))
                })
            }
        };
        if let Some(path) = product {
            return Ok(path.into());
        }
    }
    Err("Cargo did not report the requested airr_host artifact".into())
}

fn confirm_local_paths(allowed: bool) -> Result<(), String> {
    eprintln!("The exported Cargo.toml will contain local machine information.");
    if allowed {
        return Ok(());
    }
    let stdin = io::stdin();
    if !stdin.is_terminal() || !io::stderr().is_terminal() {
        return Err(
            "Cargo export cancelled. Use --allow-local-paths to keep relative paths for local builds."
                .into(),
        );
    }
    eprint!("Keep relative paths so the exported project builds here? [y/N] ");
    io::stderr().flush().map_err(|e| e.to_string())?;
    let mut answer = String::new();
    stdin.read_line(&mut answer).map_err(|e| e.to_string())?;
    if matches!(answer.trim().to_ascii_lowercase().as_str(), "y" | "yes") {
        Ok(())
    } else {
        Err("Cargo export cancelled.".into())
    }
}

pub(super) fn export(
    project: &CargoProject,
    host: &HostSource,
    release: bool,
    stage: &Path,
    output: &Path,
    allow_local_paths: bool,
) -> Result<(), String> {
    prepare(project, host, release)?;
    // Resolve the generated package and selected features against the seed or
    // project lock before shipping the result. Cargo path IDs are relocatable.
    run(project.command("metadata").args(["--format-version", "1"]))?;
    let mut manifest = project.manifest()?;
    if project.bundled_support {
        manifest["dependencies"][&project.support_alias]["path"] = "airr-host-std".into();
    }
    let exposes_home =
        crate::rust_crates::export_paths(&mut manifest, output).map_err(|e| e.to_string())?;
    if exposes_home {
        confirm_local_paths(allow_local_paths)?;
    }
    let stage = stage.join("cargo");
    let work = project.dir();
    let copy = || -> io::Result<()> {
        if stage.try_exists()? {
            fs::remove_dir_all(&stage)?;
        }
        if project.target.is_some() {
            copy_tree(work, &stage)?;
            if let Some(path) = &project.doc_path {
                fs::remove_file(stage.join(path))?;
            }
            let unused = stage.join(if matches!(host.kind, Kind::Exe | Kind::ProofWorker) {
                &project.lib_path
            } else {
                &project.main_path
            });
            if unused.is_file() {
                fs::remove_file(unused)?;
            }
        } else {
            copy_tree(&work.join("src"), &stage.join("src"))?;
            if work.join("Cargo.lock").exists() {
                fs::copy(work.join("Cargo.lock"), stage.join("Cargo.lock"))?;
            }
        }
        if project.bundled_support {
            copy_tree(
                &project.support_dir.join("std"),
                &stage.join("airr-host-std"),
            )?;
        }
        // Outside the checkout, rustup may default to a Cargo too old for
        // trim-paths. Select AirR's default channel without recording a local
        // RUSTUP_TOOLCHAIN override or replacing a project's own selection.
        let toolchain = stage.join("rust-toolchain.toml");
        if !toolchain.try_exists()? && !stage.join("rust-toolchain").try_exists()? {
            fs::File::create_new(toolchain)?
                .write_all(b"[toolchain]\nchannel = \"nightly\"\nprofile = \"minimal\"\n")?;
        }
        Ok(())
    };
    copy().map_err(|e| format!("exporting Cargo sources: {e}"))?;
    if project.bundled_support {
        let workspace = manifest["workspace"].as_table_mut().unwrap();
        workspace
            .entry("exclude")
            .or_insert_with(|| toml::Value::Array(vec![]))
            .as_array_mut()
            .unwrap()
            .push("airr-host-std".into());
        // Keep the host library an external path dependency, as it was during
        // resolution. Workspace members would pull unused optional crates into the lock.
        let support: toml::Table = toml::from_str(
            &fs::read_to_string(project.support_dir.join("Cargo.toml"))
                .map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let std_manifest = stage.join("airr-host-std/Cargo.toml");
        let mut std: toml::Table =
            toml::from_str(&fs::read_to_string(&std_manifest).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        std["lints"] = support["workspace"]["lints"].clone();
        fs::write(
            std_manifest,
            toml::to_string(&std).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
    }
    fs::write(
        stage.join("Cargo.toml"),
        toml::to_string(&manifest).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    fs::rename(stage, output).map_err(|e| format!("publishing {}: {e}", output.display()))
}
