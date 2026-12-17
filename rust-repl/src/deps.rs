//! Use Cargo's actual resolved package IDs and artifact paths. The project's
//! build flags, target directory and source files stay under Cargo's control.
use crate::Config;
use crate::toolchain::{FileStamp, Toolchain, cached, checked, hash, stamp};
use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::env::consts::{DLL_EXTENSION, DLL_PREFIX};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Default)]
pub(crate) struct Dependencies {
    pub(crate) resolved: toml::Table,
    dirs: BTreeSet<PathBuf>,
    direct: BTreeMap<String, Vec<PathBuf>>,
    native: BTreeSet<String>,
    artifacts: BTreeMap<PathBuf, FileStamp>,
    pub(crate) built: usize,
    pub(crate) reused: usize,
    shared: BTreeMap<String, PathBuf>,
}

fn options(cmd: &mut Command, manifest: &Path, config: &Config, project: bool) {
    cmd.arg("--manifest-path").arg(manifest);
    if config.offline {
        cmd.arg("--offline");
    }
    if config.locked {
        cmd.arg("--locked");
    }
    if project && !config.features.is_empty() {
        cmd.arg("--features").arg(config.features.join(","));
    }
}

fn strings(v: &Value) -> impl Iterator<Item = &str> {
    v.as_array().into_iter().flatten().filter_map(Value::as_str)
}

fn package<'a>(meta: &'a Value, selected: Option<&str>) -> Result<&'a Value> {
    let members = &meta["workspace_members"];
    let mut candidates = meta["packages"]
        .as_array()
        .context("missing Cargo packages")?
        .iter()
        .filter(|p| strings(members).any(|id| p["id"] == id));
    let choices = candidates
        .clone()
        .filter(|p| match selected {
            Some(name) => p["name"] == name,
            None if !meta["resolve"]["root"].is_null() => p["id"] == meta["resolve"]["root"],
            None => strings(&meta["workspace_default_members"]).any(|id| p["id"] == id),
        })
        .collect::<Vec<_>>();
    if let [package] = &choices[..] {
        return Ok(*package);
    }
    let names = candidates
        .by_ref()
        .filter_map(|p| p["name"].as_str())
        .collect::<Vec<_>>();
    bail!(
        "select one workspace package with -p ({})",
        names.join(", ")
    )
}

impl Dependencies {
    pub(crate) fn prepare(tc: &Toolchain, config: &Config, defaults: toml::Table) -> Result<Self> {
        Self::snapshot(tc, config, defaults, None)
    }

    fn snapshot(
        tc: &Toolchain,
        config: &Config,
        mut defaults: toml::Table,
        parent: Option<&Self>,
    ) -> Result<Self> {
        let mut deps = Self::default();
        if let Some(path) = &config.manifest_path {
            deps.build(tc, config, &path.canonicalize()?, true)?;
            defaults.retain(|name, _| !deps.direct.contains_key(&name.replace('-', "_")));
        } else {
            ensure!(
                config.package.is_none() && config.features.is_empty(),
                "-p and --features require --manifest-path"
            );
        }
        if !defaults.is_empty() {
            crate::startup::resolve_paths(&mut defaults, &tc.cwd)?;
            let mut root = toml::Table::new();
            root.insert("dependencies".into(), toml::Value::Table(defaults));
            let manifest = format!(
                "[package]\nname = \"repl-inputs\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n[workspace]\n{}",
                toml::to_string(&root)?
            );
            let dir = tc
                .cache
                .join("projects")
                .join(hash(format!("{}\n{manifest}", tc.version)));
            cached(&dir, |dir| {
                fs::create_dir(dir.join("src"))?;
                fs::write(dir.join("src/lib.rs"), "")?;
                fs::write(dir.join("Cargo.toml"), &manifest)?;
                Ok(())
            })?;
            deps.build(tc, config, &dir.join("Cargo.toml"), false)?;
        }
        if !deps.direct.is_empty() {
            let library = match parent {
                Some(base) => format!("__repl_packages_{}", base.shared.len()),
                None => "repl_dependencies".to_owned(),
            };
            let key = hash(format!(
                "snapshot-v2 {library} {:?} {:?} {:?} {:?} {:?}",
                tc.runtime,
                deps.artifacts,
                deps.direct,
                deps.native,
                parent.map(|p| &p.shared)
            ));
            let dir = tc.cache.join("libraries").join(key);
            // Cargo replaces files in target/ when a path dependency changes.
            // Pin the exact metadata and libraries used by this session.
            // Some Cargo layouts put each crate in a separate directory.
            // rustc otherwise scans hundreds of -L paths on every input.
            let mut names = BTreeMap::new();
            let mut relative = BTreeMap::new();
            for file in deps.artifacts.keys() {
                let name = file.file_name().unwrap();
                let index = names.entry(name).or_insert(0);
                relative.insert(file.clone(), PathBuf::from(index.to_string()).join(name));
                *index += 1;
            }
            cached(&dir, |dir| {
                for i in 0..names.values().copied().max().unwrap_or(0) {
                    fs::create_dir(dir.join(i.to_string()))?;
                }
                for (file, fingerprint) in &deps.artifacts {
                    let dest = dir.join(&relative[file]);
                    if fs::hard_link(file, &dest).is_err() {
                        fs::copy(file, dest)?;
                    }
                    ensure!(
                        stamp(file)? == *fingerprint,
                        "Cargo artifact changed while preparing the session, try again"
                    );
                }
                let mut src = String::new();
                if let Some(base) = parent {
                    for alias in base.shared.keys() {
                        src.push_str(&format!("extern crate {alias};\n"));
                    }
                }
                for name in deps.direct.keys() {
                    ensure!(
                        syn::parse_str::<syn::Ident>(name).is_ok(),
                        "invalid dependency alias {name}"
                    );
                    src.push_str(&format!("pub use ::{name};\n"));
                }
                let path = dir.join(format!("{library}.rs"));
                fs::write(&path, src)?;
                let mut cmd = tc.compiler();
                if let Some(base) = parent {
                    base.configure(&mut cmd);
                }
                deps.configure(&mut cmd);
                checked(
                    cmd.arg("--crate-type=dylib")
                        .arg("--out-dir")
                        .arg(dir)
                        .arg(path),
                )?;
                Ok(())
            })
            .context("linking the REPL dependency library")?;
            for file in deps.direct.values_mut().flatten() {
                *file = dir.join(&relative[&*file]);
            }
            deps.dirs = relative
                .values()
                .map(|path| dir.join(path.parent().unwrap()))
                .collect();
            deps.dirs.insert(dir.clone());
            let shared = dir.join(format!("{DLL_PREFIX}{library}.{DLL_EXTENSION}"));
            deps.shared.insert(library, shared);
        }
        Ok(deps)
    }

    /// Add new private packages, preserving the exact libraries
    /// that own values and functions from earlier submissions.
    pub(crate) fn activate(
        &mut self,
        tc: &Toolchain,
        config: &Config,
        packages: toml::Table,
        dir: &Path,
    ) -> Result<(String, PathBuf)> {
        for alias in packages.keys() {
            ensure!(
                !self.direct.contains_key(alias),
                "duplicate dependency alias {alias}"
            );
        }
        let more = Self::snapshot(tc, config, packages, Some(self))?;
        // The worker already searches its session directory. A reset instead
        // starts the new worker with the complete set of pinned library paths.
        let (alias, lib) = more
            .shared
            .first_key_value()
            .context("missing package library")?;
        ensure!(
            !self.direct.contains_key(alias),
            "reserved dependency alias {alias}"
        );
        let snapshot = (alias.clone(), lib.parent().unwrap().to_owned());
        let dest = dir.join(lib.file_name().unwrap());
        #[cfg(unix)]
        std::os::unix::fs::symlink(lib, dest)?;
        #[cfg(windows)]
        fs::copy(lib, dest)?;
        self.built += more.built;
        self.reused += more.reused;
        self.dirs.extend(more.dirs);
        self.shared.extend(more.shared);
        self.native.extend(more.native);
        Ok(snapshot)
    }

    fn build(
        &mut self,
        tc: &Toolchain,
        config: &Config,
        manifest: &Path,
        project: bool,
    ) -> Result<()> {
        let mut meta = tc.cargo("metadata");
        meta.args(["--format-version", "1", "--filter-platform", &tc.host]);
        options(&mut meta, manifest, config, project);
        let meta: Value = serde_json::from_str(&checked(&mut meta)?)?;
        let root = package(
            &meta,
            if project {
                config.package.as_deref()
            } else {
                None
            },
        )?;
        let node = meta["resolve"]["nodes"]
            .as_array()
            .context("missing Cargo dependency graph")?
            .iter()
            .find(|n| n["id"] == root["id"])
            .context("unknown Cargo package")?;
        let mut required = BTreeMap::new();
        for edge in node["deps"]
            .as_array()
            .context("missing Cargo dependencies")?
        {
            if edge["dep_kinds"]
                .as_array()
                .is_some_and(|kinds| kinds.iter().any(|k| k["kind"].is_null()))
            {
                let alias = edge["name"].as_str().context("missing dependency name")?;
                let package = edge["pkg"].as_str().context("missing package ID")?;
                required.insert(alias, package);
            }
        }
        let mut build = tc.cargo("build");
        options(&mut build, manifest, config, project);
        build
            .arg("-p")
            .arg(root["name"].as_str().unwrap())
            .arg("--message-format=json");
        if root["targets"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| strings(&t["kind"]).any(|k| k == "lib"))
        {
            build.arg("--lib");
        }
        let output = build.output()?;
        let mut libraries: BTreeMap<String, Vec<Vec<PathBuf>>> = BTreeMap::new();
        let mut errors = String::new();
        for line in output.stdout.split(|&b| b == b'\n') {
            let Ok(msg) = serde_json::from_slice::<Value>(line) else {
                continue;
            };
            match msg["reason"].as_str() {
                Some("compiler-message") => {
                    errors.push_str(msg["message"]["rendered"].as_str().unwrap_or(""))
                }
                Some("build-script-executed") => {
                    self.native
                        .extend(strings(&msg["linked_paths"]).map(String::from));
                }
                Some("compiler-artifact") if msg["package_id"] != root["id"] => {
                    if msg["fresh"] == true {
                        self.reused += 1;
                    } else {
                        self.built += 1;
                    }
                    let id = msg["package_id"].as_str().context("missing artifact ID")?;
                    let mut files = Vec::new();
                    for name in strings(&msg["filenames"]) {
                        let file = PathBuf::from(name);
                        if !matches!(
                            file.extension().and_then(|e| e.to_str()),
                            Some(DLL_EXTENSION | "rlib" | "rmeta")
                        ) {
                            continue;
                        }
                        self.artifacts.insert(file.clone(), stamp(&file)?);
                        self.dirs.insert(file.parent().unwrap().to_owned());
                        files.push(file);
                    }
                    if !files.is_empty() && required.values().any(|dep| *dep == id) {
                        libraries.entry(id.to_owned()).or_default().push(files);
                    }
                }
                _ => {}
            }
        }
        ensure!(
            output.status.success(),
            "Cargo build failed\n{errors}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        // A host build dependency may even have the same features and profile
        // as a target library. Ask Cargo which --extern it passed to the root.
        // Only use the verbose line to choose among actual JSON artifacts.
        let mut invocation = String::new();
        if libraries.values().any(|v| v.len() > 1) {
            let mut probe = tc.cargo("rustc");
            options(&mut probe, manifest, config, project);
            probe
                .arg("-p")
                .arg(root["name"].as_str().unwrap())
                .arg("-v");
            if build.get_args().any(|arg| arg == "--lib") {
                probe.arg("--lib");
            }
            let info = probe.args(["--", "--print=cfg"]).output()?;
            if info.status.success() {
                invocation = String::from_utf8_lossy(&info.stderr)
                    .lines()
                    .rev()
                    .find(|line| line.contains("--print=cfg") && line.contains("--crate-name"))
                    .unwrap_or_default()
                    .to_owned();
            }
        }
        for (alias, pkg) in required {
            let package = meta["packages"]
                .as_array()
                .unwrap()
                .iter()
                .find(|p| p["id"] == pkg)
                .context("missing dependency package")?;
            let path = Path::new(
                package["manifest_path"]
                    .as_str()
                    .context("missing manifest path")?,
            )
            .parent()
            .and_then(Path::to_str)
            .context("invalid package directory")?;
            let features = meta["resolve"]["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|p| p["id"] == pkg)
                .context("missing dependency node")?;
            let spec = toml::Table::from_iter([
                ("package".into(), package["name"].as_str().unwrap().into()),
                ("path".into(), path.into()),
                (
                    "features".into(),
                    toml::Value::Array(strings(&features["features"]).map(Into::into).collect()),
                ),
                ("default-features".into(), false.into()),
            ]);
            self.resolved.insert(alias.into(), spec.into());
            let candidates = libraries
                .get(pkg)
                .with_context(|| format!("missing library artifact for {alias} ({pkg})"))?;
            // Cargo may build the same dependency twice, once for a build
            // script and once for the target. Never pick by arrival order.
            let files = if let [files] = candidates.as_slice() {
                files
            } else {
                let mut matching = candidates.iter().filter(|files| {
                    files.iter().any(|file| {
                        invocation
                            .contains(&format!("{alias}={}.", file.with_extension("").display()))
                    })
                });
                let files = matching
                    .next()
                    .with_context(|| format!("ambiguous Cargo artifacts for {pkg}"))?;
                ensure!(
                    matching.next().is_none(),
                    "ambiguous Cargo artifacts for {pkg}"
                );
                files
            };
            ensure!(
                !self.direct.contains_key(alias),
                "duplicate dependency alias {alias}"
            );
            self.direct.insert(alias.into(), files.clone());
        }
        Ok(())
    }

    pub(crate) fn dirs(&self) -> impl Iterator<Item = &PathBuf> {
        self.dirs.iter()
    }

    pub(crate) fn configure(&self, cmd: &mut Command) {
        for dir in &self.dirs {
            cmd.arg("-L").arg(format!("dependency={}", dir.display()));
        }
        for native in &self.native {
            cmd.arg("-L").arg(native);
        }
        for (alias, files) in &self.direct {
            for file in files {
                cmd.arg("--extern")
                    .arg(format!("{alias}={}", file.display()));
            }
        }
        for (alias, path) in &self.shared {
            cmd.arg("--extern")
                .arg(format!("{alias}={}", path.display()));
        }
    }

    pub(crate) fn prelude(&self) -> &'static str {
        // Private packages are referenced through their explicit Rust path.
        // Forcing this dylib into every cell loads its entire dependency graph.
        if self.shared.contains_key("repl_dependencies") {
            "extern crate repl_dependencies;\n"
        } else {
            ""
        }
    }
}
