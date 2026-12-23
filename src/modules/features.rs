//! Resolve all incoming requests before parsing any cfg-gated AirR source.
use super::{Diagnostic, Inputs, Manifest, Position};
use crate::{cfg::Cfg, rust_crates::RustFeatures};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap, btree_map::Entry},
    fs,
    path::{Path, PathBuf},
    rc::Rc,
};

#[derive(Clone, Default)]
pub(super) struct Features {
    pub enabled: BTreeSet<String>,
    pub rust: BTreeMap<String, RustFeatures>,
}

#[derive(Default)]
pub(super) struct Packages {
    manifests: HashMap<PathBuf, Rc<Manifest>>,
}

#[derive(Default, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
struct Request {
    #[serde(default)]
    features: BTreeSet<String>,
    default_features: Option<bool>,
}

impl Manifest {
    fn error(&self, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new("PackageError", Position::START, message)
            .in_file(&self.dir.join("AirR.toml").to_string_lossy())
    }

    fn requests(&self, testing: bool, inputs: Option<&Inputs<'_>>) -> Result<Vec<(PathBuf, Request)>, Diagnostic> {
        let mut requests = Vec::new();
        for group in ["dependencies", "dev-dependencies"] {
            if group == "dev-dependencies" && !testing {
                continue;
            }
            let Some(deps) = self.table.get(group).and_then(toml::Value::as_table) else {
                continue;
            };
            for (name, dep) in deps {
                let Some(path) = dep.get("path").and_then(toml::Value::as_str) else {
                    continue;
                };
                let dir = self.dir.join(path);
                if !inputs.map_or_else(|| dir.is_dir(), |w| w.is_dir(&dir)) {
                    if dep.get("features").is_some() || dep.get("default-features").is_some() {
                        return Err(self.error(format!(
                            "{name}: features require a package directory at {path}"
                        )));
                    }
                    continue;
                }
                let request = dep
                    .clone()
                    .try_into()
                    .map_err(|e| self.error(format!("{name}: {e}")))?;
                requests.push((fs::canonicalize(dir)?, request));
            }
        }
        Ok(requests)
    }

    fn select(&mut self, request: Request) {
        let definitions = self.table.get("features");
        if request.default_features.unwrap_or(true)
            && definitions.is_some_and(|defs| defs.get("default").is_some())
        {
            self.features.enabled.insert("default".into());
        }
        self.features.enabled.extend(request.features);
    }

    // Directory builds read export signatures before opening the full project.
    pub(crate) fn source_cfg<'a>(dir: &Path, cfg: &'a Cfg) -> Result<Cow<'a, Cfg>, Diagnostic> {
        let (manifest, options) = Self::for_source(dir)?;
        let cfg = if let Some(mut manifest) = manifest {
            manifest.select(Request::default());
            manifest.expand_features()?;
            cfg.with_features(&manifest.features.enabled)
        } else {
            Cow::Borrowed(cfg)
        };
        Ok(options.profiles.apply(cfg))
    }

    fn expand_features(&mut self) -> Result<(), Diagnostic> {
        let definitions: BTreeMap<String, Vec<String>> = match self.table.get("features") {
            Some(value) => value
                .clone()
                .try_into()
                .map_err(|e| self.error(format!("invalid [features]: {e}")))?,
            None => BTreeMap::new(),
        };
        let rust = self.table.get("rust").and_then(|r| r.get("dependencies"));
        let mut pending: Vec<_> = self.features.enabled.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            let entries = definitions.get(&name).ok_or_else(|| {
                self.error(format!(
                    "unknown feature {name:?} in package {}",
                    self.name().unwrap_or_default()
                ))
            })?;
            for entry in entries {
                let (alias, enable, feature) = if let Some(alias) = entry.strip_prefix("dep:") {
                    (alias, true, None)
                } else if let Some((alias, feature)) = entry.split_once('/') {
                    if feature.is_empty() || feature.contains('/') {
                        return Err(self.error(format!("invalid feature {entry:?} in {name}")));
                    }
                    match alias.strip_suffix('?') {
                        Some(alias) => (alias, false, Some(feature)),
                        None => (alias, true, Some(feature)),
                    }
                } else {
                    if self.features.enabled.insert(entry.clone()) {
                        pending.push(entry.clone());
                    }
                    continue;
                };
                let Some(dep) = rust.and_then(|deps| deps.get(alias)) else {
                    return Err(self.error(format!(
                        "feature {name} refers to unknown Rust dependency {alias:?}"
                    )));
                };
                if feature.is_none()
                    && dep.get("optional").and_then(toml::Value::as_bool) != Some(true)
                {
                    return Err(self.error(format!("{entry} requires an optional Rust dependency")));
                }
                // Weak requests contribute features, but never activate a dependency.
                // Decide whether to register it only after visiting the full closure.
                let forwarded = self.features.rust.entry(alias.into()).or_default();
                forwarded.enabled |= enable;
                if let Some(feature) = feature {
                    forwarded.features.insert(feature.into());
                }
            }
        }
        Ok(())
    }
}

impl Packages {
    #[cfg(feature = "galactic")]
    pub(super) fn proof_inputs(&self) -> BTreeMap<&Path, (&toml::Table, &BTreeSet<String>)> {
        self.manifests
            .iter()
            .map(|(dir, package)| (dir.as_path(), (&package.table, &package.features.enabled)))
            .collect()
    }

    /// Resolve forwarded features exactly as the module loader does. Cargo
    /// needs these private libraries in the worker even when only an AirR
    /// package is named in the application's manifest.
    pub(super) fn session_crates(
        &mut self,
        dir: &Path,
        dependencies: &toml::Table,
    ) -> Result<crate::rust_crates::RustCrates, Diagnostic> {
        let mut root = Manifest::default();
        root.dir = dir.into();
        root.table
            .insert("dependencies".into(), dependencies.clone().into());
        self.resolve(root, false, None)?;
        let mut packages: Vec<_> = self.manifests.values().collect();
        packages.sort_by_key(|m| &m.dir);
        let mut rust = crate::rust_crates::RustCrates::default();
        for package in packages {
            if let Some(deps) = package
                .table
                .get("rust")
                .and_then(|r| r.get("dependencies"))
            {
                for (alias, spec) in deps
                    .as_table()
                    .ok_or_else(|| package.error("expected [rust.dependencies] table"))?
                {
                    rust.register(alias, spec, &package.dir, package.features.rust.get(alias))
                        .map_err(|why| package.error(why))?;
                }
            }
        }
        Ok(rust)
    }

    pub fn resolve(
        &mut self,
        mut root: Manifest,
        testing: bool,
        inputs: Option<&Inputs<'_>>,
    ) -> Result<Rc<Manifest>, Diagnostic> {
        if root.dir.as_os_str().is_empty() {
            return Ok(Rc::new(root));
        }
        let root_dir = fs::canonicalize(&root.dir)?;
        root.select(Request::default());
        let mut pending = root.requests(testing, inputs)?;
        let mut graph = BTreeMap::from([(root_dir.clone(), root)]);
        while let Some((dir, request)) = pending.pop() {
            if self.manifests.contains_key(&dir) {
                continue;
            }
            let package = match graph.entry(dir) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let package = Manifest::read_in(&entry.key().join("AirR.toml"), inputs)?;
                    pending.extend(package.requests(false, inputs)?);
                    entry.insert(package)
                }
            };
            package.select(request);
        }
        for (dir, mut package) in graph {
            package.expand_features()?;
            self.manifests.insert(dir, Rc::new(package));
        }
        Ok(self.manifests[&root_dir].clone())
    }

    pub fn package(&mut self, dir: &Path, inputs: Option<&Inputs<'_>>) -> Result<Rc<Manifest>, Diagnostic> {
        if let Some(package) = self.manifests.get(&fs::canonicalize(dir)?) {
            return Ok(package.clone());
        }
        // A library(path = ...) import can introduce a separate package tree.
        self.resolve(Manifest::read_in(&dir.join("AirR.toml"), inputs)?, false, inputs)
    }
}
