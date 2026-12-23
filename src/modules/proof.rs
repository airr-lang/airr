//! Proof namespaces are indexed separately from executable AirR modules.
//! A package root, a registered module and a segmented name identify a symbol.
//! Aliases share the same node. Never search the filesystem for extra exports.
use super::*;
#[cfg(feature = "compiler")]
use airr_proof_ir::{Bundle, Component, Digest, Module as ProofModule, Pending, QualifiedName};
#[cfg(feature = "compiler")]
use anyhow::{Context, Result, ensure};
use std::cell::OnceCell;

/// One batch of non-exporting previews. Keys never cross the compiler boundary.
#[cfg(feature = "compiler")]
#[derive(Default)]
pub(crate) struct PreviewProofs {
    #[cfg(feature = "galactic")]
    checked: OnceCell<batch::ProofInputs>,
}

#[cfg(feature = "compiler")]
impl Project<'_> {
    pub(crate) fn validate_preview(
        self,
        _batch: Option<&PreviewProofs>,
    ) -> Result<Self, Diagnostic> {
        #[cfg(feature = "galactic")]
        if let Some(batch) = _batch {
            return batch.validate(self);
        }
        self.validate_proofs(false)
    }
}

#[cfg(feature = "galactic")]
mod batch {
    use super::*;

    #[derive(PartialEq)]
    pub(super) struct ProofInputs {
        settings: crate::cfg::Cfg,
        packages: Vec<u8>,
        sources: Vec<ProofSourceInput>,
    }

    #[derive(PartialEq)]
    struct ProofSourceInput {
        identity: String,
        name: String,
        package: Option<String>,
        parent: Option<usize>,
        imports: HashMap<String, Item>,
        text: String,
    }

    impl PreviewProofs {
        fn inputs(project: &Project<'_>) -> Option<ProofInputs> {
            let cfg = &project.cfg;
            if !cfg.preview.active
                || cfg.preview.used_proofs
                || cfg.single_file
                || cfg.vc != crate::cfg::VcMode::Native
                || cfg.skip_panic_check
                || cfg.proof_request.is_some()
                || project.testing
                || project.rust.needs_cargo()
                || project.proof_policy != airr_proof_ir::AxiomPolicy::AirrStrict.into()
                || !project.proof_libraries.files.is_empty()
                || !(1..project.modules.len()).any(|i| project.imported_math(i))
            {
                return None;
            }
            // Only the entry changes between previews. Compare the loaded sources
            // (including transitive modules), resolved aliases and actual feature
            // selection, not filenames, mtimes or a second filesystem read.
            let mut sources = Vec::new();
            for (i, m) in project.modules.iter().enumerate().skip(1) {
                if m.owned
                    || !(project.imported_math(i) || project.is_standard(i))
                    || m.libraries
                        .values()
                        .any(|item| matches!(item, Item::Module(0)))
                {
                    return None;
                }
                sources.push(ProofSourceInput {
                    identity: m.identity.clone(),
                    name: m.name.clone(),
                    package: m.package_name.clone(),
                    parent: m.parent,
                    imports: m.libraries.clone(),
                    text: m.source_text.to_owned(),
                });
            }
            let packages = serde_json::to_vec(&(
                project.packages.proof_inputs(),
                project.proof_budget,
                project.standard,
                project.compact,
                project.unchecked_access,
            ))
            .ok()?;
            let mut settings = cfg.as_ref().clone();
            settings.preview = Default::default();
            Some(ProofInputs {
                settings,
                packages,
                sources,
            })
        }

        pub(super) fn validate<'a>(&self, project: Project<'a>) -> Result<Project<'a>, Diagnostic> {
            // Only a completed, unconditional declaration pass can seed the
            // batch. In particular a successful entry preview is insufficient.
            if self.checked.get().is_none() && project.cfg.preview.conditional {
                return project.validate_proofs(false);
            }
            let inputs = Self::inputs(&project);
            let reuse = inputs
                .as_ref()
                .is_some_and(|key| self.checked.get() == Some(key));
            let project = project.validate_project_proofs(false, reuse)?;
            if let Some(key) = inputs {
                self.checked.get_or_init(|| key);
            }
            Ok(project)
        }
    }
}

#[derive(Default)]
pub(super) struct Libraries {
    // Visible aliases and canonical declarations, ordered once per importer.
    pub(super) simp: RefCell<HashMap<usize, Vec<(String, usize, usize, i64)>>>,
    pub(super) search_parent: Option<usize>,
    #[cfg(feature = "compiler")]
    pub(super) assistance: OnceCell<(String, std::sync::Arc<Pending>)>,
    reported_budget: OnceCell<()>,
    #[cfg(feature = "compiler")]
    reals: OnceCell<Pending>,
    resident_reports: RefCell<Vec<String>>,
    search_reports: RefCell<Vec<String>>,
    roots: HashMap<(PathBuf, Option<String>), usize>,
    nodes: Vec<Node>,
    #[cfg(feature = "compiler")]
    files: Vec<Source>,
}

struct Node {
    package: usize,
    children: HashMap<String, usize>,
    symbol: Option<(usize, String)>,
}

#[cfg(feature = "compiler")]
pub(super) enum Import<'a> {
    Files(Vec<(String, PathBuf)>),
    Lean(Option<&'a str>),
}

#[cfg(feature = "compiler")]
enum Input {
    Module(Digest),
    Index(Digest),
    Lean(crate::lean::Module),
}

#[cfg(feature = "compiler")]
struct Source {
    module: String,
    path: PathBuf,
    input: Input,
    data: OnceCell<Pending>,
    by_root: HashMap<String, OnceCell<Box<Pending>>>,
}

#[cfg(feature = "compiler")]
impl Source {
    fn label(&self) -> String {
        if self.module.is_empty() {
            self.path.display().to_string()
        } else {
            format!("{} ({})", self.path.display(), self.module)
        }
    }

    fn index(&self) -> Result<Bundle> {
        ensure!(
            !self.by_root.is_empty(),
            "batch export requires a proof index"
        );
        let bundle = Bundle::open(&self.path)?;
        ensure!(
            matches!(self.input, Input::Index(hash) if bundle.directory_hash == hash),
            "proof index changed during import: {}",
            self.label()
        );
        Ok(bundle)
    }

    fn select(&self, names: &[String]) -> Result<Pending> {
        if let Input::Lean(module) = &self.input {
            return module.select(names).with_context(|| self.label());
        }
        self.index()?.load(names)
    }

    fn load(&self, name: &str) -> Result<&Pending> {
        if let Some(cell) = self.by_root.get(name) {
            if cell.get().is_none() {
                let _ = cell.set(Box::new(self.select(&[name.into()])?));
            }
            return Ok(cell.get().unwrap());
        }
        if self.data.get().is_none() {
            let file = ProofModule::open(&self.path)?;
            ensure!(
                matches!(self.input, Input::Module(hash) if file.directory_hash == hash),
                "proof module changed during import: {}",
                self.label()
            );
            let _ = self.data.set(file.load()?);
        }
        Ok(self.data.get().unwrap())
    }
}

#[cfg(feature = "compiler")]
impl Libraries {
    fn node(&mut self, package: usize) -> usize {
        let i = self.nodes.len();
        self.nodes.push(Node {
            package,
            children: HashMap::new(),
            symbol: None,
        });
        i
    }

    fn register(&mut self, location: &Path, import: Import<'_>, offline: bool) -> Result<Item> {
        let path = location
            .canonicalize()
            .with_context(|| location.display().to_string())?;
        let key = (
            path.clone(),
            match import {
                Import::Lean(module) => module.map(str::to_owned),
                Import::Files(_) => None,
            },
        );
        if let Some(&known) = self.roots.get(&key) {
            return Ok(Item::ProofImport(known));
        }
        let root = self.node(self.nodes.len());
        self.roots.insert(key, root);
        let files = match import {
            Import::Lean(module) => {
                let (lean, exports) = crate::lean::Module::open(&path, module, offline)
                    .with_context(|| format!("importing Lean source {}", path.display()))?;
                self.add(
                    root,
                    path,
                    module.unwrap_or_default().into(),
                    Input::Lean(lean),
                    exports,
                )?;
                return Ok(Item::ProofImport(root));
            }
            Import::Files(files) => files,
        };
        ensure!(
            !files.is_empty(),
            "no registered modules in {}",
            location.display()
        );
        for (module, path) in files {
            let (input, exports) = match path.extension().and_then(|s| s.to_str()) {
                Some("airp") => {
                    let index = ProofModule::open(&path)?;
                    (
                        Input::Module(index.directory_hash),
                        index
                            .entries()
                            .filter(|e| e.public)
                            .map(|e| e.name.clone())
                            .collect::<Vec<_>>(),
                    )
                }
                Some("airpi") => {
                    let index = Bundle::open(&path)?;
                    let exports = index
                        .roots()
                        .map(|(name, _)| QualifiedName::path(name))
                        .collect();
                    (Input::Index(index.directory_hash), exports)
                }
                _ => anyhow::bail!("expected .airp or .airpi file, got {}", path.display()),
            };
            self.add(root, path, module, input, exports)?;
        }
        Ok(Item::ProofImport(root))
    }

    fn add(
        &mut self,
        root: usize,
        path: PathBuf,
        module: String,
        input: Input,
        exports: Vec<QualifiedName>,
    ) -> Result<()> {
        let indexed = !matches!(input, Input::Module(_));
        let file = self.files.len();
        self.files.push(Source {
            module,
            path,
            input,
            data: OnceCell::new(),
            by_root: HashMap::new(),
        });
        for entry in exports {
            let mut id = root;
            let mut parts = vec![];
            for component in &entry.0 {
                let Component::Text(s) = component else {
                    anyhow::bail!("numeric proof name cannot be imported: {}", entry.display())
                };
                ensure!(
                    !s.is_empty() && !s.contains('.') && !s.contains("::"),
                    "invalid proof path {}",
                    entry.display()
                );
                parts.push(s.as_str());
                id = if let Some(&i) = self.nodes[id].children.get(s) {
                    i
                } else {
                    let child = self.node(root);
                    self.nodes[id].children.insert(s.clone(), child);
                    child
                };
            }
            if let Some((old, name)) = &self.nodes[id].symbol {
                anyhow::bail!(
                    "duplicate public proof {name} in {} and {}",
                    self.files[*old].label(),
                    self.files[file].label()
                );
            }
            let name = parts.join(".");
            if indexed {
                self.files[file]
                    .by_root
                    .insert(name.clone(), OnceCell::new());
            }
            self.nodes[id].symbol = Some((file, name));
        }
        Ok(())
    }
}

impl Libraries {
    pub(super) fn namespace(&self, id: usize) -> bool {
        self.nodes[id].symbol.is_none() || !self.nodes[id].children.is_empty()
    }

    pub(super) fn child(&self, parent: usize, name: &str, path: &[&str]) -> Result<Item, String> {
        let node = &self.nodes[parent];
        node.children
            .get(name)
            .copied()
            .map(Item::ProofImport)
            .ok_or_else(|| {
                let (source, module) = self
                    .roots
                    .iter()
                    .find(|(_, id)| **id == node.package)
                    .unwrap()
                    .0;
                format!(
                    "missing public proof {} in {}{}",
                    path.join("::"),
                    source.display(),
                    module
                        .as_ref()
                        .map(|m| format!(" ({m})"))
                        .unwrap_or_default()
                )
            })
    }
}

impl Project<'_> {
    /// Enumerate only explicitly registered binary libraries. Looking up
    /// lemmas must not resolve a Lake project or scan sibling directories.
    #[cfg(feature = "query")]
    pub(crate) fn proof_catalog(&self, path: &Path) -> Result<Vec<(String, String, PathBuf)>> {
        let mut files = std::collections::BTreeSet::new();
        let mut aliases = std::collections::HashSet::new();
        for (alias, item) in &self.modules[0].libraries {
            let Item::ProofImport(root) = item else {
                continue;
            };
            aliases.insert(alias.as_str());
            for node in &self.proof_libraries.nodes {
                if node.package == *root
                    && let Some((id, _)) = &node.symbol
                {
                    let file = &self.proof_libraries.files[*id];
                    if !matches!(file.input, Input::Lean(_)) {
                        files.insert((alias.clone(), file.module.clone(), file.path.clone()));
                    }
                }
            }
        }
        let (manifest, _, _) =
            Manifest::for_source_in(path.parent().unwrap_or(Path::new(".")), self.workspace)
                .map_err(|e| anyhow::anyhow!("{}", e.message))?;
        if let Some(root) = manifest {
            let add = |files: &mut std::collections::BTreeSet<_>,
                       alias: &str,
                       package: &Manifest|
             -> Result<()> {
                let Some(modules) = package.table.get("proof").and_then(|p| p.get("modules"))
                else {
                    return Ok(());
                };
                for (module, file) in modules.as_table().context("expected [proof.modules]")? {
                    files.insert((
                        alias.to_owned(),
                        module.clone(),
                        package
                            .dir
                            .join(file.as_str().context("expected proof module path")?),
                    ));
                }
                Ok(())
            };
            if let Some(name) = root.name() {
                add(&mut files, &name, &root)?;
            }
            if let Some(deps) = root
                .table
                .get("dependencies")
                .and_then(toml::Value::as_table)
            {
                for (alias, dep) in deps {
                    if aliases.contains(alias.as_str()) {
                        continue;
                    }
                    let Some(relative) = dep.get("path").and_then(toml::Value::as_str) else {
                        continue;
                    };
                    let location = root.dir.join(relative);
                    if location
                        .extension()
                        .is_some_and(|e| e == "airp" || e == "airpi")
                    {
                        files.insert((alias.clone(), String::new(), location));
                    } else if location.join("AirR.toml").is_file() {
                        let dep_manifest =
                            Manifest::read_in(&location.join("AirR.toml"), self.workspace)
                                .map_err(|e| anyhow::anyhow!("{}", e.message))?;
                        let expected = dep
                            .get("package")
                            .and_then(toml::Value::as_str)
                            .unwrap_or(alias);
                        let actual = dep_manifest
                            .table
                            .get("package")
                            .and_then(|p| p.get("name"))
                            .and_then(toml::Value::as_str);
                        if actual.is_some_and(|n| n.replace('-', "_") == expected.replace('-', "_"))
                        {
                            add(&mut files, alias, &dep_manifest)?;
                        }
                    }
                }
            }
        }
        Ok(files.into_iter().collect())
    }

    pub(crate) fn proof_options(&self) -> airr_proof_ir::ProofOptions {
        if self.cfg.proof_report {
            self.proof_libraries.reported_budget.get_or_init(|| {
                eprintln!(
                    "proof-budget {}",
                    serde_json::to_string(&self.proof_budget).expect("serializable budget")
                );
            });
        }
        airr_proof_ir::ProofOptions {
            policy: self.proof_policy.clone(),
            budget: Some(self.proof_budget),
        }
    }

    #[cfg(feature = "compiler")]
    pub(super) fn link_proof_library(
        &mut self,
        id: usize,
        alias: &str,
        pos: Position,
        path: &Path,
        import: Import<'_>,
    ) -> Result<(), Diagnostic> {
        if self.cfg.resident {
            return Err(Diagnostic::compiler(
                "external imports require a local check",
            ));
        }
        if let Some(w) = self.workspace {
            w.uncacheable();
        }
        if matches!(import, Import::Lean(_)) && (self.cfg.editor || !self.modules[id].owned) {
            return Err(module_error(
                pos,
                "Lean source builds require a direct import in the root project on the CLI",
            )
            .in_file(&self.modules[id].source));
        }
        let item = self
            .proof_libraries
            .register(path, import, self.cfg.offline)
            .map_err(|why| {
                module_error(pos, format!("{why:#}")).in_file(&self.modules[id].source)
            })?;
        if self.direct(id, alias).is_some()
            || self.modules[id]
                .libraries
                .insert(alias.into(), item)
                .is_some_and(|other| other != item)
        {
            return Err(
                module_error(pos, format!("conflicting sources for {alias}"))
                    .in_file(&self.modules[id].source),
            );
        }
        Ok(())
    }

    pub(crate) fn report_axioms(&self, report: &airr_proof_ir::AxiomReport) {
        if self.cfg.proof_report || !self.proof_policy.is_strict() {
            let row = serde_json::to_string(report).expect("serializable report");
            if self.cfg.resident {
                self.proof_libraries.resident_reports.borrow_mut().push(row);
            } else {
                eprintln!("axioms {row}");
            }
        }
    }

    pub(crate) fn report_search(&self, message: String) {
        if self.cfg.resident {
            self.proof_libraries
                .search_reports
                .borrow_mut()
                .push(message);
        } else {
            eprintln!("{message}");
        }
    }

    #[cfg(all(feature = "compiler", target_os = "linux"))]
    pub(crate) fn take_search_reports(&self) -> Vec<String> {
        self.proof_libraries.search_reports.take()
    }

    #[cfg(all(feature = "compiler", target_os = "linux"))]
    pub(crate) fn take_axiom_reports(&self) -> Vec<String> {
        self.proof_libraries.resident_reports.take()
    }

    pub(crate) fn rejected_proof(&self, name: &str, error: &anyhow::Error) {
        self.report_axioms(&airr_proof_ir::AxiomReport::rejected(
            self.proof_policy.clone(),
            name,
            error,
        ));
    }
}

#[cfg(feature = "compiler")]
impl Project<'_> {
    pub(crate) fn proof_symbol(&self, id: usize) -> Result<(usize, usize, &str)> {
        let node = &self.proof_libraries.nodes[id];
        let (file, name) = node
            .symbol
            .as_ref()
            .context("expected a public proof declaration, got a namespace")?;
        Ok((node.package, *file, name))
    }

    // Only the root project can select the implementation of Real. A
    // dependency referring to Real cannot start a Lean build of its own.
    pub(super) fn real_library(&self) -> Result<&Pending> {
        let libs = &self.proof_libraries;
        if let Some(env) = libs.reals.get() {
            return Ok(env);
        }
        let import = self.modules[0].file.imports.iter()
            .find(|i| i.alias == "Real")
            .context("Real requires `use mathlib::Real` in the root file and a Mathlib dependency in AirR.toml")?;
        let Item::ProofImport(id) = self.path(0, &import.path, false).map_err(anyhow::Error::msg)? else {
            anyhow::bail!("expected an imported Mathlib Real namespace")
        };
        let namespace = &libs.nodes[id];
        ensure!(
            libs.nodes[namespace.package].children.get("Real") == Some(&id),
            "expected the Mathlib Real namespace"
        );
        let mut files = namespace.children.values().filter_map(|&node| {
            libs.nodes[node].symbol.as_ref().map(|(file, _)| *file)
        });
        let file = files.next().context("missing Mathlib Real declarations")?;
        ensure!(files.all(|i| i == file), "ambiguous Mathlib Real source");
        let source = &libs.files[file];
        let roots = include_str!("../../airr_math_with_lean/real_roots.txt")
            .split_whitespace()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let env = match &source.input {
            Input::Lean(module) => {
                ensure!(
                    source.module == "Mathlib.Basic.Real.Basic",
                    "import the Lake module Mathlib.Basic.Real.Basic for Real"
                );
                module.select_with_source(
                    &roots,
                    Some(("AirRReal", include_str!("../../airr_math_with_lean/AirRReal.lean"))),
                )?
            }
            Input::Index(_) => source.select(&roots)?,
            Input::Module(_) => anyhow::bail!("expected a Lake project or a .airpi index for Real"),
        };
        Ok(libs.reals.get_or_init(|| env))
    }

    pub(crate) fn proof_environment(&self, file: usize, name: &str) -> Result<&Pending> {
        self.proof_libraries.files[file].load(name)
    }

    pub(super) fn proof_module_loaded_together(
        &self,
        file: usize,
        mut files: impl Iterator<Item = usize>,
    ) -> bool {
        self.proof_libraries.files[file].by_root.is_empty() && files.all(|id| id == file)
    }

    pub(crate) fn proof_selection(
        &self,
        mut files: Vec<usize>,
        roots: &[String],
    ) -> Result<Pending> {
        files.sort_unstable();
        files.dedup();
        let sources = &self.proof_libraries.files;
        if let [file] = files.as_slice() {
            return sources[*file].select(roots);
        }
        // Check each registered digest again before joining. The bundle
        // also requires the same directory, locked export and metadata.
        let indexes = files
            .into_iter()
            .map(|i| sources[i].index())
            .collect::<Result<_>>()?;
        Bundle::join_modules(indexes)?.load(roots)
    }

    pub(crate) fn open_dependent(
        &self,
        owner: usize,
        name: &str,
        positions: &[Position],
        eq: &airr_proof_ir::DependentEquation<'_>,
    ) -> Result<(airr_proof_ir::Goal, Option<airr_proof_ir::Term>)> {
        let mut file = None;
        let mut symbols = HashMap::new();
        for p in eq.references()? {
            let Some(Item::ProofImport(id)) = self
                .resolve_item(owner, &p.text, positions[p.token], None)
                .map_err(|e| anyhow::anyhow!(e.message))?
            else {
                anyhow::bail!("expected an imported proof declaration, got {}", p.text);
            };
            let (_, source, path) = self.proof_symbol(id)?;
            ensure!(
                file.replace(source).is_none_or(|old| old == source),
                "dependent application needs one proof environment"
            );
            symbols.insert(p.token, path);
        }
        let mut roots: Vec<String> = symbols.values().map(|&s| s.to_owned()).collect();
        roots.sort_unstable();
        roots.dedup();
        // A per-root cache cannot represent multiple independent closures.
        // Keep their checked union local to this statement.
        let source = file.map(|i| &self.proof_libraries.files[i]);
        let selected = source
            .filter(|s| !s.by_root.is_empty() && roots.len() > 1)
            .map(|s| s.select(&roots))
            .transpose()?;
        eq.open(name, self.proof_options(), |p| {
            let path = symbols[&p.token];
            let env = match &selected {
                Some(env) => env,
                None => source.context("missing proof environment")?.load(path)?,
            };
            Ok((env, path))
        })
    }
}
