mod associated;
mod axioms;
#[cfg(feature = "compiler")]
pub(crate) use axioms::update_axiom;
mod derive;
pub(crate) use derive::BorrowProjection;
mod docs;
mod exports;
#[cfg(feature = "compiler")]
mod features;
mod implementations;
mod inherent;
pub(crate) mod instances;
mod list_predicate;
mod manifest;
mod proof;
#[cfg(feature = "compiler")]
pub(crate) use proof::PreviewProofs;
#[cfg(feature = "compiler")]
mod session;
#[cfg(feature = "compiler")]
pub(crate) use session::SessionFiles;
#[cfg(feature = "compiler")]
use crate::workspace::Inputs;
mod traits;
mod types;
pub(crate) use implementations::{ReadMethod, ReadReceiver, match_type, matches_type_hint};
pub use traits::{FunctionId, Implementation, TraitId};
pub(crate) mod bundled {
    use std::path::Path;

    #[cfg(not(all(feature = "web-packages", target_arch = "wasm32")))]
    const SOURCES: &[(&str, &str)] = airr_embed::airr_sources!();
    #[cfg(all(feature = "web-packages", target_arch = "wasm32"))]
    const SOURCES: &[(&str, &str)] = airr_embed::airr_sources!(std);
    // Each browser worker owns its own Wasm instance. Drop the worker to
    // release all parsed sources when the user disables the library.
    #[cfg(all(feature = "web-packages", target_arch = "wasm32"))]
    static MATH: std::sync::OnceLock<std::collections::HashMap<String, String>> =
        std::sync::OnceLock::new();

    #[cfg(all(feature = "web-packages", target_arch = "wasm32"))]
    pub(crate) fn load_math(json: &str) -> bool {
        let Ok(files) = serde_json::from_str::<std::collections::HashMap<String, String>>(json)
        else {
            return false;
        };
        files.contains_key("airr_math/src/lib.airr")
            && files.keys().all(|key| key.starts_with("airr_math/src/") && key.ends_with(".airr"))
            && MATH.set(files).is_ok()
    }
    pub(crate) const PATH_FACTORIES: &[&str] = &["cwd", "home"];

    pub(crate) fn source(path: &Path) -> Option<&'static str> {
        let name = path.to_str()?;
        #[cfg(windows)]
        let key = name.replace('\\', "/");
        #[cfg(windows)]
        let name = key.as_str();
        #[cfg(all(feature = "web-packages", target_arch = "wasm32"))]
        if name.starts_with("airr_math/src/") {
            return MATH.get()?.get(name).map(String::as_str);
        }
        let i = SOURCES
            .binary_search_by_key(&name, |&(path, _)| path)
            .ok()?;
        Some(SOURCES[i].1)
    }
}
use crate::{
    diagnostic::{Diagnostic, Position},
    parser::{self, SourceFile},
    value::{NativeType, RecordType, Ty},
};
use docs::{attach_doc, doc_tests};
pub(crate) use manifest::Comptime;
#[cfg(feature = "compiler")]
pub(crate) use manifest::Manifest;
#[cfg(feature = "compiler")]
pub use manifest::library_entry;
#[cfg(feature = "compiler")]
use std::fs;
use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    rc::Rc,
};
use typed_arena::Arena;

fn module_error(pos: Position, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new("ModuleError", pos, message)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Item {
    ArenaNew(usize),
    Module(usize),
    #[cfg_attr(not(feature = "compiler"), expect(dead_code, reason = "only the Rust loader creates these items"))]
    RustCrate(usize),
    #[cfg_attr(not(feature = "compiler"), expect(dead_code, reason = "only the Rust loader creates these items"))]
    RustDeclaration(usize),
    #[cfg_attr(not(feature = "compiler"), expect(dead_code, reason = "only the Rust loader creates these items"))]
    RustFunction(usize),
    Constant(usize, usize),
    Proof(usize, usize),
    ProofImport(usize),
    Predicate(usize, usize),
    Relation(usize, usize),
    Lemma(usize, usize),
    ProofConstructor(usize, usize, usize),
    Function(usize, usize),
    Inherent(FunctionId),
    Template(usize, usize),
    TypeAlias(usize, usize),
    Struct(usize, usize),
    RefinementCheck(usize, usize),
    Enum(usize, usize),
    Variant(usize, usize, usize),
    Trait(TraitId),
    TraitMethod(TraitId, usize),
    Type(NativeType),
    Primitive(usize, usize),
}

#[cfg_attr(not(feature = "compiler"), expect(dead_code, reason = "the checker tracks proof availability; only native export reads the evidence"))]
pub(crate) enum CheckedProof<'a> {
    #[cfg(feature = "compiler")]
    Pending,
    Axiom,
    Local(airr_proof_ir::Proof<'a>),
    Solved(Box<airr_proof_ir::Solution>),
}

#[cfg(feature = "compiler")]
impl CheckedProof<'_> {
    pub(crate) fn emit(&self) -> anyhow::Result<String> {
        match self {
            Self::Pending => anyhow::bail!("a planned proof has no evidence"),
            Self::Axiom => anyhow::bail!("an axiom is not a proved theorem"),
            Self::Local(proof) => proof.emit(),
            Self::Solved(proof) => proof.emit(),
        }
    }
}

pub struct Module<'a> {
    pub file: Rc<SourceFile<'a>>,
    // Resolved candidates depend on imports, so keep them out of cached syntax.
    pub(crate) checked_proofs: Vec<CheckedProof<'a>>,
    theorem_impls: Vec<parser::ProofImpl<'a>>,
    pub(crate) bindings_checked: Option<Rc<std::cell::Cell<bool>>>,
    pub(crate) source_text: &'a str,
    pub source: Rc<str>,
    /// Portable name for generated code. Keep the original for local lookups and diagnostics.
    pub(crate) artifact_source: Rc<str>,
    pub name: String,
    /// Declared package name on a library root, independent of import aliases.
    pub(crate) package_name: Option<String>,
    axiom_origin: Option<(String, airr_proof_ir::PackageSource)>,
    pub identity: String,
    pub owned: bool,
    parent: Option<usize>,
    items: HashMap<&'a str, (Item, bool)>,
    pub(crate) libraries: HashMap<String, Item>,
    exports: indexmap::IndexMap<&'a str, Item>,
}

impl<'a> Module<'a> {
    fn proof_impls(&self) -> impl Iterator<Item = &parser::ProofImpl<'a>> {
        self.file.proof_impls.iter().chain(&self.theorem_impls)
    }

    fn child(&self, name: &str) -> Option<usize> {
        match self.items.get(name) {
            Some(&(Item::Module(id), _)) => Some(id),
            _ => None,
        }
    }
}

pub type ReceiverBounds = std::collections::BTreeMap<Vec<String>, Vec<usize>>;
type ResolutionKey = (TraitId, crate::value::Ty, Vec<Option<crate::value::Ty>>);
type LayoutKey = (usize, usize, Vec<crate::value::Ty>);
type ClosureKey = (String, crate::value::Code);
type ClosureSource<'a> = (Rc<parser::Closure<'a>>, Option<Rc<[parser::Import<'a>]>>);

pub struct Project<'a> {
    pub(crate) contracts: RefCell<crate::check::ContractSession>,
    pub(crate) constants: crate::check::Constants,
    pub(crate) unchecked_access: bool,
    pub(crate) compact: bool,
    pub(crate) record_native_calls: bool,
    #[cfg(feature = "analysis")]
    pub(crate) hints: Option<RefCell<crate::check::hints::Facts>>,
    pub(crate) record_dependency_sites: bool,
    pub(crate) rust: crate::rust_crates::RustCrates,
    pub(crate) warned_results: RefCell<HashSet<(usize, Position)>>,
    pub(crate) closures: RefCell<HashMap<ClosureKey, ClosureSource<'a>>>,
    #[cfg(feature = "ts")]
    pub(crate) borrowed_callbacks: RefCell<HashSet<crate::value::ClosureType>>,
    #[cfg(all(feature = "compiler", feature = "ts"))]
    pub(crate) ts_exports: crate::ts::policy::Exports,
    pub modules: Vec<Module<'a>>,
    arena: &'a Arena<String>,
    #[cfg(feature = "compiler")]
    pub(crate) workspace: Option<&'a Inputs<'a>>,
    #[cfg(feature = "compiler")]
    session_files: Option<&'a dyn session::ParseFile>,
    testing: bool,
    pub cfg: std::borrow::Cow<'a, crate::cfg::Cfg>,
    #[cfg(feature = "compiler")]
    packages: features::Packages,
    pub(crate) proof_policy: airr_proof_ir::Authority,
    pub(crate) proof_budget: airr_proof_ir::LibraryBudget,
    proof_config: airr_proof_ir::ProofConfig,
    proof_libraries: proof::Libraries,
    active: Vec<PathBuf>,
    #[cfg(feature = "compiler")]
    libraries: HashMap<PathBuf, usize>,
    layouts: RefCell<HashMap<LayoutKey, RecordType>>,
    implementations: RefCell<implementations::TraitIndex<Rc<Implementation>>>,
    patterns: implementations::TraitIndex<implementations::ImplPattern>,
    blanket_traits: indexmap::IndexSet<TraitId>,
    inherent: HashMap<&'a str, Vec<inherent::Method>>,
    resolving: RefCell<Vec<ResolutionKey>>,
    standard: Option<usize>,
    pub(crate) callable: Option<TraitId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Script,
    Bundled,
    #[cfg(feature = "compiler")]
    File,
}

#[derive(Clone)]
pub(crate) struct Parsed<'a> {
    file: Rc<SourceFile<'a>>,
    bindings_checked: Option<Rc<std::cell::Cell<bool>>>,
}

impl<'a> From<SourceFile<'a>> for Parsed<'a> {
    fn from(file: SourceFile<'a>) -> Self {
        Self {
            file: Rc::new(file),
            bindings_checked: None,
        }
    }
}

#[derive(Clone, Copy)]
struct Place<'p> {
    path: &'p Path,
    #[cfg(feature = "compiler")]
    source_root: &'p Path,
    child_dir: &'p Path,
    #[cfg(feature = "compiler")]
    manifest: &'p Manifest,
    parent: Option<usize>,
    owned: bool,
    origin: Origin,
}

impl Place<'_> {
    #[cfg(feature = "compiler")]
    fn artifact_source(self, id: usize, source: &Rc<str>) -> std::io::Result<Rc<str>> {
        if self.origin != Origin::File {
            return Ok(source.clone());
        }
        if self.owned {
            let path = std::path::absolute(self.path)?;
            if let Ok(relative) = path.strip_prefix(self.source_root)
                && relative
                    .components()
                    .all(|c| matches!(c, std::path::Component::Normal(_)))
            {
                let relative = relative.to_string_lossy();
                #[cfg(windows)]
                let relative = relative.replace('\\', "/");
                return Ok(Rc::from(&*relative));
            }
        }
        // Imports may point anywhere, including outside the workspace. An
        // ordinal distinguishes equal leaf names without exposing the parent.
        let leaf = self.path.file_name().unwrap_or_default().to_string_lossy();
        Ok(format!("<file-{id}>/{leaf}").into())
    }

    fn identity(self, _project: &Project<'_>, _synthetic: bool) -> std::io::Result<PathBuf> {
        match self.origin {
            Origin::Bundled | Origin::Script => Ok(self.path.into()),
            #[cfg(feature = "compiler")]
            Origin::File => match _project.workspace {
                Some(w) => w.identity(self.path),
                None if _synthetic => std::path::absolute(self.path),
                None => fs::canonicalize(self.path),
            },
        }
    }

    fn has_file(self, path: &Path, _project: &Project<'_>) -> bool {
        match self.origin {
            Origin::Bundled => bundled::source(path).is_some(),
            Origin::Script => false,
            #[cfg(feature = "compiler")]
            Origin::File => _project.workspace.map_or_else(|| path.is_file(), |w| w.is_file(path)),
        }
    }
}

#[cfg(feature = "compiler")]
pub(crate) enum RustInputs<'s, 'a> {
    Manifest,
    Workspace { inputs: &'a Inputs<'a>, module: bool },
    // Both standalone and Cargo modules check exported bodies in typed_entry.
    Module(Option<Rc<crate::rust_crates::CargoProject>>),
    Session {
        files: &'a dyn session::ParseFile,
        rust: Option<(&'s mut crate::rust_crates::SessionSignatures, &'s mut rust_repl::Session)>,
        dropped: &'s [(usize, String)],
    },
}

#[cfg(feature = "compiler")]
pub(crate) fn session_crates(
    dir: &Path,
    packages: &toml::Table,
) -> Result<crate::rust_crates::RustCrates, Diagnostic> {
    features::Packages::default().session_crates(dir, packages)
}

impl<'a> Project<'a> {
    pub fn keep_source(&self, source: String) -> &'a str {
        self.arena.alloc(source)
    }

    fn new(
        arena: &'a Arena<String>,
        cfg: &'a crate::cfg::Cfg,
        testing: bool,
        options: manifest::BuildOptions,
        proof_config: airr_proof_ir::ProofConfig,
        proof_policy: airr_proof_ir::Authority,
        proof_budget: airr_proof_ir::LibraryBudget,
    ) -> Result<Self, Diagnostic> {
        let cfg = std::borrow::Cow::Borrowed(cfg);
        #[cfg(feature = "compiler")]
        let cfg = options.profiles.apply(cfg);
        let mut limits = options.comptime;
        if cfg.editor || cfg.single_file {
            limits.max_steps = limits.max_steps.min(100_000);
            limits.max_unroll = limits.max_unroll.min(1024);
            limits.max_value_bytes = limits.max_value_bytes.min(4 * 1024 * 1024);
        }
        if cfg.single_file {
            limits.max_depth = 64;
            limits.max_dependencies = 64;
            limits.max_nesting = 32;
        }
        Ok(Self {
            contracts: RefCell::new(crate::check::ContractSession::new(&cfg)?),
            constants: crate::check::Constants::new(limits, &cfg),
            unchecked_access: options.unchecked_access,
            compact: cfg.compact.unwrap_or(options.compact),
            record_native_calls: false,
            #[cfg(feature = "analysis")]
            hints: cfg.collect_hints().then(Default::default),
            record_dependency_sites: false,
            rust: Default::default(),
            modules: vec![],
            warned_results: RefCell::default(),
            closures: RefCell::default(),
            #[cfg(feature = "ts")]
            borrowed_callbacks: RefCell::default(),
            #[cfg(all(feature = "compiler", feature = "ts"))]
            ts_exports: Default::default(),
            arena,
            #[cfg(feature = "compiler")]
            workspace: None,
            #[cfg(feature = "compiler")]
            session_files: None,
            testing,
            cfg,
            #[cfg(feature = "compiler")]
            packages: Default::default(),
            proof_policy,
            proof_budget,
            proof_config,
            proof_libraries: proof::Libraries::default(),
            active: vec![],
            #[cfg(feature = "compiler")]
            libraries: HashMap::new(),
            layouts: RefCell::default(),
            implementations: RefCell::default(),
            patterns: Default::default(),
            blanket_traits: Default::default(),
            inherent: HashMap::new(),
            resolving: RefCell::default(),
            standard: None,
            callable: None,
        })
    }

    /// Only inline modules and the bundled standard and math libraries are available.
    pub(crate) fn single_file(
        source: &'a str,
        arena: &'a Arena<String>,
        cfg: &'a crate::cfg::Cfg,
        testing: bool,
    ) -> Result<Self, Diagnostic> {
        assert!(cfg.single_file);
        let mut project = Self::new(
            arena,
            cfg,
            testing,
            Default::default(),
            Default::default(),
            Default::default(),
            // Quotient and gcd lemmas can exceed the kernel's default 32
            // dependency levels. Keep a smaller stack budget than the CLI.
            airr_proof_ir::LibraryBudget {
                depth: 64,
                arena_bytes: 64 << 20,
                ..Default::default()
            },
        )?;
        let name = crate::frontend::ENTRY;
        project.load(
            Place {
                path: Path::new(name),
                #[cfg(feature = "compiler")]
                source_root: Path::new(""),
                child_dir: Path::new(""),
                #[cfg(feature = "compiler")]
                manifest: &Manifest::default(),
                parent: None,
                owned: true,
                origin: Origin::Script,
            },
            Some(source),
            name.into(),
        )?;
        // Keep ordinary scripts independent of the cost of loading mathematics.
        // Resolve package names through the same module table as a local dependency.
        let math = "airr_math";
        let clients = project.modules.iter().enumerate()
            .filter(|(_, module)| module.owned && module.child(math).is_none())
            .filter(|(_, module)| module.file.imports.iter().any(|i| i.path.first() == Some(&math)))
            .map(|(id, _)| id)
            .collect::<Vec<_>>();
        if !clients.is_empty() {
            #[cfg(all(feature = "web-packages", target_arch = "wasm32"))]
            if bundled::source(Path::new("airr_math/src/lib.airr")).is_none() {
                let import = project.modules[clients[0]].file.imports.iter()
                    .find(|i| i.path.first() == Some(&math)).unwrap();
                return Err(module_error(import.pos, "Enable airr_math in the editor to use this import."));
            }
            let root = project.load_bundled(math)?;
            project.modules[root].package_name = Some(math.into());
            for id in clients {
                project.modules[id].libraries.insert(math.into(), Item::Module(root));
            }
        }
        project.validate(&[], false)?.validate_proofs(false)
    }

    #[cfg(feature = "compiler")]
    pub fn open(
        path: &Path,
        input: Option<String>,
        name: String,
        arena: &'a Arena<String>,
        testing: bool,
        cfg: &'a crate::cfg::Cfg,
    ) -> Result<Self, Diagnostic> {
        Self::open_with_cargo(path, input, name, arena, testing, cfg, RustInputs::Manifest)
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn open_with_cargo(
        path: &Path,
        input: Option<String>,
        name: String,
        arena: &'a Arena<String>,
        testing: bool,
        cfg: &'a crate::cfg::Cfg,
        inputs: RustInputs<'_, 'a>,
    ) -> Result<Self, Diagnostic> {
        let exporting = matches!(inputs, RustInputs::Module(_) | RustInputs::Workspace { module: true, .. });
        Self::prepare_sources(path, input, name, arena, testing, cfg, inputs, false)?
            .validate_proofs(exporting)
    }

    pub(crate) fn validate_proofs(self, exporting: bool) -> Result<Self, Diagnostic> {
        self.validate_project_proofs(exporting, false)
    }

    fn validate_project_proofs(
        self,
        exporting: bool,
        verified_math: bool,
    ) -> Result<Self, Diagnostic> {
        debug_assert!(!verified_math || !exporting);
        let mut project = self;
        #[cfg(feature = "compiler")]
        if let Some(request) = &project.cfg.proof_request
            && !project.modules[0]
                .file
                .proofs
                .iter()
                .any(|d| d.proof.name() == request.name)
        {
            return Err(Diagnostic::new(
                "ProofError",
                Position::START,
                format!("unknown proof fn {}", request.name),
            ));
        }
        if let Err(error) = crate::check::validate_proofs(&mut project, verified_math) {
            if exporting {
                crate::check::validate_declarations(&project, &[], false)?;
            }
            return Err(error);
        }
        #[cfg(feature = "compiler")]
        if let Some(request) = &project.cfg.proof_request
            && project.proof_libraries.assistance.get().is_none()
        {
            return Err(Diagnostic::new(
                "ProofError",
                Position::START,
                format!("{} has no unfinished proof goals", request.name),
            ));
        }
        Ok(project)
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn prepare_sources(
        path: &Path,
        input: Option<String>,
        name: String,
        arena: &'a Arena<String>,
        testing: bool,
        cfg: &'a crate::cfg::Cfg,
        inputs: RustInputs<'_, 'a>,
        review: bool,
    ) -> Result<Self, Diagnostic> {
        let absolute = std::path::absolute(path)?;
        let dir = absolute.parent().unwrap_or(Path::new("."));
        let workspace = match &inputs {
            RustInputs::Workspace { inputs, .. } => Some(*inputs),
            _ => None,
        };
        let (manifest, options, source_root) = Manifest::for_source_in(dir, workspace)?;
        // Freeze authority at the entry point, before following any import.
        let root = manifest.unwrap_or_default();
        if root.table.contains_key("proof") && let Some(w) = workspace {
            w.uncacheable();
        }
        if cfg.resident && root.table.keys().any(|k| !matches!(k.as_str(), "package" | "lib" | "build" | "comptime" | "proof" | "profile")) {
            return Err(Diagnostic::compiler("package requires a local check"));
        }
        let proof_config = root.proof_config(cfg.proof_policy)?;
        let proof_budget = cfg.proof_budget(&root.table).map_err(|e| {
            Diagnostic::new("PackageError", Position::START, e)
                .in_file(&root.dir.join("AirR.toml").to_string_lossy())
        })?;
        let proof_policy = if review {
            Default::default()
        } else {
            proof_config.authority().map_err(|e| {
                Diagnostic::new("PackageError", Position::START, format!("{e:#}"))
                    .in_file(&root.dir.join("AirR.toml").to_string_lossy())
            })?
        };
        let mut project = Self::new(
            arena, cfg, testing, options, proof_config, proof_policy, proof_budget,
        )?;
        project.contracts.get_mut().reviewing_axioms = review;
        project.workspace = workspace;
        let manifest = project.packages.resolve(root, testing, workspace)?;
        let name = if absolute == manifest.library() {
            manifest.name().unwrap_or(name)
        } else {
            name
        };
        let exporting_module = matches!(inputs, RustInputs::Module(_) | RustInputs::Workspace { module: true, .. });
        let (session, dropped) = match inputs {
            RustInputs::Manifest | RustInputs::Workspace { .. } | RustInputs::Module(None) => (None, &[][..]),
            RustInputs::Session { files, rust, dropped } => {
                project.session_files = Some(files);
                (rust, dropped)
            }
            RustInputs::Module(Some(build)) => {
                project.rust.use_cargo(build);
                (None, &[][..])
            }
        };
        project.load(
            Place {
                path,
                source_root,
                child_dir: dir,
                manifest: &manifest,
                parent: None,
                owned: true,
                origin: Origin::File,
            },
            input.map(|text| project.keep_source(text)),
            name,
        )?;
        #[cfg(feature = "ts")]
        if cfg.is_ts() && let Some(ts) = manifest.table.get("ts") {
            project.ts_exports.select(&manifest.dir, ts)?;
        }
        let session = if let Some((signatures, worker)) = session {
            signatures.prepare(&project.rust, worker).map_err(|why| {
                Diagnostic::new("PackageError", Position::START, why)
                    .in_file(&path.to_string_lossy())
            })?;
            Some(signatures)
        } else {
            None
        };
        if cfg.is_ts() && project.rust.needs_cargo() {
            return Err(Diagnostic::new("BackendError", Position::START,
                "the TypeScript backend does not support Rust dependencies"));
        }
        #[cfg(feature = "cpp")]
        if cfg.cpp && project.rust.needs_cargo() {
            return Err(Diagnostic::new("BackendError", Position::START,
                "the C++ backend does not support Rust dependencies"));
        }
        if cfg.resident && project.rust.local_source().is_some() {
            return Err(Diagnostic::compiler("Rust sources require a local check"));
        }
        project
            .rust
            .resolve(
                dir,
                &project.modules[0].libraries,
                cfg.offline,
                cfg.release(),
                cfg.is_build(),
                session,
            )
            .map_err(|why| {
                Diagnostic::new("PackageError", Position::START, why)
                    .in_file(&path.to_string_lossy())
            })?;
        for module in project.modules.iter_mut().filter(|module| module.owned) {
            for (name, item) in project.rust.cargo_libraries() {
                module.libraries.entry(name.into()).or_insert(item);
            }
        }
        if let Some(root) = project.rust.local_root
            && project.rust.local_item("rust").is_none()
        {
            for module in project.modules.iter_mut().filter(|module| module.owned) {
                module
                    .libraries
                    .entry("rust".into())
                    .or_insert(Item::RustCrate(root));
            }
        }
        if !cfg.editor && let Some(std) = project.standard {
            let rust = project.rust.standard_library(dir, cfg.release(), cfg.resident);
            project.modules[std].exports.insert("rust", rust);
        }
        project.validate(dropped, exporting_module)
    }

    fn validate(self, dropped: &[(usize, String)], exporting_module: bool) -> Result<Self, Diagnostic> {
        let mut project = self;
        project.collect_exports()?;
        project.load_search_engine()?;
        for id in 0..project.modules.len() {
            project.validate_imports(id)?;
        }
        if let Some(root) = project.standard
            && let Ok(Item::Trait(id)) = project.path(root, &["crate", "ops", "Callable"], false)
        {
            project.callable = Some(id);
        }
        project.collect_implementations()?;
        project.collect_inherent()?;
        project.collect_theorem_impls()?;
        project.validate_types()?;
        crate::check::validate_contracts(&project)?;
        crate::check::evaluate_constants(&project)?;
        project.validate_derived_fields()?;
        let validation = crate::check::validate_declarations(&project, dropped, exporting_module);
        if let Err(error) = validation {
            // Return the error normally. The editor can still display earlier
            // observations, but module ordinals cannot outlive this project.
            #[cfg(feature = "analysis")]
            if let (Some(hints), Some(inputs)) = (&project.hints, project.workspace) {
                let mut facts = hints.take();
                facts.imported.clear();
                inputs.partial_hints.replace(Some(Box::new(facts)));
            }
            // A deferred export may precede the failing helper or proof.
            // Restore declaration order on the error path only.
            if exporting_module {
                crate::check::validate_declarations(&project, dropped, false)?;
            }
            return Err(error);
        }
        Ok(project)
    }

    fn load_bundled(&mut self, package: &str) -> Result<usize, Diagnostic> {
        let root = Path::new(package).join("src");
        self.bundled_module(&root.join("lib.airr"), &root, None, package)
    }

    fn bundled_module(
        &mut self,
        path: &Path,
        child_dir: &Path,
        parent: Option<usize>,
        name: &str,
    ) -> Result<usize, Diagnostic> {
        self.load(
            Place {
                path,
                #[cfg(feature = "compiler")]
                source_root: Path::new(""),
                child_dir,
                #[cfg(feature = "compiler")]
                manifest: &Manifest::default(),
                parent,
                owned: false,
                origin: Origin::Bundled,
            },
            None,
            name.into(),
        )
    }

    fn load(
        &mut self,
        place: Place<'_>,
        input: Option<&'a str>,
        name: String,
    ) -> Result<usize, Diagnostic> {
        let path = place.path;
        let source = path.to_string_lossy();
        let identity = place.identity(self, input.is_some())
            .map_err(|e| Diagnostic::from(e).in_file(&source))?;
        if self.active.contains(&identity) {
            return Err(
                module_error(Position::START, "cyclic local module or dependency").in_file(&source),
            );
        }
        self.active.push(identity);
        #[cfg(feature = "compiler")]
        let cfg = self.cfg.with_features(&place.manifest.features.enabled);
        #[cfg(not(feature = "compiler"))]
        let cfg = self.cfg.as_ref();
        #[cfg(feature = "compiler")]
        if place.origin == Origin::Bundled && let Some(w) = self.workspace {
            let text = bundled::source(path).ok_or_else(|| {
                module_error(Position::START, format!("missing bundled source {source}"))
            })?;
            let parsed = w.bundled(path, text, &cfg).map_err(|e| e.in_file(&source))?;
            let id = self.add_module(place, name, parsed, text)?;
            self.active.pop();
            return Ok(id);
        }
        let input = match place.origin {
            Origin::Script => input.expect("in-memory script"),
            Origin::Bundled => bundled::source(path).ok_or_else(|| {
                module_error(Position::START, format!("missing bundled source {source}"))
            })?,
            #[cfg(feature = "compiler")]
            Origin::File if input.is_some() => input.unwrap(),
            #[cfg(feature = "compiler")]
            Origin::File => {
                let text = self.workspace.map_or_else(|| fs::read_to_string(path), |w| w.read(path));
                self.arena.alloc(text.map_err(|e| Diagnostic::from(e).in_file(&source))?)
            }
        };
        #[cfg(feature = "compiler")]
        if !place.owned && let Some(cache) = self.session_files {
            let parsed = cache.parse(path, input, &cfg).map_err(|e| e.in_file(&source))?;
            let id = self.add_module(place, name, parsed, input)?;
            self.active.pop();
            return Ok(id);
        }
        let mut file = parser::parse_from_line(input, 1, &cfg, self.testing && place.owned)
            .map_err(|e| e.diagnostic.in_file(&source))?;
        if place.owned && !cfg.editor && !cfg.resident && !cfg.jsonl {
            for &pos in &file.remainder_chains {
                let warning = Diagnostic::new("Warning", pos, parser::REMAINDER_PRECEDENCE);
                eprintln!("{}", warning.at(&source));
            }
        }
        if self.modules.is_empty() {
            #[cfg(feature = "query")]
            if let Some(query) = self.goal_query(0) {
                query
                    .prepare(&mut file.proofs, input)
                    .map_err(|e| e.in_file(&source))?;
            }
            // Check the entry file before resolving dependencies or checking bodies.
            // Test discovery must reject a mixed entry even if no test is selected.
            if let Some(main) = file.functions.iter().find(|f| f.name == "main")
                && let Some(statement) = file.script.statements.first()
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    statement.position().unwrap_or(Position::START),
                    format!(
                        "top-level statement conflicts with main at {source}:{}:{}. Move the statement into main",
                        main.pos.line, main.pos.column
                    ),
                )
                .in_file(&source));
            }
        }
        #[cfg(feature = "compiler")]
        if self.modules.is_empty() && place.origin == Origin::File {
            let package = &place.manifest.dir;
            let referenced = if package.as_os_str().is_empty() {
                let mut names = parser::qualified_names(input);
                names.extend(file.imports.iter().map(|import| import.path[0]));
                names
            } else {
                Default::default()
            };
            if self.cfg.resident && !package.as_os_str().is_empty() && package.join("Cargo.toml").is_file() {
                return Err(Diagnostic::compiler("Cargo requires a local check"));
            }
            if !self.cfg.editor {
                self.rust
                    .project_sources(place.child_dir, package, &referenced, self.cfg.offline)
                    .map_err(|why| {
                        Diagnostic::new("PackageError", Position::START, why).in_file(&source)
                    })?;
            }
        }
        #[cfg(feature = "compiler")]
        if place.owned && place.origin == Origin::File {
            self.rust.reference_cargo(input, &file.imports);
        }
        if self.testing && place.owned {
            for case in doc_tests(input, self.arena, &cfg, &file.excluded_lines)
                .map_err(|e| e.in_file(&source))?
            {
                attach_doc(&mut file, case).map_err(|e| e.in_file(&source))?;
            }
        }
        let id = self.add_module(place, name, file.into(), input)?;
        self.active.pop();
        Ok(id)
    }

    fn add_module(
        &mut self,
        place: Place<'_>,
        name: String,
        parsed: Parsed<'a>,
        source_text: &'a str,
    ) -> Result<usize, Diagnostic> {
        let source = place.path.to_string_lossy();
        #[cfg(windows)]
        let source = if place.origin == Origin::Bundled {
            std::borrow::Cow::Owned(source.replace('\\', "/"))
        } else {
            source
        };
        let Parsed { mut file, bindings_checked } = parsed;
        // Shared leaves have no module declarations or derives to consume.
        let declarations = if let Some(file) = Rc::get_mut(&mut file) {
            #[cfg(feature = "ts")]
            if self.cfg.is_ts() && place.origin == Origin::Bundled && name == "std.compat.queues" {
                crate::ts::js::queues::install(file);
            }
            self.expand_derives(file).map_err(|e| e.in_file(&source))?;
            std::mem::take(&mut file.modules)
        } else {
            debug_assert!(file.modules.is_empty());
            Vec::new()
        };
        let id = self.modules.len();
        let mut items = HashMap::new();
        #[cfg(feature = "compiler")]
        if place.origin == Origin::File && place.parent.is_none()
            && let Some(declared) = file.declared_name
            && let Some(name) = place.manifest.name()
            && std::path::absolute(place.path)? == place.manifest.library()
            && declared != name
        {
            return Err(module_error(
                Position::START,
                format!("declared module {declared} differs from library {name}"),
            )
            .in_file(&source));
        }
        for (i, item) in file.functions.iter().enumerate() {
            if items
                .insert(item.name, (Item::Function(id, i), item.public))
                .is_some()
            {
                return Err(module_error(
                    Position::START,
                    format!("duplicate function {}", item.name),
                )
                .in_file(&source));
            }
        }
        for (i, item) in file.proofs.iter().enumerate() {
            let name = item.proof.name();
            if items
                .insert(name, (Item::Proof(id, i), item.public))
                .is_some()
                || file.templates.iter().any(|t| t.name == name)
            {
                return Err(
                    module_error(item.pos, format!("conflicting name {name}")).in_file(&source)
                );
            }
        }
        for (i, item) in file.constants.iter().enumerate() {
            if items
                .insert(item.name, (Item::Constant(id, i), item.public))
                .is_some()
            {
                return Err(
                    module_error(item.pos, format!("conflicting name {}", item.name))
                        .in_file(&source),
                );
            }
        }
        let enums = file
            .enums
            .iter()
            .enumerate()
            .map(|(i, e)| (e.name, e.pos, Item::Enum(id, i), e.public));
        let predicates = file
            .predicates
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name, p.pos, Item::Predicate(id, i), p.public));
        let relations = file
            .relations
            .iter()
            .enumerate()
            .map(|(i, (f, _))| (f.name, f.pos, Item::Relation(id, i), f.public));
        let lemmas = file
            .lemmas
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name, f.pos, Item::Lemma(id, i), f.public));
        for (name, pos, item, public) in enums.chain(predicates).chain(relations).chain(lemmas) {
            if items.insert(name, (item, public)).is_some() {
                return Err(module_error(pos, format!("conflicting name {name}")).in_file(&source));
            }
        }
        let aliases = file
            .type_aliases
            .iter()
            .enumerate()
            .map(|(i, a)| (a.name, a.pos, Item::TypeAlias(id, i), a.public));
        let structs = file
            .structs
            .iter()
            .enumerate()
            .map(|(i, s)| (s.name, s.pos, Item::Struct(id, i), s.public));
        let traits = file.traits.iter().enumerate().map(|(index, t)| {
            let item = Item::Trait(TraitId { owner: id, index });
            (t.name, t.pos, item, t.public)
        });
        for (name, pos, item, public) in aliases.chain(structs).chain(traits) {
            if items.insert(name, (item, public)).is_some() {
                return Err(module_error(pos, format!("duplicate item {name}")).in_file(&source));
            }
        }
        let source = Rc::<str>::from(source.as_ref());
        let (identity, artifact_source) = match place.parent.map(|p| &self.modules[p]) {
            Some(parent) if parent.source == source => (
                format!("{}::{}", parent.identity, name.rsplit('.').next().unwrap()),
                parent.artifact_source.clone(),
            ),
            _ => (
                self.active
                    .last()
                    .expect("loading module source")
                    .to_string_lossy()
                    .into_owned(),
                #[cfg(feature = "compiler")]
                place.artifact_source(id, &source)?,
                #[cfg(not(feature = "compiler"))]
                source.clone(),
            ),
        };
        // Bundled module names are portable virtual paths. Native path
        // separators must not change the identity of standard-library types.
        #[cfg(windows)]
        let identity = if place.origin == Origin::Bundled {
            identity.replace('\\', "/")
        } else {
            identity
        };
        #[cfg(feature = "compiler")]
        let (package_name, axiom_origin) = if place.origin == Origin::File && place.parent.is_none() {
            (place.manifest.name(), place.manifest.axiom_origin())
        } else {
            (None, None)
        };
        #[cfg(not(feature = "compiler"))]
        let (package_name, axiom_origin) = (None, None);
        self.modules.push(Module {
            checked_proofs: vec![],
            theorem_impls: vec![],
            source: source.clone(),
            artifact_source,
            axiom_origin,
            package_name,
            name,
            identity,
            file,
            bindings_checked,
            source_text,
            parent: place.parent,
            owned: place.owned,
            items,
            libraries: HashMap::new(),
            exports: Default::default(),
        });
        let standard = match place.origin {
            Origin::Bundled => place.parent.is_none() && place.path == Path::new("std/src/lib.airr"),
            Origin::Script => false,
            #[cfg(feature = "compiler")]
            Origin::File => id == 0
                && place.manifest.name().as_deref() == Some("std")
                && std::path::absolute(place.path)? == place.manifest.library(),
        };
        if standard {
            self.standard = Some(id);
            // This module is supplied by the backend, including in single-file
            // builds with no manifest or filesystem-backed adapter.
            #[cfg(feature = "ts")]
            if self.cfg.is_ts() && place.origin == Origin::Bundled {
                let path = Path::new("src/ts/js.airr");
                let file = crate::ts::js::interface(self)
                    .map_err(|e| e.in_file(&path.to_string_lossy()))?;
                self.active.push(path.to_owned());
                let index = self.add_module(
                    Place { path, parent: Some(id), ..place },
                    "std.js".into(), file.into(), crate::ts::js::API,
                )?;
                self.active.pop();
                self.modules[id].items.insert("js", (Item::Module(index), true));
            }
        } else if id == 0 {
            self.load_bundled("std")?;
        }
        for declaration in declarations {
            let child = declaration.name;
            let pos = declaration.pos;
            if place.origin == Origin::Script && declaration.inline.is_none() {
                return Err(module_error(pos, "single-file scripts require inline modules").in_file(&source));
            }
            let base = place.child_dir.to_path_buf();
            #[cfg(feature = "compiler")]
            let mut base = base;
            // A standalone chapter can also be loaded as a child module. Keep
            // sibling modules at the entry root, then try the module's own directory.
            #[cfg(feature = "compiler")]
            if id == 0
                && place.origin == Origin::File
                && let Some(stem) = place.path.file_stem()
            {
                let folder = base.join(stem);
                let exists = |dir: &Path| {
                    if declaration.inline.is_some() {
                        self.workspace.map_or_else(|| dir.join(child).is_dir(), |w| w.is_dir(&dir.join(child)))
                    } else {
                        place.has_file(&dir.join(format!("{child}.airr")), self)
                            || place.has_file(&dir.join(child).join("mod.airr"), self)
                    }
                };
                if !exists(&base) && exists(&folder) {
                    base = folder;
                }
            }
            let nested = base.join(child);
            let label = format!("{}.{child}", self.modules[id].name);
            // All standard signatures are visible in every program. The
            // private tactic implementation needs no exports of its own.
            if place.origin == Origin::Bundled && label == "std.proof.search.engine" {
                self.proof_libraries.search_parent = Some(id);
                continue;
            }
            let child_place = Place {
                parent: Some(id),
                child_dir: &nested,
                ..place
            };
            let index = if let Some(inline) = declaration.inline {
                self.add_module(child_place, label, inline.into(), source_text)?
            } else {
                let flat = base.join(format!("{child}.airr"));
                let folder = nested.join("mod.airr");
                let location = match (place.has_file(&flat, self), place.has_file(&folder, self)) {
                    (true, false) => flat,
                    (false, true) => folder,
                    (true, true) => {
                        return Err(module_error(
                            pos,
                            format!(
                                "ambiguous module {child}: both {} and {} exist",
                                flat.display(),
                                folder.display()
                            ),
                        )
                        .in_file(&source));
                    }
                    _ => {
                        return Err(module_error(
                            pos,
                            format!(
                                "missing module {child}: expected {} or {}",
                                flat.display(),
                                folder.display()
                            ),
                        )
                        .in_file(&source));
                    }
                };
                self.load(
                    Place {
                        path: &location,
                        ..child_place
                    },
                    None,
                    label,
                )?
            };
            if self.modules[index].file.disabled {
                let lines = declaration.doc_start..=declaration.end_line;
                Rc::get_mut(&mut self.modules[id].file)
                    .expect("modules with children are private to the project")
                    .tests
                    .retain(|case| !case.doc || !lines.contains(&case.pos.line));
                continue;
            }
            if self.modules[id]
                .items
                .insert(child, (Item::Module(index), declaration.public))
                .is_some()
            {
                return Err(
                    module_error(pos, format!("duplicate module or item {child}")).in_file(&source),
                );
            }
        }
        // Keep the original lookup order when a template shares a name.
        // Modules, constants and predicates win. Otherwise the first template wins.
        let module = &mut self.modules[id];
        for (i, t) in module.file.templates.iter().enumerate() {
            if !matches!(
                module.items.get(t.name),
                Some((
                    Item::Module(_)
                        | Item::Constant(..)
                        | Item::Predicate(..)
                        | Item::Relation(..)
                        | Item::Lemma(..)
                        | Item::Template(..),
                    _
                ))
            ) {
                module
                    .items
                    .insert(t.name, (Item::Template(id, i), t.public));
            }
        }
        if self.cfg.single_file
            && let Some(import) = module.file.imports.iter().find(|i| i.source.is_some())
        {
            return Err(module_error(import.pos, "single-file scripts cannot import external sources")
                .in_file(&source));
        }
        #[cfg(feature = "compiler")]
        if !self.cfg.single_file {
            self.link_import_sources(id, place.path, place.manifest)?;
        }
        Ok(id)
    }

    #[cfg(feature = "compiler")]
    fn link_import_sources(
        &mut self,
        id: usize,
        path: &Path,
        manifest: &Manifest,
    ) -> Result<(), Diagnostic> {
        let error = |message: String| {
            Diagnostic::new("PackageError", Position::START, message)
                .in_file(&manifest.dir.join("AirR.toml").to_string_lossy())
        };
        if let Some(dependencies) = manifest
            .table
            .get("rust")
            .and_then(|r| r.get("dependencies"))
        {
            if (self.cfg.editor || self.cfg.resident) && dependencies.as_table().is_some_and(|table| !table.is_empty()) {
                return Err(error("Rust dependencies require a CLI build".into()));
            }
            for (alias, declaration) in dependencies
                .as_table()
                .ok_or_else(|| error("expected [rust.dependencies] table".into()))?
            {
                let Some(dependency) = self
                    .rust
                    .register(
                        alias,
                        declaration,
                        &manifest.dir,
                        manifest.features.rust.get(alias),
                    )
                    .map_err(error)?
                else {
                    continue;
                };
                let name = alias.replace('-', "_");
                if matches!(name.as_str(), "std" | "self" | "super" | "crate")
                    || self.direct(id, &name).is_some()
                    || manifest
                        .dependency(&name, self.testing && self.modules[id].owned)
                        .is_some()
                {
                    return Err(error(format!("conflicting dependency name {name}")));
                }
                if self.modules[id]
                    .libraries
                    .insert(name.clone(), Item::RustCrate(dependency))
                    .is_some()
                {
                    return Err(error(format!("conflicting Rust dependency name {name}")));
                }
            }
        }
        let imports: Vec<_> = self.modules[id]
            .file
            .imports
            .iter()
            .map(|i| (i.path[0], i.source.clone(), i.pos))
            .collect();
        for (first, explicit, pos) in imports {
            let own_library = manifest.name().as_deref() == Some(first);
            #[cfg(feature = "ts")]
            if self.cfg.is_ts()
                && let Some(binding) = manifest.table.get("ts")
                    .and_then(|v| v.get("bindings")).and_then(|v| v.get(first))
            {
                if explicit.is_some() || own_library || self.direct(id, first).is_some()
                    || self.modules[id].child(first).is_some()
                    || manifest.dependency(first, self.testing && self.modules[id].owned).is_some()
                    || matches!(first, "std" | "self" | "super" | "crate")
                {
                    return Err(error(format!("conflicting TypeScript binding {first}")));
                }
                let (api, file, text) = crate::ts::bindings::load(self, &manifest.dir, first, binding)?;
                let target = if let Some(&known) = self.libraries.get(&api) {
                    known
                } else {
                    self.active.push(api.clone());
                    let result = self.add_module(
                        Place {
                            path: &api,
                            source_root: &manifest.dir,
                            child_dir: api.parent().unwrap(),
                            manifest: &Manifest::default(),
                            // Local binding types belong to the adapter package.
                            // Its AirR modules may define methods on their handles.
                            parent: api.starts_with(&manifest.dir).then(|| self.package(id)),
                            owned: self.modules[id].owned && api.starts_with(&manifest.dir),
                            origin: Origin::File,
                        },
                        first.into(), file.into(), text,
                    );
                    self.active.pop();
                    let index = result?;
                    self.libraries.insert(api, index);
                    index
                };
                if self.modules[id].libraries.insert(first.into(), Item::Module(target))
                    .is_some_and(|prev| prev != Item::Module(target))
                {
                    return Err(error(format!("conflicting TypeScript binding {first}")));
                }
                continue;
            }
            let mut expected_package = None;
            let location = if let Some(source) = explicit {
                if self.direct(id, first).is_some()
                    || self.modules[id].libraries.contains_key(first)
                {
                    return Err(
                        module_error(pos, format!("conflicting sources for {first}"))
                            .in_file(&self.modules[id].source),
                    );
                }
                path.parent().unwrap_or(Path::new(".")).join(source)
            } else if self.modules[id].child(first).is_some()
                || matches!(first, "self" | "super" | "crate")
            {
                continue;
            } else if own_library
                && self
                    .active
                    .contains(&fs::canonicalize(manifest.library()).unwrap_or_default())
            {
                let mut root = id;
                while let Some(parent) = self.modules[root].parent {
                    root = parent;
                }
                self.modules[id]
                    .libraries
                    .insert(first.into(), Item::Module(root));
                continue;
            } else if own_library {
                manifest.library()
            } else if let Some(dependency) =
                manifest.dependency(first, self.testing && self.modules[id].owned)
            {
                if dependency.get("lake").is_some() || dependency.get("module").is_some() {
                    let invalid = || error(format!(
                        "{first}: a Lake dependency requires only lake and module strings"
                    ));
                    let options = dependency.as_table().ok_or_else(invalid)?;
                    if options.len() != 2 {
                        return Err(invalid());
                    }
                    let field = |key| {
                        options.get(key).and_then(toml::Value::as_str)
                            .filter(|s| !s.is_empty()).ok_or_else(invalid)
                    };
                    self.link_proof_library(
                        id, first, pos, &manifest.dir.join(field("lake")?),
                        proof::Import::Lean(Some(field("module")?)),
                    )?;
                    continue;
                }
                if dependency.as_table().is_some_and(|options| {
                    options.keys().any(|key| {
                        !matches!(
                            key.as_str(),
                            "package" | "path" | "features" | "default-features"
                        )
                    })
                }) {
                    return Err(Diagnostic::new(
                        "PackageError",
                        pos,
                        format!("unsupported dependency options for {first}"),
                    )
                    .in_file(&self.modules[id].source));
                }
                expected_package = Some(
                    dependency
                        .get("package")
                        .and_then(|v| v.as_str())
                        .unwrap_or(first),
                );
                let relative =
                    dependency
                        .get("path")
                        .and_then(|v| v.as_str())
                        .ok_or_else(|| {
                            module_error(pos, format!("{first} requires a local path dependency"))
                                .in_file(&self.modules[id].source)
                        })?;
                manifest.dir.join(relative)
            } else {
                continue;
            };
            if self.cfg.resident {
                return Err(Diagnostic::compiler("external imports require a local check"));
            }
            let (entry, package) = if self.workspace.map_or_else(|| location.is_dir(), |w| w.is_dir(&location)) {
                let package = self.packages.package(&location, self.workspace)?;
                if let Some(expected) = expected_package {
                    let actual = package
                        .table
                        .get("package")
                        .and_then(|v| v.get("name"))
                        .and_then(|v| v.as_str());
                    if actual.map(|name| name.replace('-', "_")) != Some(expected.replace('-', "_"))
                    {
                        return Err(Diagnostic::new(
                            "PackageError",
                            pos,
                            format!("expected package {expected}, found {actual:?}"),
                        )
                        .in_file(&self.modules[id].source));
                    }
                }
                if let Some(proof) = package.table.get("proof")
                    && proof.get("modules").is_some()
                {
                    let modules = proof
                        .get("modules")
                        .and_then(toml::Value::as_table)
                        .ok_or_else(|| {
                            error(format!("{}: expected [proof.modules]", location.display()))
                        })?;
                    let files = modules
                        .iter()
                        .map(|(name, file)| {
                            let file = file
                                .as_str()
                                .ok_or_else(|| error(format!("expected .airp or .airpi path for {name}")))?;
                            Ok((name.clone(), location.join(file)))
                        })
                        .collect::<Result<Vec<_>, Diagnostic>>()?;
                    self.link_proof_library(id, first, pos, &location, proof::Import::Files(files))?;
                    continue;
                }
                (package.library(), package)
            } else if location.extension().is_some_and(|s| s == "lean") {
                self.link_proof_library(id, first, pos, &location, proof::Import::Lean(None))?;
                continue;
            } else if location
                .extension()
                .is_some_and(|ext| ext == "airp" || ext == "airpi")
            {
                self.link_proof_library(
                    id,
                    first,
                    pos,
                    &location,
                    proof::Import::Files(vec![(String::new(), location.clone())]),
                )?;
                continue;
            } else if own_library {
                (location, Rc::new(manifest.clone()))
            } else {
                (location, Rc::default())
            };
            if let Some(w) = self.workspace {
                w.is_file(&entry);
            }
            let key = self.workspace.map_or_else(|| fs::canonicalize(&entry), |w| w.identity(&entry)).map_err(|e| {
                module_error(pos, format!("{}: {e}", entry.display()))
                    .in_file(&self.modules[id].source)
            })?;
            let target = if let Some(&known) = self.libraries.get(&key) {
                known
            } else {
                let target = self.load(
                    Place {
                        path: &entry,
                        source_root: &package.dir,
                        child_dir: entry.parent().unwrap_or(Path::new(".")),
                        manifest: &package,
                        parent: None,
                        owned: false,
                        origin: Origin::File,
                    },
                    None,
                    first.into(),
                )?;
                self.libraries.insert(key, target);
                target
            };
            if self.modules[id]
                .libraries
                .insert(first.into(), Item::Module(target))
                .is_some_and(|prev| prev != Item::Module(target))
            {
                return Err(
                    module_error(pos, format!("conflicting sources for {first}"))
                        .in_file(&self.modules[id].source),
                );
            }
        }
        Ok(())
    }

    pub(crate) fn direct(&self, id: usize, name: &str) -> Option<(Item, bool)> {
        let module = &self.modules[id];
        module
            .items
            .get(name)
            .copied()
            .or_else(|| module.exports.get(name).map(|&item| (item, true)))
            .or_else(|| {
                if id == 0 {
                    self.rust.local_item(name).map(|item| (item, true))
                } else {
                    None
                }
            })
    }

    pub fn declared(&self, id: usize, name: &str) -> bool {
        self.direct(id, name).is_some()
            || self.modules[id]
                .file
                .imports
                .iter()
                .any(|i| i.alias == name)
    }

    fn path(&self, from: usize, path: &[&str], public_only: bool) -> Result<Item, String> {
        self.resolve_path(from, path, public_only, &mut HashSet::new())
    }

    /// Language syntax resolves these items from the actual standard library,
    /// independently of imports or shadowing in the caller.
    pub fn std_item(&self, path: &[&str], pos: Position) -> Result<Item, Diagnostic> {
        let root = self
            .standard
            .ok_or_else(|| module_error(pos, "standard library unavailable"))?;
        self.path(root, path, false)
            .map_err(|why| module_error(pos, why))
    }

    fn resolve_path(
        &self,
        from: usize,
        path: &[&str],
        public_only: bool,
        aliases: &mut HashSet<String>,
    ) -> Result<Item, String> {
        let mut module = from;
        let mut segments = path.iter().copied();
        let first = segments.next().ok_or("empty module path")?;
        if public_only && self.direct(from, first).is_some_and(|(_, public)| !public) {
            return Err(format!(
                "private item {first} in {}",
                self.modules[from].name
            ));
        }
        let mut item = match first {
            "self" => Item::Module(from),
            "super" => Item::Module(self.modules[from].parent.ok_or("super at module root")?),
            "crate" => {
                while let Some(p) = self.modules[module].parent {
                    module = p;
                }
                Item::Module(module)
            }
            name if public_only && name == self.modules[0].name => Item::Module(0),
            _ => {
                if let Some((item, _)) = self.direct(from, first) {
                    item
                } else if let Some(&item) = self.modules[from].libraries.get(first) {
                    item
                } else if !public_only
                    && let Some(import) = self.modules[from]
                        .file
                        .imports
                        .iter()
                        .find(|i| i.alias == first && i.path.first() != Some(&first))
                {
                    if !aliases.insert(first.to_owned()) {
                        return Err(format!("cyclic import alias {first}"));
                    }
                    self.resolve_path(from, &import.path, false, aliases)?
                } else if first == "std"
                    && let Some(std) = self.standard
                {
                    Item::Module(std)
                } else if let Some(item) = self.prelude_item(first) {
                    item
                } else {
                    return Err(format!("unknown module or item {first}"));
                }
            }
        };
        for name in segments {
            if let Item::ProofImport(parent) = item {
                item = self.proof_libraries.child(parent, name, path)?;
                continue;
            }
            if let Item::Type(NativeType::Arena(id)) = item
                && name == "new"
            {
                item = Item::ArenaNew(id);
                continue;
            }
            if let Some(dep) = self.rust.module(item) {
                item = self.rust.item(dep, name)?.ok_or_else(|| {
                    format!("unknown public Rust item {name} in {}", path.join("::"))
                })?;
                continue;
            }
            if item == Item::Type(NativeType::Boxed) && name == "new" {
                let std = self.standard.ok_or("std::boxed is unavailable")?;
                item = self.path(std, &["std", "boxed", "new"], true)?;
                continue;
            }
            if let Some(member) = self.associated_item(from, item, name, public_only)? {
                item = member;
                continue;
            }
            // Path is a normalizing constructor. Only this std.python export
            // shares the pathlib factories, including through import aliases.
            if let Item::Function(owner, _) = item
                && bundled::PATH_FACTORIES.contains(&name)
                && self.is_standard(owner)
                && self.std_item(&["python", "pathlib", "Path"], Position::START).ok() == Some(item)
            {
                item = self.path(owner, &[name], true)?;
                continue;
            }
            if item == Item::Type(NativeType::Vector) && name == "push" {
                let std = self.standard.ok_or("std::vec is unavailable")?;
                item = self.path(std, &["std", "vec", "VecExt", "push"], true)?;
                continue;
            }
            if let Item::Struct(owner, index) = item
                && let Some(std) = self.standard
                && let Some(module) = match self.modules[owner].file.structs[index].name {
                    "Path" => Some("path"),
                    "Command" => Some("process"),
                    _ => None,
                }
                && self.modules[std].child(module) == Some(owner)
                && name == "new"
            {
                item = self.path(owner, &["new"], true)?;
                continue;
            }
            if let Item::Trait(id) = item {
                let index = self
                    .trait_decl(id)
                    .methods
                    .iter()
                    .position(|m| m.function.name == name)
                    .ok_or_else(|| {
                        format!("unknown method {name} in {}", self.trait_decl(id).name)
                    })?;
                item = Item::TraitMethod(id, index);
                continue;
            }
            let Item::Module(owner) = item else {
                return Err(format!("{name} follows a non-module item in a module path"));
            };
            let (target, public) = self.direct(owner, name).ok_or_else(|| {
                let module = &self.modules[owner];
                #[cfg(feature = "ts")]
                if self.standard == Some(owner) && name == "js" && !self.cfg.is_ts() {
                    return "std::js requires the TypeScript backend (try --backend=bun)".into();
                }
                #[cfg(not(feature = "ts"))]
                if self.standard == Some(owner) && name == "js" {
                    return "std::js requires a compiler built with the ts feature".into();
                }
                if let Some((_, condition)) = module
                    .file
                    .disabled_exports
                    .iter()
                    .find(|(item, _)| *item == name)
                {
                    return format!("{name} in {} is disabled by #[{condition}]", module.name);
                }
                format!("unknown item {name} in {}", module.name)
            })?;
            let inside =
                std::iter::successors(Some(from), |&i| self.modules[i].parent).any(|i| i == owner);
            if (public_only || !inside) && !public {
                return Err(format!(
                    "private item {name} in {}",
                    self.modules[owner].name
                ));
            }
            item = target;
        }
        #[cfg(feature = "compiler")]
        if let Some(path) = self.rust.core_variant(item) && let Some(std) = self.standard {
            return self.path(std, path, false);
        }
        Ok(item)
    }

    fn validate_imports(&self, id: usize) -> Result<(), Diagnostic> {
        let module = &self.modules[id];
        let mut imported = HashMap::new();
        for statement in &module.file.script.statements {
            if let Some((name, pos)) = statement.binding
                && self.declared(id, name)
            {
                return Err(
                    module_error(pos, format!("conflicting name {name}")).in_file(&module.source)
                );
            }
        }
        for import in module.file.imports.iter().filter(|i| !i.public) {
            let path = import.path.strip_suffix(&["*"]).unwrap_or(&import.path);
            let item = self
                .path(id, path, false)
                .map_err(|e| module_error(import.pos, e).in_file(&module.source))?;
            let proof_module = matches!(item, Item::ProofImport(i) if self.proof_libraries.namespace(i));
            if import.alias == "*" {
                if !proof_module && !matches!(item, Item::Module(_) | Item::Enum(..) | Item::Predicate(..))
                    && self.rust.module(item).is_none()
                {
                    return Err(module_error(
                        import.pos,
                        format!("expected a module or enum in {}", path.join("::")),
                    )
                    .in_file(&module.source));
                }
                continue;
            }
            if import.module_only
                && !proof_module
                && !matches!(item, Item::Module(_))
                && self.rust.module(item).is_none()
            {
                return Err(module_error(import.pos, "library() expects a module path")
                    .in_file(&module.source));
            }
            if imported
                .insert(import.alias, item)
                .is_some_and(|other| other != item)
                || self
                    .direct(id, import.alias)
                    .is_some_and(|(other, _)| other != item)
            {
                return Err(
                    module_error(import.pos, format!("conflicting name {}", import.alias))
                        .in_file(&module.source),
                );
            }
        }
        Ok(())
    }

    pub fn resolve_item(
        &self,
        id: usize,
        name: &str,
        pos: Position,
        doc_imports: Option<&[parser::Import<'a>]>,
    ) -> Result<Option<Item>, Diagnostic> {
        let module = &self.modules[id];
        let parts: Vec<_> = name.split("::").collect();
        let first = parts[0];
        let public_only = doc_imports.is_some();
        let imports = doc_imports.unwrap_or(&module.file.imports);
        let item = if let Some(import) = imports.iter().find(|i| !i.public && i.alias == first) {
            let path: Vec<_> = import.path.iter().chain(&parts[1..]).copied().collect();
            self.path(id, &path, public_only)
        } else if (public_only && first == self.modules[0].name)
            || self.direct(id, first).is_some()
            || module.libraries.contains_key(first)
            || first == "std"
            || matches!(first, "self" | "super" | "crate")
        {
            self.path(id, &parts, public_only)
        } else if crate::check::builtin(name).is_some() {
            return Ok(None);
        } else {
            let mut found = None;
            for import in imports.iter().filter(|i| i.alias == "*") {
                let prefix = &import.path[..import.path.len() - 1];
                let path: Vec<_> = prefix.iter().chain(&parts).copied().collect();
                if let Ok(candidate) = self.path(id, &path, public_only) {
                    if found.is_some_and(|prior| prior != candidate) {
                        return Err(module_error(
                            pos,
                            format!("ambiguous imported name {first}"),
                        ));
                    }
                    found = Some(candidate);
                }
            }
            match found {
                Some(item) => Ok(item),
                None if parts.len() > 1 => match self
                    .prelude()
                    .filter(|_| self.prelude_item(first).is_some())
                {
                    Some(prelude) => self.path(prelude, &parts, true),
                    None => Err(format!("unknown module {first}")),
                },
                None => return Ok(self.prelude_item(name)),
            }
        }
        .map_err(|why| module_error(pos, why))?;
        #[cfg(feature = "compiler")]
        if id == 0 && self.cfg.preview.active {
            let f = &module.file;
            let name = match item {
                Item::Constant(0,i) => Some(f.constants[i].name),
                Item::Relation(0,i) => Some(f.relations[i].0.name),
                Item::Predicate(0,i) => Some(f.predicates[i].name),
                Item::TypeAlias(0,i) => Some(f.type_aliases[i].name),
                Item::Struct(0,i) => Some(f.structs[i].name),
                Item::Enum(0,i) => Some(f.enums[i].name),
                _ => None,
            };
            if let Some(name) = name { self.cfg.preview.record(pos, name); }
        }
        Ok(Some(item))
    }

    fn package(&self, mut module: usize) -> usize {
        while let Some(parent) = self.modules[module].parent {
            module = parent;
        }
        module
    }

    pub(crate) fn is_std_enum(&self, owner: usize, index: usize, kind: &str) -> bool {
        let module = match kind {
            "Nat" => "nat",
            "List" => "list",
            "Option" => "option",
            _ => return false,
        };
        self.is_standard(owner)
            && self.std_item(&[module, kind], Position::START).ok() == Some(Item::Enum(owner, index))
    }

    pub(crate) fn nat_shadowed(&self, owner: usize, pos: Position) -> Result<bool, Diagnostic> {
        Ok(match self.resolve_item(owner, "Nat", pos, None)? {
            Some(Item::Enum(m, i)) => !self.is_std_enum(m, i, "Nat"),
            Some(_) => true,
            None => false,
        })
    }

    // Keep the defining library name across import aliases. A standalone
    // script has a filesystem path as its root name, not a logical namespace.
    pub(crate) fn proof_name(&self, mut owner: usize, item: &str) -> String {
        if matches!(item, "Nat" | "List")
            && self.is_standard(owner)
            && let Some((Item::Enum(m, i), _)) = self.direct(owner, item)
            && self.is_std_enum(m, i, item)
        {
            return item.into();
        }
        let mut path = vec![item];
        while let Some(parent) = self.modules[owner].parent {
            path.push(self.modules[owner].name.rsplit('.').next().unwrap());
            owner = parent;
        }
        let root = &self.modules[owner];
        if owner != 0 || root.package_name.as_ref() == Some(&root.name) {
            path.push(root.package_name.as_ref().unwrap_or(&root.name));
        }
        path.reverse();
        path.join(".")
    }

    pub(crate) fn imported_math(&self, module: usize) -> bool {
        !self.modules[module].owned
            && self.modules[self.package(module)].package_name.as_deref() == Some("airr_math")
    }

    pub(crate) fn check_math_on_demand(&self, module: usize) -> bool {
        #[cfg(feature = "compiler")]
        let isolated = self.cfg.preview.conditional && self.cfg.preview.used_proofs;
        #[cfg(not(feature = "compiler"))]
        let isolated = false;
        (self.cfg.single_file || isolated) && self.imported_math(module)
    }

    pub(crate) fn is_standard(&self, module: usize) -> bool {
        self.standard == Some(self.package(module))
    }

    fn prelude(&self) -> Option<usize> {
        self.modules[self.standard?].child("prelude")
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn prelude_names(&self) -> impl Iterator<Item = &str> {
        self.prelude()
            .into_iter()
            .flat_map(|id| self.modules[id].exports.keys().copied())
    }

    fn wildcard_modules(&self, from: usize) -> impl Iterator<Item = &Module<'a>> {
        self.modules[from]
            .file
            .imports
            .iter()
            .filter_map(move |import| {
                let prefix = import.path.strip_suffix(&["*"])?;
                let Item::Module(id) = self.path(from, prefix, false).ok()? else {
                    return None;
                };
                Some(&self.modules[id])
            })
    }

    /// Enumerate checked AirR imports, including feature-gated re-exports.
    /// Resolve candidates again so ambiguous glob imports stay out of completion.
    #[cfg(feature = "compiler")]
    pub(crate) fn wildcard_names(&self, from: usize) -> impl Iterator<Item = &str> {
        self.wildcard_modules(from)
            .flat_map(|module| {
                let file = &module.file;
                module
                    .exports
                    .keys()
                    .copied()
                    .chain(file.functions.iter().filter(|f| f.public).map(|f| f.name))
                    .chain(file.lemmas.iter().filter(|f| f.public).map(|f| f.name))
                    .chain(
                        file.relations
                            .iter()
                            .filter(|(f, _)| f.public)
                            .map(|(f, _)| f.name),
                    )
                    .chain(file.constants.iter().filter(|c| c.public).map(|c| c.name))
                    .chain(file.structs.iter().filter(|s| s.public).map(|s| s.name))
                    .chain(file.enums.iter().filter(|e| e.public).map(|e| e.name))
                    .chain(file.traits.iter().filter(|t| t.public).map(|t| t.name))
                    .chain(
                        file.type_aliases
                            .iter()
                            .filter(|a| a.public)
                            .map(|a| a.name),
                    )
            })
            .filter(move |name| {
                matches!(
                    self.resolve_item(from, name, Position::START, None),
                    Ok(Some(_))
                )
            })
    }

    fn prelude_item(&self, name: &str) -> Option<Item> {
        let (item, public) = self.direct(self.prelude()?, name)?;
        (public && !matches!(item, Item::Module(_))).then_some(item)
    }

    pub fn expression_template(
        &self,
        id: usize,
        name: &str,
        pos: Position,
        imports: Option<&[parser::Import<'a>]>,
        repeat: bool,
    ) -> Result<(usize, &parser::Template<'a>), Diagnostic> {
        let resolved = self.resolve_item(id, name, pos, imports)?;
        if matches!(resolved, Some(Item::RustDeclaration(_))) {
            return Err(Diagnostic::new("AbiError",pos,format!("the token syntax of the imported Rust macro {name}! requires unsafe rust or a Rust adapter")));
        }
        // The standard prelude also exports its expression macros at std::.
        // A module such as std::vec can share the macro's spelling.
        let found = match resolved {
            Some(item @ Item::Template(..)) => Some(item),
            _ => self.prelude_item(name.strip_prefix("std::").unwrap_or(name)),
        };
        let Some(Item::Template(owner, first)) = found else {
            return Err(Diagnostic::new(
                "NameError",
                pos,
                format!("unknown expression macro {name}!"),
            ));
        };
        let templates = &self.modules[owner].file.templates;
        let declared_name = templates[first].name;
        templates
            .iter()
            .find(|t| t.name == declared_name && t.repeat == repeat)
            .map(|t| (owner, t))
            .ok_or_else(|| {
                Diagnostic::new(
                    "ArgumentError",
                    pos,
                    format!("{name}! has no matching expression template"),
                )
            })
    }

    pub fn validate_doc_imports(
        &self,
        id: usize,
        imports: &[parser::Import<'a>],
    ) -> Result<(), Diagnostic> {
        let mut aliases = HashMap::new();
        for import in imports {
            let path = import.path.strip_suffix(&["*"]).unwrap_or(&import.path);
            let item = self
                .path(id, path, true)
                .map_err(|why| module_error(import.pos, why))?;
            if import.alias == "*"
                && !matches!(item, Item::Module(_))
                && self.rust.module(item).is_none()
            {
                return Err(module_error(
                    import.pos,
                    "expected a module in wildcard import",
                ));
            }
            if import.alias != "*"
                && aliases
                    .insert(import.alias, item)
                    .is_some_and(|prior| prior != item)
            {
                return Err(module_error(
                    import.pos,
                    format!("conflicting name {}", import.alias),
                ));
            }
        }
        Ok(())
    }
}
