use crate::{Config, Rejected, SessionLost};
use crate::{
    deps::Dependencies,
    toolchain::{Toolchain, checked},
    worker::Worker,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use tempfile::TempDir;

static NEXT: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Debug)]
pub struct Declaration {
    pub name: String,
    pub mutable: bool,
    /// Use a concrete, accessible Rust type for custom bindings.
    pub rust_type: Option<String>,
}

/// A submission made by a frontend for a particular revision of a Session.
/// The source is trusted Rust. All names here are Rust identifiers.
pub struct PreparedCell {
    revision: (u64, u64),
    output_locals: BTreeMap<usize, String>,
    /// Opt in only for generated code whose meaning depends entirely on its
    /// source and the pinned session libraries (no include! or user macros).
    pub reusable: bool,
    /// Runtime scalar inputs for generated code, in __repl_store.parameters.
    pub parameters: Vec<u64>,
    pub imports: Vec<String>,
    /// Crate-level helpers for this submission only.
    pub preamble: String,
    pub items: String,
    pub statements: String,
    pub expression: Option<String>,
    pub outputs: Vec<Declaration>,
    /// Restrict restoration to these names. None restores all live bindings.
    pub inputs: Option<BTreeSet<String>>,
    /// Owned inputs the frontend has proved to be unconditionally consumed.
    pub consumed: BTreeSet<String>,
    /// Generated code uses a snapshot of these inputs. Discard the original
    /// only when the cell commits, restoring it on an early error.
    pub consumed_on_success: BTreeSet<String>,
    pub(crate) exports: Vec<String>,
    pub(crate) move_candidates: BTreeSet<String>,
}

impl PreparedCell {
    /// Save a generated local under a user-selected name. Keep the destination
    /// slot separate from the Rust source so one compiled cell can produce a
    /// fresh value on each submission.
    pub fn bind_output(&mut self, local: &str, declaration: Declaration) {
        self.output_locals.insert(self.outputs.len(), local.into());
        self.outputs.push(declaration);
    }
}

#[derive(Debug, Default)]
pub struct Report {
    /// Combined text retained for terminal and existing embedded callers.
    pub output: String,
    pub stdout: String,
    pub stderr: String,
    pub result: Option<String>,
    pub html: Option<String>,
    /// Private cell metadata for the frontend. Never printed or sent to clients.
    pub metadata: String,
    /// An error propagated with ? after the code began running.
    pub error: Option<String>,
    pub moved: Vec<String>,
    pub version: u64,
}

impl Report {
    /// Initialization results are output, never the trailing expression of the user's cell.
    pub fn prepend(&mut self, mut init: Report) {
        self.output.insert_str(0, &init.output);
        if let Some(value) = init.result {
            init.stdout.push_str(&value);
            init.stdout.push('\n');
        }
        self.stdout.insert_str(0, &init.stdout);
        self.stderr.insert_str(0, &init.stderr);
    }
}

#[derive(Clone)]
struct Binding {
    slot: u64,
    ty: String,
    mutable: bool,
}

pub struct Session {
    worker: Option<Worker>,
    dir: TempDir,
    tc: Toolchain,
    deps: Dependencies,
    pending: Option<Config>,
    revision: (u64, u64),
    attempt: u64,
    next_slot: u64,
    bindings: BTreeMap<String, Binding>,
    moved_names: BTreeSet<String>,
    imports: Vec<String>,
    libraries: Vec<String>,
    compiled: BTreeMap<String, u64>,
}

struct Source {
    rust: String,
    restores: Range<usize>,
    saves: BTreeMap<usize, (String, u64)>,
}

#[derive(Default)]
struct Repairs {
    moved: BTreeSet<u64>,
    paths: BTreeMap<String, String>,
}

impl Source {
    fn save(&mut self, slot: u64, name: &str, ty: Option<&str>, parameter: Option<(usize, usize)>) {
        self.rust.push_str("__repl_store.put");
        if let Some(ty) = ty {
            self.rust.push_str(&format!("::<{ty}>"));
        }
        if let Some((index, offset)) = parameter {
            self.rust
                .push_str(&format!("(__repl_store.parameters[{index}] + {offset}, "));
        } else {
            self.rust.push_str(&format!("({slot}, "));
        }
        self.saves.insert(self.rust.len(), (name.into(), slot));
        self.rust.push_str(name);
        self.rust.push_str(");\n");
    }

    // type_name can expose private module paths. Only consider rustc's
    // re-export suggestion inside the generated input bindings. The worker
    // still checks each candidate's TypeId before extracting any value.
    fn public_path(&self, diag: &Value, path: &Path) -> Option<(String, String)> {
        let span = diag["children"]
            .as_array()?
            .iter()
            .filter_map(|child| child["spans"].as_array())
            .flatten()
            .find(|s| {
                s["suggested_replacement"].is_string() && s["file_name"].as_str() == path.to_str()
            })?;
        let from = span["byte_start"].as_u64()? as usize;
        let to = span["byte_end"].as_u64()? as usize;
        if !self.restores.contains(&from) || to > self.restores.end {
            return None;
        }
        let before = self.rust.get(from..to)?;
        let after = span["suggested_replacement"].as_str()?;
        syn::parse_str::<syn::Path>(before).ok()?;
        syn::parse_str::<syn::Path>(after).ok()?;
        Some((before.into(), after.into()))
    }

    fn emit(
        &self,
        mut cmd: Command,
        path: &Path,
        cell: &PreparedCell,
        moved_names: &BTreeSet<String>,
        fix_paths: bool,
    ) -> Result<Option<Repairs>> {
        fs::write(path, &self.rust)?;
        let result = cmd.arg("--error-format=json").arg(path).output()?;
        if result.status.success() {
            return Ok(None);
        }
        let mut repairs = Repairs::default();
        let mut errors = String::new();
        for line in result.stderr.split(|b| *b == b'\n') {
            if line.is_empty() {
                continue;
            }
            let Ok(diag) = serde_json::from_slice::<Value>(line) else {
                errors.push_str(&String::from_utf8_lossy(line));
                continue;
            };
            if diag["level"] != "error" {
                continue;
            }
            // Rust decides Copy vs move. Only omit a save if rustc rejected
            // that exact generated line and the frontend saw a direct move.
            if diag["code"]["code"] == "E0382"
                && let Some(span) = diag["spans"]
                    .as_array()
                    .and_then(|s| s.iter().find(|x| x["is_primary"] == true))
                && span["file_name"].as_str() == path.to_str()
                && let Some(offset) = span["byte_start"].as_u64()
                && let Some((name, id)) = self.saves.get(&(offset as usize))
                && cell.move_candidates.contains(name)
            {
                repairs.moved.insert(*id);
                continue;
            }
            if fix_paths
                && diag["code"]["code"] == "E0603"
                && let Some((from, to)) = self.public_path(&diag, path)
            {
                repairs.paths.insert(from, to);
                continue;
            }
            if diag["code"]["code"] == "E0425"
                && let Some(message) = diag["message"].as_str()
                && let Some(name) = message.split('`').nth(1)
                && moved_names.contains(name)
            {
                errors.push_str(&format!(
                    "use of moved value `{name}` from a previous input\n"
                ));
            }
            if !diag["message"]
                .as_str()
                .unwrap_or("")
                .starts_with("aborting due")
            {
                errors.push_str(diag["rendered"].as_str().unwrap_or("rustc failed"));
            }
        }
        if !errors.is_empty() {
            bail!("{}", errors.trim_end());
        }
        ensure!(
            !repairs.moved.is_empty() || !repairs.paths.is_empty(),
            "rustc failed ({})",
            result.status
        );
        Ok(Some(repairs))
    }
}

impl Session {
    /// Open a session without reading any startup files.
    pub fn open(config: Config) -> Result<Self> {
        let tc = Toolchain::select(&config)?;
        Self::start(tc, &config, config.dependencies.clone())
    }

    /// Reserve a fixed set of private Rust dependencies for a frontend.
    /// Only requested names are built by activate_packages.
    pub fn open_with_packages(config: Config, packages: toml::Table) -> Result<Self> {
        let pending = (!packages.is_empty()).then_some(Config {
            dependencies: packages,
            offline: config.offline,
            locked: config.locked,
            ..Default::default()
        });
        let mut session = Self::open(config)?;
        session.pending = pending;
        Ok(session)
    }

    /// Return the Rust namespace for this group and the pinned snapshot
    /// directory identifying the toolchain and exact Cargo artifacts.
    pub fn activate_packages(&mut self, names: &[String]) -> Result<(String, PathBuf)> {
        self.tc.verify()?;
        ensure!(!names.is_empty(), "expected at least one package");
        let config = self.pending.as_mut().context("no pending packages")?;
        let mut packages = toml::Table::new();
        for name in names {
            let spec = config
                .dependencies
                .get(name)
                .with_context(|| format!("unknown or already active package {name}"))?;
            packages.insert(name.clone(), spec.clone());
        }
        let snapshot = self
            .deps
            .activate(&self.tc, config, packages, self.dir.path())?;
        for name in names {
            config.dependencies.remove(name);
        }
        self.compiled.clear();
        Ok(snapshot)
    }

    pub(crate) fn start(tc: Toolchain, config: &Config, dependencies: toml::Table) -> Result<Self> {
        tc.verify()?;
        let deps = Dependencies::prepare(&tc, config, dependencies)?;
        tc.build_runtime()?;
        let dir = tempfile::tempdir()?;
        let worker = Worker::start(&tc, &deps, dir.path())?;
        Ok(Self {
            worker: Some(worker),
            dir,
            tc,
            deps,
            pending: None,
            compiled: BTreeMap::new(),
            revision: (NEXT.fetch_add(1, Ordering::Relaxed), 0),
            attempt: 0,
            next_slot: 1,
            bindings: BTreeMap::new(),
            moved_names: BTreeSet::new(),
            imports: vec![],
            libraries: vec![],
        })
    }

    pub fn toolchain(&self) -> &str {
        &self.tc.version
    }

    pub fn profile(&self) -> crate::Profile {
        self.tc.profile
    }

    /// Compile the public functions in a trusted, self-contained Rust source
    /// file. Only the toolchain and pinned Cargo dependencies are shared with
    /// this session. Modules never see its cells, variables or startup code.
    pub fn compile(&self, source: &str) -> Result<crate::Module> {
        self.compile_with_limits(source, crate::CallLimits::default())
    }

    /// As in [Self::compile], with limits for the module's execution process.
    pub fn compile_with_limits(
        &self,
        source: &str,
        limits: crate::CallLimits,
    ) -> Result<crate::Module> {
        crate::Module::build(&self.tc, &self.deps, source, limits)
    }

    pub fn version(&self) -> u64 {
        self.revision.1
    }

    /// (reused, newly built) Cargo artifacts, excluding the root package.
    pub fn dependency_counts(&self) -> (usize, usize) {
        (self.deps.reused, self.deps.built)
    }

    /// Direct package sources and features for a frontend's signature checker.
    pub fn resolved_dependencies(&self) -> &toml::Table {
        &self.deps.resolved
    }

    pub fn reset(&mut self) -> Result<()> {
        self.tc.verify()?;
        let dir = tempfile::tempdir()?;
        self.worker = Some(Worker::start(&self.tc, &self.deps, dir.path())?);
        self.dir = dir;
        self.bindings.clear();
        self.moved_names.clear();
        self.libraries.clear();
        self.compiled.clear();
        self.imports.clear();
        self.revision = (NEXT.fetch_add(1, Ordering::Relaxed), 0);
        self.next_slot = 1;
        Ok(())
    }

    pub fn has_binding(&self, name: &str) -> bool {
        self.bindings.contains_key(name)
    }

    pub fn binding_type(&self, name: &str) -> Option<&str> {
        self.bindings.get(name).map(|b| b.ty.as_str())
    }

    pub fn cell(&self) -> PreparedCell {
        PreparedCell {
            revision: self.revision,
            output_locals: BTreeMap::new(),
            reusable: false,
            parameters: Vec::new(),
            preamble: String::new(),
            imports: vec![],
            items: String::new(),
            statements: String::new(),
            expression: None,
            outputs: vec![],
            inputs: None,
            consumed: BTreeSet::new(),
            consumed_on_success: BTreeSet::new(),
            exports: vec![],
            move_candidates: BTreeSet::new(),
        }
    }

    fn compiler(&self, kind: &str, libraries: &[String]) -> Command {
        let mut cmd = self.tc.cell_compiler();
        self.deps.configure(&mut cmd);
        cmd.arg(format!("--crate-type={kind}"))
            .arg("--out-dir")
            .arg(self.dir.path())
            .arg("-L")
            .arg(format!("dependency={}", self.dir.path().display()));
        for name in libraries {
            let path = self
                .dir
                .path()
                .join(format!("{}{name}", std::env::consts::DLL_PREFIX))
                .with_extension(std::env::consts::DLL_EXTENSION);
            cmd.arg("--extern")
                .arg(format!("{name}={}", path.display()));
        }
        cmd
    }

    fn source(
        &self,
        cell: &PreparedCell,
        header: &str,
        skip: &BTreeSet<u64>,
        bindings: &BTreeMap<String, Binding>,
    ) -> Source {
        let mut rust = format!(
            "{header}\n{}\n#[unsafe(no_mangle)]\npub extern \"C\" fn __repl_eval(__repl_store:&mut ::repl_store::Store)->u32 {{\n",
            cell.preamble
        );
        let start = rust.len();
        for b in bindings.values() {
            rust.push_str(&format!(
                "if !__repl_store.check::<{}>({}) {{ return 1; }}\n",
                b.ty, b.slot
            ));
        }
        for (name, b) in bindings {
            let mode = if b.mutable { "mut " } else { "" };
            rust.push_str(&format!(
                "let {mode}{name}: {} = __repl_store.take({});\n",
                b.ty, b.slot
            ));
        }
        let restores = start..rust.len();
        rust.push_str("let __repl_result = (|| -> ::std::result::Result<(), ::std::boxed::Box<dyn ::std::error::Error>> {\n");
        rust.push_str(&cell.statements);
        rust.push('\n');
        if let Some(expr) = &cell.expression {
            rust.push_str(&format!("__repl_store.display(&({expr}));\n"));
        }
        let mut source = Source {
            rust,
            restores,
            saves: BTreeMap::new(),
        };
        for (offset, d) in cell.outputs.iter().enumerate() {
            let slot = self.next_slot + offset as u64;
            if !skip.contains(&slot) {
                let (local, parameter) = match cell.output_locals.get(&offset) {
                    Some(name) => (name, Some((cell.parameters.len(), offset))),
                    None => (&d.name, None),
                };
                source.save(slot, local, d.rust_type.as_deref(), parameter);
            }
        }
        source
            .rust
            .push_str("::std::result::Result::Ok(())\n})();\n");
        for (name, b) in bindings {
            if !skip.contains(&b.slot) {
                let restore_on_error = cell.consumed_on_success.contains(name);
                if restore_on_error {
                    source.rust.push_str("if __repl_result.is_err() {\n");
                }
                source.save(b.slot, name, None, None);
                if restore_on_error {
                    source.rust.push_str("}\n");
                }
            }
        }
        source.rust.push_str("if let ::std::result::Result::Err(e) = __repl_result { __repl_store.error = ::std::option::Option::Some(::std::format!(\"Error: {e}\")); }\n0\n}\n");
        source
    }

    pub fn submit(&mut self, mut cell: PreparedCell) -> Result<Report> {
        ensure!(
            cell.revision == self.revision,
            "stale cell from a previous session or revision"
        );
        ensure!(
            self.worker.is_some(),
            "session lost, reset before submitting code"
        );
        self.tc.verify()?;
        self.attempt += 1;
        let mut libraries = self.libraries.clone();
        let mut imports = self.imports.clone();
        for import in &cell.imports {
            if !imports.contains(import) {
                imports.push(import.clone());
            }
        }
        let header = |imports: &[String]| {
            format!(
                "extern crate alloc;\n{}{}\n",
                self.deps.prelude(),
                imports.join("\n")
            )
        };
        if !cell.items.trim().is_empty() {
            let name = format!("repl_items_{}", self.attempt);
            let path = self.dir.path().join(format!("{name}.rs"));
            fs::write(&path, format!("{}\n{}", header(&imports), cell.items))?;
            checked(self.compiler("dylib", &libraries).arg(&path))?;
            // Explicit imports let rustc reject duplicate definitions here,
            // instead of leaving later references ambiguous.
            let import = if cell.exports.is_empty() {
                format!("use {name}::*;")
            } else {
                format!("use {name}::{{{}}};", cell.exports.join(", "))
            };
            imports.push(import);
            libraries.push(name);
        }
        let header = header(&imports);
        let path = self.dir.path().join(format!("cell_{}.rs", self.attempt));
        let mut skip = BTreeSet::new();
        for name in &cell.consumed {
            skip.insert(
                self.bindings
                    .get(name)
                    .context("unknown consumed input")?
                    .slot,
            );
        }
        let mut bindings = match &cell.inputs {
            None => self.bindings.clone(),
            Some(names) => {
                ensure!(
                    cell.consumed.is_subset(names),
                    "consumed binding absent from inputs"
                );
                names
                    .iter()
                    .filter_map(|name| self.bindings.get(name).map(|b| (name.clone(), b.clone())))
                    .collect()
            }
        };
        ensure!(
            cell.consumed_on_success
                .iter()
                .all(|name| bindings.contains_key(name) && !cell.consumed.contains(name)),
            "expected a restorable input for conditional consumption"
        );
        let mut fix_paths = true;
        let entry = loop {
            let source = self.source(&cell, &header, &skip, &bindings);
            // The complete generated wrapper includes imports, concrete types,
            // input slots, moves, diagnostic locations and output handling.
            let key = cell.reusable.then(|| crate::toolchain::hash(&source.rust));
            if let Some(id) = key.as_ref().and_then(|k| self.compiled.get(k)) {
                break *id;
            }
            let mut compiler = self.compiler("cdylib", &libraries);
            compiler.arg("--extern").arg(self.tc.store_arg());
            let Some(repairs) =
                source.emit(compiler, &path, &cell, &self.moved_names, fix_paths)?
            else {
                if let Some(key) = key {
                    self.compiled.insert(key, self.attempt);
                }
                break self.attempt;
            };
            skip.extend(repairs.moved);
            for (from, to) in repairs.paths {
                fix_paths = false;
                for b in bindings.values_mut() {
                    b.ty = b.ty.replace(&from, &to);
                }
            }
        };
        crate::console::check_interrupt()?;
        // Generated saves use the final parameter as the output base.
        // Append it after code generation so frontend indices stay fixed.
        if !cell.output_locals.is_empty() {
            cell.parameters.push(self.next_slot);
        }
        let reply = match self
            .worker
            .as_mut()
            .unwrap()
            .execute(entry, &cell.parameters)
        {
            Ok(reply) => reply,
            Err(e) if e.is::<Rejected>() => return Err(e),
            Err(e) => {
                self.worker = None;
                return Err(SessionLost(format!("{e:#}")).into());
            }
        };
        let mut moved = Vec::new();
        self.bindings.append(&mut bindings);
        self.bindings.retain(|name, b| {
            let live = reply.types.contains_key(&b.slot);
            if !live {
                moved.push(name.clone());
            }
            live
        });
        if reply.error.is_none() {
            let output_count = cell.outputs.len() as u64;
            for (offset, decl) in cell.outputs.into_iter().enumerate() {
                let slot = self.next_slot + offset as u64;
                let Some(actual) = reply.types.get(&slot) else {
                    moved.push(decl.name);
                    continue;
                };
                // A type spelling only suggests Rust syntax. The worker checks
                // the concrete TypeId for every input before taking any value.
                let ty = decl.rust_type.unwrap_or_else(|| actual.clone());
                self.bindings.insert(
                    decl.name,
                    Binding {
                        slot,
                        ty,
                        mutable: decl.mutable,
                    },
                );
            }
            self.next_slot += output_count;
            self.imports = imports;
            self.libraries = libraries;
        }
        self.moved_names.extend(moved.iter().cloned());
        self.moved_names
            .retain(|name| !self.bindings.contains_key(name));
        self.revision.1 += 1;
        let mut output = format!("{}{}", reply.output, reply.stderr);
        if let Some(value) = &reply.result {
            output.push_str(value);
            output.push('\n');
        }
        Ok(Report {
            output,
            stdout: reply.output,
            stderr: reply.stderr,
            result: reply.result,
            html: None,
            metadata: reply.metadata,
            error: reply.error,
            moved,
            version: self.revision.1,
        })
    }
}
