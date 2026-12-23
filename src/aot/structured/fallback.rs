//! Track the innermost source site and isolate a function that needs checked IR.
use super::super::host;
use super::*;
use std::cell::Cell;

#[derive(Default)]
pub(super) struct Fallback {
    pub auto: bool,
    helpers: RefCell<BTreeMap<usize, String>>,
    site: Cell<Option<Site>>,
}

#[derive(Clone, Copy)]
pub(super) struct Site {
    module: usize,
    pos: Position,
    caller: Option<Position>,
    reason: &'static str,
}

impl Fallback {
    pub fn count(&self) -> usize {
        self.helpers.borrow().len()
    }

    pub fn reject<T>(&self, project: &Project<'_>, step: &Step, reason: &'static str) -> Option<T> {
        let module = project
            .modules
            .iter()
            .position(|m| m.source == step.source)
            .unwrap_or(0);
        self.site.set(Some(Site {
            module,
            pos: step.pos,
            caller: None,
            reason,
        }));
        None
    }

    pub fn diagnostic(&self, project: &Project<'_>) -> Diagnostic {
        let Some(site) = self.site.get() else {
            return Diagnostic::compiler(
                "Structured lowering cannot represent this program. Use --lower=auto or --lower=checked.",
            );
        };
        let module = &project.modules[site.module];
        let mut message = format!("Structured lowering cannot represent {}", site.reason);
        if let Some(function) = module
            .file
            .functions
            .iter()
            .find(|f| Some(f.pos) == site.caller)
        {
            write!(message, " in `{}`", function.name).unwrap();
        }
        if let Some(line) = module
            .source_text
            .lines()
            .nth(site.pos.line.saturating_sub(1))
        {
            const CONTEXT: usize = 60;
            let start = site.pos.column.saturating_sub(CONTEXT + 1);
            let snippet: String = line.chars().skip(start).take(2 * CONTEXT).collect();
            if !snippet.trim().is_empty() {
                write!(message, " on `{}`", snippet.trim()).unwrap();
            }
        }
        message.push_str(". Use --lower=auto or --lower=checked.");
        Diagnostic::new("CompilerError", site.pos, message).in_file(&module.source)
    }
}

impl Emitter<'_, '_> {
    pub(super) fn mark(&self, pos: Position) {
        self.definitions.fallback.site.set(Some(Site {
            module: self.module,
            pos,
            caller: self.caller.get(),
            reason: "this expression",
        }));
    }

    pub(super) fn site_before(&self) -> Option<Site> {
        self.definitions.fallback.site.get()
    }

    pub(super) fn restore_site(&self, site: Option<Site>) {
        self.definitions.fallback.site.set(site);
    }

    pub(super) fn cached_helper(&self, module: usize, index: usize) -> Option<(String, bool)> {
        if module != 0 {
            return None;
        }
        let helpers = self.definitions.fallback.helpers.borrow();
        Some((helpers.get(&index)?.clone(), true))
    }

    pub(super) fn checked_helper(
        &self,
        module: usize,
        index: usize,
        name: &str,
        inputs: &[Ty],
        output: &Ty,
    ) -> Option<(String, bool)> {
        let fallback = &self.definitions.fallback;
        let f = &self.project.modules[module].file.functions[index];
        if !fallback.auto
            || module != 0
            || f.is_generic()
            || f.is_async
            || f.contract.active()
            || f.return_origins.is_reference()
            || f.parameters.iter().any(|p| p.reference || p.mutable)
        {
            return None;
        }
        // A checked body owns its arguments. The two emitters must agree
        // on their representation, including any Option or Result payloads.
        for ty in inputs.iter().chain([output]) {
            if ty.carries_borrow() || self.rust_type(ty)? != host::rust_type(ty)? {
                return None;
            }
        }
        let program = crate::check::typed_entry(self.project, f.name, inputs).ok()?;
        if program.steps[*program.outputs.first()?].ty != *output {
            return None;
        }
        let mut code = host::helper(&program, name, self.project)?;
        if let Some(site) = fallback.site.get().filter(|s| s.module == module) {
            code.insert_str(
                0,
                &format!("// Checked IR at {}:{}\n", site.pos.line, site.pos.column),
            );
        }
        fallback.helpers.borrow_mut().insert(index, code.clone());
        Some((code, true))
    }
}
