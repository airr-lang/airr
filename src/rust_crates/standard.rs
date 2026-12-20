//! Resolve public Rust paths from the active toolchain's API index. Import
//! aliases retain the same item id. Effect proofs are independent of lookup.
mod catalog;
use super::{RustFunction, effects};
use crate::modules::Item;
use catalog::{Member, Scope};
use std::{
    cell::{OnceCell, RefCell},
    collections::{HashMap, HashSet},
    fs,
    path::{Path, PathBuf},
    rc::Rc,
};

pub(super) struct Library {
    pub root: usize,
    pub first: usize,
    base: PathBuf,
    release: bool,
    dir: OnceCell<Result<PathBuf, String>>,
    scopes: RefCell<HashMap<String, Rc<Scope>>>,
    names: RefCell<Vec<(String, String)>>,
    scope_ids: RefCell<HashMap<String, usize>>,
    children: RefCell<HashMap<(usize, String), Option<Item>>>,
    function_modules: RefCell<HashMap<usize, usize>>,
    functions: RefCell<Vec<(String, Rc<RustFunction>)>>,
    function_ids: RefCell<HashMap<(String, Option<usize>), usize>>,
    checked: RefCell<HashSet<usize>>,
}

impl Library {
    pub fn new(root: usize, first: usize, base: &Path, release: bool) -> Self {
        Self {
            root,
            first,
            base: base.into(),
            release,
            dir: Default::default(),
            scopes: Default::default(),
            names: RefCell::new(vec![("module:std".into(), "std".into())]),
            scope_ids: RefCell::new(HashMap::from([("module:std".into(), root)])),
            children: Default::default(),
            function_modules: Default::default(),
            functions: Default::default(),
            function_ids: Default::default(),
            checked: Default::default(),
        }
    }

    // Resolving a new Rust scope may start rustdoc. A service request
    // that needs it must fall back to the client's toolchain.
    pub(super) fn disable_catalog(&self) {
        let _ = self.dir.set(Err("Rust API lookup requires the local compiler".into()));
    }

    fn scope(&self, key: &str) -> Result<Rc<Scope>, String> {
        if let Some(scope) = self.scopes.borrow().get(key) {
            return Ok(scope.clone());
        }
        let dir = self
            .dir
            .get_or_init(|| catalog::directory(&self.base))
            .as_ref()
            .map_err(Clone::clone)?;
        let scope = match fs::read(catalog::scope_file(dir, key)) {
            Ok(data) => {
                let (stored, s): (String, Scope) =
                    serde_json::from_slice(&data).map_err(|e| e.to_string())?;
                if stored != key {
                    return Err(format!("invalid cached Rust API scope {key}"));
                }
                s
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Scope::default(),
            Err(e) => return Err(e.to_string()),
        };
        let scope = Rc::new(scope);
        self.scopes.borrow_mut().insert(key.into(), scope.clone());
        Ok(scope)
    }

    fn member(
        &self,
        key: &str,
        name: &str,
        seen: &mut HashSet<String>,
    ) -> Result<Option<Member>, String> {
        if !seen.insert(key.into()) {
            return Ok(None);
        }
        let scope = self.scope(key)?;
        let direct = scope.entries.get(name);
        let mut found = direct.cloned().unwrap_or_default();
        for target in &scope.globs {
            let Some(m) = self.member(target, name, seen)? else {
                continue;
            };
            if direct.is_none_or(|d| d.namespace.is_none())
                && let Some(n) = m.namespace
            {
                if found.namespace.as_ref().is_some_and(|prior| prior != &n) {
                    return Err(format!("ambiguous public Rust namespace {name}"));
                }
                found.namespace = Some(n);
            }
            if direct.is_none_or(|d| d.function.is_none())
                && let Some(f) = m.function
            {
                if found.function.as_ref().is_some_and(|prior| prior.0 != f.0) {
                    return Err(format!("ambiguous public Rust function {name}"));
                }
                found.function = Some(f);
            }
            if direct.is_none_or(|d| d.declaration.is_none())
                && let Some(d) = m.declaration
            {
                if found.declaration.as_ref().is_some_and(|prior| prior != &d) {
                    return Err(format!("ambiguous public Rust declaration {name}"));
                }
                found.declaration = Some(d);
            }
        }
        Ok(
            (found.namespace.is_some() || found.function.is_some() || found.declaration.is_some())
                .then_some(found),
        )
    }

    pub fn item(&self, module: usize, name: &str) -> Result<Option<Item>, String> {
        let q = (module, name.to_owned());
        if let Some(item) = self.children.borrow().get(&q) {
            return Ok(*item);
        }
        let (key, parent) = self.names.borrow()[module - self.root].clone();
        let item = if let Some(member) = self.member(&key, name, &mut HashSet::new())? {
            let path = format!("{parent}::{name}");
            let intern = |k: String| {
                *self
                    .scope_ids
                    .borrow_mut()
                    .entry(k.clone())
                    .or_insert_with(|| {
                        let mut names = self.names.borrow_mut();
                        let id = self.root + names.len();
                        names.push((k, path.clone()));
                        id
                    })
            };
            let scope = member.namespace.map(&intern);
            if let Some((origin, signature)) = member.function {
                let id = *self
                    .function_ids
                    .borrow_mut()
                    .entry((origin.clone(), scope))
                    .or_insert_with(|| {
                        let mut functions = self.functions.borrow_mut();
                        let id = self.first + functions.len();
                        functions.push((
                            origin.clone(),
                            Rc::new(RustFunction {
                                thread: super::RustThread::from_origin(&origin),
                                mapping: super::RustMap::from_origin(&origin),
                                callback: None,
                                constant: origin.starts_with("variant:")
                                    || origin.starts_with("constant:")
                                    || origin.starts_with("static:")
                                    || origin.starts_with("assoc_const:"),
                                constructor: false,
                                retain_str_inputs: false,
                                name: path.trim_start_matches("std::").into(),
                                path: format!("::{path}"),
                                display: path,
                                signature,
                                body: None,
                                body_span: None,
                                effects: Default::default(),
                            }),
                        ));
                        id
                    });
                if let Some(s) = scope {
                    self.function_modules.borrow_mut().insert(id, s);
                }
                Some(Item::RustFunction(id))
            } else {
                scope.map(Item::RustCrate).or_else(|| {
                    member
                        .declaration
                        .map(|key| Item::RustDeclaration(intern(key)))
                })
            }
        } else {
            None
        };
        self.children.borrow_mut().insert(q, item);
        Ok(item)
    }

    pub fn nominal<T>(&self, scope: usize, lookup: fn(&str) -> Option<T>) -> Option<T> {
        let names = self.names.borrow();
        let key = &names.get(scope.checked_sub(self.root)?)?.0;
        lookup(key.split_once(':')?.1)
    }

    pub fn module(&self, f: usize) -> Option<usize> {
        self.function_modules.borrow().get(&f).copied()
    }

    pub fn core_variant(&self, id: usize) -> Option<&'static [&'static str]> {
        let functions = self.functions.borrow();
        Some(
            match functions.get(id.checked_sub(self.first)?)?.0.as_str() {
                "variant:core::option::Option::Some" => &["option", "Option", "Some"],
                "variant:core::option::Option::None" => &["option", "Option", "None"],
                "variant:core::result::Result::Ok" => &["result", "Result", "Ok"],
                "variant:core::result::Result::Err" => &["result", "Result", "Err"],
                _ => return None,
            },
        )
    }

    pub fn function(&self, id: usize) -> Rc<RustFunction> {
        let (origin, function) = self.functions.borrow()[id - self.first].clone();
        if function.signature.is_ok() && self.checked.borrow_mut().insert(id) {
            effects::check(&self.base, self.release, &origin, &function);
        }
        function
    }
}
