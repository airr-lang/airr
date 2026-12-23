use super::{Diagnostic, FunctionId, Implementation, Item, Position, Project, TraitId};
use crate::parser::{Function, TraitRef, TypeName};
use crate::value::Ty;
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

// A default body is shared by many impls. Its calls on self must use the
// selected impl's overrides, even after temporary bound instances go away.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct ReadMethod {
    pub definition: FunctionId,
    pub source: Option<(usize, usize)>,
}

pub(crate) struct LawMethods {
    pub receiver: Ty,
    pub source: (usize, usize),
    pub instances: Vec<(usize, usize)>,
    pub item: Option<crate::parser::TypeName>,
    pub definitions: Vec<ReadMethod>,
}

// Resolve operations under the formal receiver type and bounds at the
// declaration site, including when a predicate is expanded in another file.
pub(crate) struct ReadReceiver<'a> {
    owner: usize,
    generics: &'a [&'a str],
    bounds: &'a [(&'a str, TraitRef)],
    ty: &'a TypeName,
}

impl<'a> ReadReceiver<'a> {
    pub(crate) fn proof(owner: usize, f: &'a Function<'_>, ty: &'a TypeName) -> Self {
        Self {
            owner,
            generics: &f.generics,
            bounds: &f.bounds,
            ty,
        }
    }

    pub(crate) fn implementation(owner: usize, imp: &'a crate::parser::TraitImpl<'_>) -> Self {
        Self {
            owner,
            generics: &imp.generics,
            bounds: &imp.bounds,
            ty: &imp.receiver,
        }
    }
}

impl Implementation {
    pub(crate) fn read_method(&self, slot: usize) -> ReadMethod {
        ReadMethod {
            definition: self.methods[slot],
            source: self.source,
        }
    }
}

/// Method calls refer to global indices. Keep each trait's candidates in
/// insertion order, including temporary assumptions and their specializations.
pub(super) struct TraitIndex<T> {
    items: Vec<T>,
    by_trait: HashMap<TraitId, Vec<usize>>,
}

impl<T> Default for TraitIndex<T> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            by_trait: HashMap::new(),
        }
    }
}

impl<T> TraitIndex<T> {
    fn insert(&mut self, id: TraitId, item: T) {
        self.by_trait.entry(id).or_default().push(self.items.len());
        self.items.push(item);
    }

    fn for_trait(&self, id: TraitId) -> impl Iterator<Item = (usize, &T)> {
        self.by_trait
            .get(&id)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .map(|&i| (i, &self.items[i]))
    }
}

impl TraitIndex<Rc<Implementation>> {
    fn push(&mut self, item: Rc<Implementation>) {
        self.insert(item.trait_id, item);
    }

    fn truncate(&mut self, len: usize) {
        while self.items.len() > len {
            let item = self.items.pop().unwrap();
            let index = self.by_trait.get_mut(&item.trait_id).unwrap().pop();
            debug_assert_eq!(index, Some(self.items.len()));
        }
    }
}

/// Variables in an impl head are scoped to that declaration. Compare heads
/// with disjoint variable numbers when checking for overlap.
#[derive(Clone, PartialEq, Eq)]
enum Head {
    Variable(usize),
    Vector(Box<Head>),
    Nominal(String, String, Vec<Head>),
    Concrete(Ty),
}

impl Head {
    fn new(ty: &Ty, offset: usize) -> Self {
        match ty {
            Ty::Infer(i) => Self::Variable(offset + i),
            Ty::Hash(t) => Self::nominal("<builtin>", t.name(), &t.0, offset),
            Ty::Vector(el) => Self::Vector(Box::new(Self::new(&el.ty(), offset))),
            Ty::InferredVector(i) => Self::Vector(Box::new(Self::Variable(offset + i))),
            Ty::Struct(s) => Self::nominal(&s.0.module, &s.0.name, &s.0.arguments, offset),
            Ty::Enum(e) => Self::nominal(&e.0.module, &e.0.name, &e.0.arguments, offset),
            _ => Self::Concrete(ty.clone()),
        }
    }

    fn nominal(module: &str, name: &str, args: &[Ty], offset: usize) -> Self {
        Self::Nominal(
            module.into(),
            name.into(),
            args.iter().map(|t| Self::new(t, offset)).collect(),
        )
    }

    fn resolve<'a>(&'a self, bindings: &'a HashMap<usize, Head>) -> &'a Self {
        let mut t = self;
        while let Self::Variable(i) = t
            && let Some(bound) = bindings.get(i)
        {
            t = bound;
        }
        t
    }

    fn contains(&self, variable: usize, bindings: &HashMap<usize, Head>) -> bool {
        match self.resolve(bindings) {
            Self::Variable(i) => *i == variable,
            Self::Vector(t) => t.contains(variable, bindings),
            Self::Nominal(_, _, args) => args.iter().any(|t| t.contains(variable, bindings)),
            Self::Concrete(_) => false,
        }
    }

    fn unify(&self, other: &Self, bindings: &mut HashMap<usize, Head>) -> bool {
        let a = self.resolve(bindings).clone();
        let b = other.resolve(bindings).clone();
        match (a, b) {
            (Self::Variable(a), Self::Variable(b)) if a == b => true,
            (Self::Variable(i), t) | (t, Self::Variable(i)) => {
                if t.contains(i, bindings) {
                    return false;
                }
                bindings.insert(i, t);
                true
            }
            (Self::Vector(a), Self::Vector(b)) => a.unify(&b, bindings),
            (Self::Nominal(m, n, a), Self::Nominal(m2, n2, b)) => {
                m == m2
                    && n == n2
                    && a.len() == b.len()
                    && a.iter().zip(b).all(|(t, u)| t.unify(&u, bindings))
            }
            (a, b) => a == b,
        }
    }
}

pub(super) struct ImplPattern {
    owner: usize,
    index: usize,
    trait_id: TraitId,
    head: Vec<Ty>,
    symbols: usize,
    required_traits: Vec<(usize, TraitId, Vec<Ty>)>,
}

impl ImplPattern {
    fn arguments_for(
        &self,
        receiver: Option<&Ty>,
        hints: &[Option<Ty>],
        count: usize,
    ) -> Option<Vec<Ty>> {
        let mut variables = vec![None; count];
        if receiver.is_some_and(|ty| !match_type(&self.head[0], ty, &mut variables))
            || !self.head[1..].iter().zip(hints).all(|(p, hint)| {
                hint.as_ref()
                    .is_none_or(|t| match_type(p, t, &mut variables))
            })
        {
            return None;
        }
        variables.into_iter().collect()
    }
}

pub(crate) fn matches_type_hint(hint: &Ty, actual: &Ty) -> bool {
    if hint.has_inference() {
        match_type(hint, actual, &mut [])
    } else {
        hint == actual
    }
}

pub(super) fn overlap(left: &Ty, symbols: usize, right: &Ty) -> bool {
    Head::new(left, 0).unify(&Head::new(right, symbols), &mut HashMap::new())
}

pub(crate) fn match_type(pattern: &Ty, actual: &Ty, bindings: &mut [Option<Ty>]) -> bool {
    match (pattern, actual) {
        // Projections are resolved by the impl bounds after its parameters are inferred.
        (Ty::Infer(i), _) if *i >= bindings.len() => true,
        (Ty::Infer(i), actual) => bindings.get_mut(*i).is_some_and(|slot| {
            if let Some(previous) = slot {
                return previous == actual;
            }
            *slot = Some(actual.clone());
            true
        }),
        (Ty::InferredVector(i), Ty::Vector(el)) => match_type(&Ty::Infer(*i), &el.ty(), bindings),
        (Ty::Vector(a), Ty::Vector(b)) => match_type(&a.ty(), &b.ty(), bindings),
        (Ty::Hash(a), Ty::Hash(b)) => {
            a.0.len() == b.0.len()
                && a.0
                    .iter()
                    .zip(&b.0)
                    .all(|(a, b)| match_type(a, b, bindings))
        }
        (Ty::InferredVector(i), Ty::InferredVector(j)) => {
            match_type(&Ty::Infer(*i), &Ty::Infer(*j), bindings)
        }
        (Ty::Struct(a), Ty::Struct(b))
            if a.0.module == b.0.module
                && a.0.name == b.0.name
                && a.0.arguments.len() == b.0.arguments.len() =>
        {
            a.0.arguments
                .iter()
                .zip(&b.0.arguments)
                .all(|(a, b)| match_type(a, b, bindings))
        }
        (Ty::Enum(a), Ty::Enum(b)) if a.0.module == b.0.module && a.0.name == b.0.name => {
            a.0.arguments
                .iter()
                .zip(&b.0.arguments)
                .all(|(a, b)| match_type(a, b, bindings))
        }
        _ => pattern == actual,
    }
}

impl Project<'_> {
    fn structural_marker(&self, id: TraitId) -> Option<&str> {
        let name = self.trait_decl(id).name;
        let module = match name {
            "PartialEq" | "Eq" => "cmp",
            "Hash" => "hash",
            _ => return None,
        };
        (self.std_item(&[module, name], Position::START).ok() == Some(Item::Trait(id)))
            .then_some(name)
    }

    fn thread_marker(&self, id: TraitId) -> Option<bool> {
        let name = self.trait_decl(id).name;
        (matches!(name, "Send" | "Sync")
            && self.std_item(&["marker", name], Position::START).ok() == Some(Item::Trait(id)))
        .then_some(name == "Sync")
    }

    pub(crate) fn thread_traits(
        &self,
        ty: &Ty,
        seen: &mut HashSet<Ty>,
        shared: bool,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !seen.insert(ty.clone()) {
            return Ok(());
        }
        let fields: Vec<_> = match ty {
            Ty::Closure(c) if !c.0.loans.is_empty() => {
                return Err(Diagnostic::new("BorrowError", pos, "a callback with writable captures cannot be transferred to another thread"));
            }
            Ty::Struct(s) if s.opaque_path().is_some() => {
                let bound = if shared { "Sync" } else { "Send" };
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    format!("cannot verify {bound} for opaque Rust type {ty:?}"),
                ));
            }
            Ty::Struct(s)
                if s.is_mutex_guard() || s.is_cursor_loan()
                    || (!shared && s.is_borrow())
                    || s.rust_path().is_some()
                    || (shared && (s.is_join_handle() || s.is_native_handle() || s.arena_element().is_some()))
                    || s.is_native_join_handle()
                    || s.is_entry()
                    || s.is_thread_scope()
                    || s.is_scoped_handle() =>
            {
                let message = if shared {
                    format!("a shared thread argument requires Sync. {ty:?} cannot be shared")
                } else {
                    format!(
                        "thread.spawn requires Send and an independently owned capture or result. {ty:?} borrows local storage"
                    )
                };
                return Err(Diagnostic::new("BorrowError", pos, message));
            }
            Ty::Struct(s) if s.is_box() => {
                vec![self.expand_box_key(&s.0.arguments[0], pos)?]
            }
            Ty::Struct(s) if let Some(item) = s.arena_element() => {
                vec![self.expand_box_key(item, pos)?]
            }
            Ty::Struct(s) => s.0.fields.iter().map(|f| f.ty.clone()).collect(),
            Ty::Enum(e) => {
                e.0.variants
                    .iter()
                    .flat_map(|v| v.fields.iter().cloned())
                    .collect()
            }
            Ty::Closure(c) => c.0.captures.iter().map(|f| f.ty.clone()).collect(),
            Ty::Hash(t) => t.0.clone(),
            Ty::Vector(el) => vec![el.ty()],
            _ => vec![],
        };
        for field in fields {
            self.thread_traits(&field, seen, shared, pos)?;
        }
        Ok(())
    }

    /// Keep a type parameter's trait evidence when it is projected through a
    /// record, even when two parameters instantiate to the same concrete type.
    pub fn receiver_bounds(
        &self,
        owner: usize,
        ty: &crate::parser::TypeName,
        scope: &HashMap<String, super::ReceiverBounds>,
        pos: Position,
    ) -> Result<super::ReceiverBounds, Diagnostic> {
        use crate::parser::TypeName;
        let mut paths = super::ReceiverBounds::new();
        match ty {
            TypeName::Const(_)
            | TypeName::NatLiteral(_)
            | TypeName::Dyn { .. }
            | TypeName::SourcedRef { .. } => return Ok(paths),
            TypeName::Named(n) => return Ok(scope.get(n).cloned().unwrap_or_default()),
            TypeName::Tuple(arguments) => {
                for (i, ty) in arguments.iter().enumerate() {
                    for (path, bounds) in self.receiver_bounds(owner, ty, scope, pos)? {
                        paths.insert(std::iter::once(i.to_string()).chain(path).collect(), bounds);
                    }
                }
            }
            TypeName::Applied {
                constructor,
                arguments,
            } => {
                let Some(super::Item::Struct(m, i)) =
                    self.type_item(owner, constructor, pos, None)?
                else {
                    return Ok(paths);
                };
                let decl = &self.modules[m].file.structs[i];
                let mut fields = HashMap::new();
                for (p, t) in decl.parameters.iter().zip(arguments) {
                    let bounds = self.receiver_bounds(owner, t, scope, pos)?;
                    if !bounds.is_empty() {
                        fields.insert(p.to_string(), bounds);
                    }
                }
                if !fields.is_empty() {
                    for (field, ty, _) in &decl.fields {
                        for (path, bounds) in self.receiver_bounds(m, ty, &fields, pos)? {
                            let path = std::iter::once(field.to_string()).chain(path).collect();
                            paths.insert(path, bounds);
                        }
                    }
                }
            }
        }
        Ok(paths)
    }

    pub fn declared_methods(&self) -> Vec<(FunctionId, (usize, usize))> {
        let implementations = self.implementations.borrow();
        let mut methods = Vec::new();
        for (index, item) in implementations.items.iter().enumerate() {
            let Some((owner, decl)) = item.source else {
                continue;
            };
            if self.modules[owner].owned
                && self.modules[owner].file.implementations[decl]
                    .generics
                    .is_empty()
            {
                for (slot, &function) in item.methods.iter().enumerate() {
                    if matches!(function, FunctionId::Override(..)) {
                        methods.push((function, (index, slot)));
                    }
                }
            }
        }
        methods
    }

    pub fn instance(&self, index: usize) -> Rc<Implementation> {
        self.implementations.borrow().items[index].clone()
    }

    fn with_assumptions<T>(
        &self,
        assumptions: Vec<Rc<Implementation>>,
        check: impl FnOnce() -> T,
    ) -> T {
        let saved = self.implementations.borrow().items.len();
        for assumption in assumptions {
            self.implementations.borrow_mut().push(assumption);
        }
        let result = check();
        self.implementations.borrow_mut().truncate(saved);
        result
    }

    pub(crate) fn method_receiver(
        &self,
        caller: FunctionId,
        pos: Position,
    ) -> Result<ReadReceiver<'_>, Diagnostic> {
        match caller {
            FunctionId::Inherent(owner, i, _) => {
                let b = &self.modules[owner].file.inherent[i];
                Ok(ReadReceiver {
                    owner,
                    generics: &b.generics,
                    bounds: &b.bounds,
                    ty: &b.receiver,
                })
            }
            FunctionId::Override(m, i, _) => Ok(ReadReceiver::implementation(
                m,
                &self.modules[m].file.implementations[i],
            )),
            _ => Err(Diagnostic::new(
                "VerificationError",
                pos,
                "expected a method on self",
            )),
        }
    }

    pub(crate) fn with_receiver<T>(
        &self,
        scope: &ReadReceiver<'_>,
        pos: Position,
        select: impl FnOnce(Ty) -> Result<T, Diagnostic>,
    ) -> Result<T, Diagnostic> {
        let mut types = scope
            .generics
            .iter()
            .enumerate()
            .map(|(i, n)| (n.to_string(), Ty::Infer(i)))
            .collect();
        let (_, assumptions) =
            self.symbolic_bounds(scope.owner, scope.bounds, &mut types, &[], pos)?;
        let receiver = self.bound_type(scope.owner, scope.ty, &types, None, pos)?;
        self.with_assumptions(assumptions, || select(receiver))
    }

    pub(crate) fn read_method_target(
        &self,
        scope: ReadReceiver<'_>,
        name: &str,
        arity: usize,
        pos: Position,
    ) -> Result<ReadMethod, Diagnostic> {
        let owner = scope.owner;
        let bad = || {
            Diagnostic::new(
                "VerificationError",
                pos,
                format!("expected one visible read-only method {name}"),
            )
        };
        self.with_receiver(&scope, pos, |receiver| {
            if let Some(id) = self.inherent_method(name, &receiver, pos)?
                && self.method_visible(owner, id, false)
            {
                return Ok(ReadMethod {
                    definition: id,
                    source: None,
                });
            }
            let mut selected = None;
            for id in self.visible_traits(owner, None) {
                let decl = self.trait_decl(id);
                let Some(slot) = decl.methods.iter().position(|m| {
                    m.function.name == name
                        && m.function.parameters.len() == arity + 1
                        && m.function.parameters[0].name == "self"
                        && m.function.parameters[0].reference
                }) else {
                    continue;
                };
                for index in self.candidates(id, &receiver, None, pos)? {
                    let method = self.instance(index).read_method(slot);
                    if selected
                        .replace(method)
                        .is_some_and(|prior| prior != method)
                    {
                        return Err(bad());
                    }
                }
            }
            selected.ok_or_else(bad)
        })
    }

    // Resolve parent operations under exactly the bounds of the impl being
    // checked. No temporary specialization can escape into runtime dispatch.
    pub(crate) fn law_methods(
        &self,
        scope: ReadReceiver<'_>,
        root: TraitId,
        required: &[TraitId],
        pos: Position,
    ) -> Result<LawMethods, Diagnostic> {
        self.with_receiver(&scope, pos, |receiver| {
            let mut methods = Vec::new();
            let mut instances = Vec::new();
            let mut item = None;
            let mut source = None;
            for &id in required {
                let candidates = self.candidates(id, &receiver, Some(&[]), pos)?;
                let [index] = candidates.as_slice() else {
                    return Err(Diagnostic::new(
                        "VerificationError",
                        pos,
                        format!(
                            "expected one impl of {} for {}",
                            self.trait_decl(id).name,
                            scope.ty
                        ),
                    ));
                };
                let implementation = self.instance(*index);
                instances.push(implementation.source.ok_or_else(|| {
                    Diagnostic::new("VerificationError", pos, "expected a record trait impl")
                })?);
                if id == root {
                    source = implementation.source;
                }
                if let Some(ty) = implementation.types.get("Self::Item") {
                    // Resolve the parent's associated type in the vocabulary
                    // of the law impl, even if the two impls rename T.
                    let argument = match (&receiver, scope.ty) {
                        (Ty::Struct(s), TypeName::Applied { arguments, .. }) => {
                            s.0.arguments
                                .iter()
                                .zip(arguments)
                                .find_map(|(t, arg)| (t == ty).then_some(arg))
                        }
                        _ => None,
                    };
                    item = Some(match (argument, ty) {
                        (Some(arg), _) => arg.clone(),
                        (_, Ty::I64) => TypeName::Named("i64".into()),
                        (_, Ty::Bool) => TypeName::Named("bool".into()),
                        _ => {
                            return Err(Diagnostic::new(
                                "VerificationError",
                                pos,
                                "expected Item to be a receiver type argument, i64 or bool",
                            ));
                        }
                    });
                }
                methods.extend(
                    (0..implementation.methods.len()).map(|i| implementation.read_method(i)),
                );
            }
            Ok(LawMethods {
                receiver,
                instances,
                source: source.ok_or_else(|| {
                    Diagnostic::new("VerificationError", pos, "expected a record trait impl")
                })?,
                item,
                definitions: methods,
            })
        })
    }

    /// An impl such as `impl<I: Iterator<Item=i64>> Sum for I` is available
    /// only when the caller's declared bounds imply that equality. Prove it
    /// with rigid type parameters before recording the concrete method.
    pub fn add_implied_bounds(
        &self,
        owner: usize,
        generics: &[&str],
        bounds: &[(&str, crate::parser::TraitRef)],
        bindings: &HashMap<String, Ty>,
        selected: &mut HashMap<String, Vec<usize>>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if selected.is_empty() {
            return Ok(());
        }
        if self.blanket_traits.is_empty() {
            return Ok(());
        }
        let mut symbolic = bindings.clone();
        symbolic.retain(|n, _| !generics.contains(&n.split("::").next().unwrap()));
        for &p in generics {
            symbolic.insert(p.into(), Ty::Infer(symbolic.len()));
        }
        let (_, assumptions) = self.symbolic_bounds(owner, bounds, &mut symbolic, &[], pos)?;
        let proven = self.with_assumptions(assumptions, || {
            let mut proven = Vec::new();
            for name in selected.keys() {
                let Some(receiver) = symbolic.get(name) else {
                    continue;
                };
                for &id in &self.blanket_traits {
                    // This is speculative. An unprovable (including cyclic)
                    // blanket is irrelevant to calls that never select it.
                    let Ok(matches) = self.candidates(id, receiver, None, pos) else {
                        continue;
                    };
                    for index in matches {
                        if let Some(source) = self.instance(index).source {
                            proven.push((name.clone(), id, source));
                        }
                    }
                }
            }
            proven
        });
        for (name, id, source) in proven {
            let Some(receiver) = bindings.get(&name) else {
                continue;
            };
            let matches = self.candidates(id, receiver, None, pos)?;
            let evidence = selected.get_mut(&name).unwrap();
            for i in matches {
                if self.instance(i).source == Some(source) && !evidence.contains(&i) {
                    evidence.push(i);
                }
            }
        }
        Ok(())
    }

    pub(super) fn collect_implementations(&mut self) -> Result<(), Diagnostic> {
        let mut obligations = Vec::new();
        for owner in 0..self.modules.len() {
            for (index, decl) in self.modules[owner].file.implementations.iter().enumerate() {
                let pos = decl.pos;
                let id = self.trait_id(owner, &decl.trait_name, pos)?;
                if self.thread_marker(id).is_some() {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "Send and Sync are checked from the type's fields",
                    )
                    .in_file(&self.modules[owner].source));
                }
                let mut types: HashMap<_, _> = decl
                    .generics
                    .iter()
                    .enumerate()
                    .map(|(i, p)| (p.to_string(), Ty::Infer(i)))
                    .collect();
                for &p in &decl.generics {
                    if !std::iter::once(&decl.receiver)
                        .chain(&decl.trait_name.arguments)
                        .any(|t| t.any_name(&|n| n == p))
                    {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("unconstrained impl type parameter {p}"),
                        ));
                    }
                }
                let (next_symbol, assumptions) =
                    self.symbolic_bounds(owner, &decl.bounds, &mut types, &[], pos)?;
                let item = self
                    .implementation(owner, index, types, HashMap::new())
                    .map_err(|e| e.in_file(&self.modules[owner].source))?;
                if let Some(name) = self.structural_marker(id) {
                    if matches!(item.methods.first(), Some(FunctionId::Default(..))) {
                        return Err(Diagnostic::new("TypeError", pos,
                            format!("{name} requires method {}", self.trait_decl(id).methods[0].function.name))
                            .in_file(&self.modules[owner].source));
                    }
                }
                let head: Vec<_> = std::iter::once(&item.receiver)
                    .chain(&item.arguments)
                    .cloned()
                    .collect();
                let required_traits = assumptions
                    .iter()
                    .filter_map(|proof| {
                        let Ty::Infer(variable) = proof.receiver else {
                            return None;
                        };
                        Some((variable, proof.trait_id, proof.arguments.clone()))
                    })
                    .collect();
                if matches!(head[0], Ty::Infer(_)) {
                    self.blanket_traits.insert(item.trait_id);
                }
                let pattern = ImplPattern {
                    owner,
                    index,
                    trait_id: item.trait_id,
                    head,
                    symbols: next_symbol,
                    required_traits,
                };
                self.patterns.insert(pattern.trait_id, pattern);
                let item = Rc::new(item);
                if decl.generics.is_empty() {
                    self.implementations.get_mut().push(item.clone());
                }
                obligations.push((item, assumptions, owner, pos));
            }
        }
        self.check_impl_overlap()?;
        // Check each generic declaration with its own rigid type variables and
        // bounds. Instances derived from these assumptions are local to the proof.
        for (item, assumptions, owner, pos) in obligations {
            let result = self.with_assumptions(assumptions, || {
                if self.structural_marker(item.trait_id) == Some("Eq")
                    && !self.implements_key_trait(&item.receiver, "PartialEq", pos)?
                {
                    return Err(Diagnostic::new("TypeError", pos, "Eq requires PartialEq"));
                }
                if self.trait_decl(item.trait_id).name == "Copy"
                    && self.std_item(&["marker", "Copy"], pos).ok()
                        == Some(Item::Trait(item.trait_id))
                {
                    let Item::Trait(clone) = self.std_item(&["clone", "Clone"], pos)? else {
                        return Err(Diagnostic::compiler("missing Clone"));
                    };
                    if self
                        .candidates(clone, &item.receiver, Some(&[]), pos)?
                        .is_empty()
                    {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("Copy requires {:?} to implement Clone", item.receiver),
                        ));
                    }
                    let fields: Vec<_> = match &item.receiver {
                        // Ref<T> copies a shared view. Its referent and the
                        // runtime's loan metadata are not owned fields.
                        Ty::Struct(s) if s.is_borrow() => vec![],
                        Ty::Struct(s) => s.0.fields.iter().map(|f| &f.ty).collect(),
                        Ty::Enum(e) => e.0.variants.iter().flat_map(|v| &v.fields).collect(),
                        Ty::Bool | Ty::I64 | Ty::Usize | Ty::F64 | Ty::U8 | Ty::Char | Ty::Null | Ty::RustNumber(_) => {
                            vec![]
                        }
                        other => {
                            return Err(Diagnostic::new(
                                "TypeError",
                                pos,
                                format!("{other:?} cannot implement Copy"),
                            ));
                        }
                    };
                    for field in fields {
                        if self
                            .candidates(item.trait_id, field, Some(&[]), pos)?
                            .is_empty()
                        {
                            return Err(Diagnostic::new(
                                "TypeError",
                                pos,
                                format!("Copy requires field type {field:?} to implement Copy"),
                            ));
                        }
                    }
                }
                self.associated_types(&item, "Self", pos)
                    .and_then(|projections| self.check_impl_signatures(&item, projections.types))
            });
            result.map_err(|e| e.in_file(&self.modules[owner].source))?;
        }
        Ok(())
    }

    fn check_impl_overlap(&self) -> Result<(), Diagnostic> {
        for (i, a) in self.patterns.items.iter().enumerate() {
            for (_, b) in self
                .patterns
                .for_trait(a.trait_id)
                .take_while(|&(j, _)| j < i)
            {
                let mut vars = HashMap::new();
                if a.head
                    .iter()
                    .zip(&b.head)
                    .all(|(l, r)| Head::new(l, 0).unify(&Head::new(r, a.symbols), &mut vars))
                    && !self.impossible_bound(a, 0, b, &vars)
                    && !self.impossible_bound(b, a.symbols, a, &vars)
                {
                    let specific = if a.head[0].has_inference() && !b.head[0].has_inference() {
                        b
                    } else {
                        a
                    };
                    let module = &self.modules[specific.owner];
                    return Err(Diagnostic::new(
                        "TypeError",
                        module.file.implementations[specific.index].pos,
                        format!(
                            "overlapping impl of {} for {:?}",
                            self.trait_decl(a.trait_id).name,
                            specific.head[0]
                        ),
                    )
                    .in_file(&module.source));
                }
            }
        }
        Ok(())
    }

    // Two unifiable heads can still be disjoint. Only use the absence of an
    // impl when the other impl's package controls the trait or receiver, and
    // no downstream package could supply it under the orphan rules.
    fn impossible_bound(
        &self,
        pattern: &ImplPattern,
        offset: usize,
        other: &ImplPattern,
        vars: &HashMap<usize, Head>,
    ) -> bool {
        let package = self.package(other.owner);
        pattern
            .required_traits
            .iter()
            .any(|(variable, id, arguments)| {
                let variable = Head::Variable(offset + variable);
                let receiver = variable.resolve(vars);
                let owner = match receiver {
                    Head::Variable(_) => return false,
                    Head::Nominal(module, _, _) => {
                        self.modules.iter().position(|m| m.identity == *module)
                    }
                    Head::Vector(_) | Head::Concrete(_) => self.standard,
                };
                if self.package(id.owner) != package
                    && owner.map(|o| self.package(o)) != Some(package)
                {
                    return false;
                }
                let fresh = pattern.symbols + other.symbols;
                !self.patterns.for_trait(*id).any(|(_, p)| {
                    let mut trial = vars.clone();
                    Head::new(&p.head[0], fresh).unify(receiver, &mut trial)
                        && p.head[1..].iter().zip(arguments).all(|(item, argument)| {
                            Head::new(item, fresh).unify(&Head::new(argument, offset), &mut trial)
                        })
                })
            })
    }

    pub fn candidates(
        &self,
        id: TraitId,
        receiver: &Ty,
        arguments: Option<&[Ty]>,
        pos: Position,
    ) -> Result<Vec<usize>, Diagnostic> {
        let hints = arguments
            .map(|args| args.iter().cloned().map(Some).collect::<Vec<_>>())
            .unwrap_or_else(|| vec![None; self.trait_decl(id).parameters.len()]);
        self.matching(id, receiver, &hints, pos)
    }

    // For an empty vector, a trait argument can determine the receiver, as in
    // VecExt<T>::push. Use the impl's declared relationship between the types.
    pub fn inferred_vector_methods(
        &self,
        id: TraitId,
        receiver: Option<&Ty>,
        hints: &[Option<Ty>],
        pos: Position,
    ) -> Result<Vec<usize>, Diagnostic> {
        let candidates =
            self.infer_receivers(id, receiver, hints, pos, |ty| ty.vector_element().is_some())?;
        if candidates.is_empty()
            && let Some(receiver) = receiver
        {
            return self.matching(id, receiver, hints, pos);
        }
        Ok(candidates)
    }

    /// Find a single named enum that can represent every escaping error.
    /// No type is synthesized, and a second valid target makes `!` ambiguous.
    pub fn infer_error_enum(&self, errors: &[Ty], pos: Position) -> Result<Option<Ty>, Diagnostic> {
        let super::Item::Trait(from) = self.std_item(&["convert", "From"], pos)? else {
            return Err(Diagnostic::compiler("missing std::convert::From"));
        };
        let mut tried = std::collections::HashSet::new();
        let mut target = None;
        for error in errors {
            for id in self.infer_receivers(from, None, &[Some(error.clone())], pos, |t| {
                matches!(t, Ty::Enum(_) | Ty::Infer(_))
            })? {
                let ty = self.instance(id).receiver.clone();
                if !matches!(ty, Ty::Enum(_)) || !tried.insert(ty.clone()) {
                    continue;
                }
                let mut covers = true;
                for source in errors {
                    if self
                        .candidates(from, &ty, Some(std::slice::from_ref(source)), pos)?
                        .len()
                        != 1
                    {
                        covers = false;
                        break;
                    }
                }
                if covers && target.replace(ty).is_some() {
                    return Ok(None);
                }
            }
        }
        Ok(target)
    }

    fn infer_receivers(
        &self,
        id: TraitId,
        receiver: Option<&Ty>,
        hints: &[Option<Ty>],
        pos: Position,
        accepts: impl Fn(&Ty) -> bool,
    ) -> Result<Vec<usize>, Diagnostic> {
        let mut tried = std::collections::HashSet::new();
        let mut candidates = Vec::new();
        for (_, pattern) in self
            .patterns
            .for_trait(id)
            .filter(|(_, p)| accepts(&p.head[0]))
        {
            let decl = &self.modules[pattern.owner].file.implementations[pattern.index];
            let Some(values) = pattern.arguments_for(None, hints, decl.generics.len()) else {
                continue;
            };
            let types = decl
                .generics
                .iter()
                .map(|p| p.to_string())
                .zip(values)
                .collect();
            let Ok(ty) = self.bound_type(pattern.owner, &decl.receiver, &types, None, pos) else {
                continue;
            };
            if receiver.is_none_or(|r| matches_type_hint(r, &ty)) && tried.insert(ty.clone()) {
                candidates.extend(self.matching(id, &ty, hints, pos)?);
            }
        }
        Ok(candidates)
    }

    pub fn matching(
        &self,
        id: TraitId,
        receiver: &Ty,
        hints: &[Option<Ty>],
        pos: Position,
    ) -> Result<Vec<usize>, Diagnostic> {
        if matches!(hints, [None])
            && self.trait_decl(id).name == "Into"
            && self.std_item(&["convert", "Into"], pos).ok() == Some(Item::Trait(id))
            && let Item::Trait(from) = self.std_item(&["convert", "From"], pos)?
        {
            // The blanket implementation obtains its target from From's receiver.
            let sources =
                self.infer_receivers(from, None, &[Some(receiver.clone())], pos, |_| true)?;
            let mut candidates = self
                .implementations
                .borrow()
                .for_trait(id)
                .filter(|(_, item)| {
                    &item.receiver == receiver
                        && item.source.is_some_and(|(m, i)| {
                            self.modules[m].file.implementations[i].generics.is_empty()
                        })
                })
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            for index in sources {
                let target = self.instance(index).receiver.clone();
                candidates.extend(self.matching(id, receiver, &[Some(target)], pos)?);
            }
            candidates.sort_unstable();
            candidates.dedup();
            return Ok(candidates);
        }
        let found = || {
            self.implementations
                .borrow()
                .for_trait(id)
                .filter(|(_, i)| {
                    &i.receiver == receiver
                        && hints
                            .iter()
                            .zip(&i.arguments)
                            .all(|(hint, arg)| hint.as_ref().is_none_or(|t| t == arg))
                })
                .map(|(i, _)| i)
                .collect::<Vec<_>>()
        };
        let current = found();
        if hints.iter().all(Option::is_some) && !current.is_empty() {
            return Ok(current);
        }
        let key = (id, receiver.clone(), hints.to_vec());
        {
            let mut active = self.resolving.borrow_mut();
            if active.contains(&key) || active.len() >= 64 {
                if matches!(receiver, Ty::Closure(_)) && self.callable == Some(id) {
                    return Err(Diagnostic::new(
                        "CompileError",
                        pos,
                        "recursive callback while checking its signature",
                    ));
                }
                return Err(Diagnostic::new("TypeError", pos, "cyclic trait bound"));
            }
            active.push(key);
        }
        let result = self.specialize(id, receiver, hints, pos);
        self.resolving.borrow_mut().pop();
        result?;
        let mut matches = found();
        if hints.iter().any(Option::is_none) {
            matches.retain(|&i| {
                self.instance(i).source.is_none_or(|(owner, index)| {
                    let decl = &self.modules[owner].file.implementations[index];
                    decl.generics.is_empty()
                        || self
                            .patterns
                            .for_trait(id)
                            .find(|(_, p)| p.owner == owner && p.index == index)
                            .is_some_and(|(_, p)| {
                                p.arguments_for(Some(receiver), hints, decl.generics.len())
                                    .is_some()
                            })
                })
            });
        }
        Ok(matches)
    }

    fn specialize(
        &self,
        id: TraitId,
        receiver: &Ty,
        hints: &[Option<Ty>],
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let marker = self
            .thread_marker(id)
            .map(|shared| {
                !receiver.has_inference()
                    && self
                        .thread_traits(receiver, &mut HashSet::new(), shared, pos)
                        .is_ok()
            })
            .or_else(|| {
                self.structural_marker(id)
                    .filter(|_| self.nominal_item(receiver).is_none() || !matches!(receiver, Ty::Struct(_) | Ty::Enum(_)))
                    .map(|name| !receiver.has_inference() && self.structural_trait(receiver, name))
            });
        if let Some(valid) = marker {
            if valid {
                self.implementations
                    .borrow_mut()
                    .push(Rc::new(Implementation {
                        trait_id: id,
                        source: None,
                        receiver: receiver.clone(),
                        arguments: vec![],
                        methods: (0..self.trait_decl(id).methods.len())
                            .map(|slot| FunctionId::Default(id, slot)).collect(),
                        types: HashMap::from([("Self".into(), receiver.clone())]),
                        bounds: HashMap::new(),
                    }));
            }
            return Ok(());
        }
        if let (Ty::Closure(_), [Some(input), output]) = (receiver, hints)
            && self.callable == Some(id)
        {
            if self.implementations.borrow().for_trait(id).any(|(_, i)| {
                &i.receiver == receiver
                    && &i.arguments[0] == input
                    && output.as_ref().is_none_or(|r| r == &i.arguments[1])
            }) {
                return Ok(());
            }
            let (output, errors) = crate::check::callable_signature(
                self,
                id.owner,
                receiver,
                input,
                output.as_ref(),
                pos,
                None,
            )?;
            self.implementations
                .borrow_mut()
                .push(Rc::new(Implementation {
                    trait_id: id,
                    source: None,
                    receiver: receiver.clone(),
                    arguments: vec![input.clone(), output],
                    types: HashMap::from([
                        ("Self".into(), receiver.clone()),
                        ("Self::Error".into(), Ty::Errors(errors)),
                    ]),
                    bounds: HashMap::new(),
                    methods: vec![FunctionId::Default(id, 0)],
                }));
            return Ok(());
        }
        for (_, pattern) in self.patterns.for_trait(id) {
            let decl = &self.modules[pattern.owner].file.implementations[pattern.index];
            if decl.generics.is_empty() {
                continue;
            }
            let Some(values) = pattern.arguments_for(Some(receiver), hints, decl.generics.len())
            else {
                continue;
            };
            let values = values
                .iter()
                .map(|t| self.expand_box_key(t, pos))
                .collect::<Result<Vec<_>, _>>()?;
            let mut types: HashMap<_, _> = decl
                .generics
                .iter()
                .map(|p| p.to_string())
                .zip(values)
                .collect();
            // The same instantiation can be reached through both qualified dispatch and a generic bound.
            if self.implementations.borrow().for_trait(id).any(|(_, i)| {
                &i.receiver == receiver
                    && types.iter().all(|(p, t)| i.types.get(p) == Some(t))
                    && i.source == Some((pattern.owner, pattern.index))
            }) {
                continue;
            }
            let Some(bounds) = self.select_bounds(
                pattern.owner,
                &decl.generics,
                &decl.bounds,
                &mut types,
                pos,
                None,
            )?
            else {
                continue;
            };
            let item = self.implementation(pattern.owner, pattern.index, types, bounds)?;
            if !self
                .implementations
                .borrow()
                .for_trait(id)
                .any(|(_, i)| i.receiver == item.receiver && i.arguments == item.arguments)
            {
                self.implementations.borrow_mut().push(Rc::new(item));
            }
        }
        Ok(())
    }
}
