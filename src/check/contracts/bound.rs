//! A generic client sees only the methods promised by its bounds. A new
//! receiver state gets fresh observations even if a particular impl is a no-op.
use super::*;
use crate::modules::{FunctionId, Item, Project, TraitId};
use crate::parser::{Access, Trait};
use std::collections::BTreeMap;

// Keep the declaration's type names local to each trait. Two bounds on
// the same receiver can both use T for different types.
pub(super) type Types = BTreeMap<String, String>;

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub(super) struct Operation(
    pub TraitId,
    pub usize,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")] pub Types,
);

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub(super) struct Receiver {
    pub ty: String,
    pub methods: BTreeMap<String, Operation>,
    pub fields: Env,
    // A pure positional query has one result for each index of this
    // snapshot. Mutating the receiver replaces the entire array.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub indexed: BTreeMap<String, V>,
}

pub(super) fn scalar(n: &str) -> bool {
    matches!(n, "i64" | "bool") || machine::unsigned(n).is_some()
}

impl Term {
    pub(super) fn element_type(&self) -> Option<std::borrow::Cow<'_, str>> {
        Some(match self {
            Self::Int(_) => "i64".into(),
            Self::Bool(_) => "bool".into(),
            Self::Word(t, _) => format!("{t:?}").into(),
            Self::Element(name, _) => name.as_str().into(),
            _ => return None,
        })
    }
}

pub(super) fn supported(tr: &Trait<'_>, sig: &Function<'_>) -> bool {
    let value = |ty: &TypeName| {
        matches!(ty, TypeName::Named(n) if scalar(n) || tr.parameters.contains(&n.as_str())
            || n == "Self::Item" && tr.has_single_item())
    };
    !sig.is_generic()
        && !tr.parameters.iter().any(|n| scalar(n))
        && !sig.is_async
        && sig.raises.is_none()
        && !sig.infer_raises
        && !sig.allow_panic
        && sig.return_origins.parameters().is_empty()
        && sig
            .parameters
            .first()
            .is_some_and(|p| p.name == "self" && (p.reference || p.mutable))
        && sig.parameters[1..]
            .iter()
            .all(|p| !p.mutable && p.default.is_none() && p.ty.as_ref().is_some_and(value))
        && sig.returns.as_ref().is_none_or(value)
}

pub(super) fn indexed_read(f: &Function<'_>) -> bool {
    f.returns.is_some()
        && matches!(&f.parameters[..], [p, i]
        if p.reference && !p.mutable && !i.reference && !i.mutable
        && matches!(&i.ty, Some(TypeName::Named(n)) if n == "i64"))
}

pub(super) fn parameters(tr: &Trait<'_>, receiver: &str) -> Types {
    let mut types = Types::new();
    for &t in &tr.parameters {
        types.insert(t.into(), t.into());
    }
    // A default may be overridden. Keep the projection opaque until an
    // impl is selected or the caller supplies an explicit equality.
    if tr.has_single_item() {
        types.insert("Self::Item".into(), format!("{receiver}::Item"));
    }
    types
}

pub(super) fn element_parameter(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
    name: &str,
) -> Result<bool, Diagnostic> {
    if let Some(t) = name.strip_suffix("::Item")
        && f.generics.contains(&t)
    {
        let mut count = 0;
        for (_, bound) in f.bounds.iter().filter(|(param, _)| *param == t) {
            let id = project.trait_id(owner, bound, f.pos)?;
            if project.trait_decl(id).has_single_item() {
                count += 1;
            }
        }
        if count != 1 {
            return Err(error(f.pos, format!("expected one associated type {name}")));
        }
        return Ok(true);
    }
    Ok(f.generics.contains(&name)
        && f.bounds.iter().any(|(_, bound)| {
            bound
                .arguments
                .iter()
                .chain(bound.equalities.iter().map(|(_, ty)| ty))
                .any(|arg| matches!(arg, TypeName::Named(n) if n == name))
        }))
}

impl Receiver {
    fn indexed_value(&self, name: &str, ty: &TypeName, index: &V) -> Option<Term> {
        let TypeName::Named(n) = ty else { return None };
        let value = self.indexed.get(name)?.read(index);
        let Operation(_, _, types) = &self.methods[name];
        let actual = types.get(n).unwrap_or(n);
        Some(match actual.as_str() {
            "i64" => Term::Int(value),
            "bool" => Term::Bool(value.eqv(1)),
            _ if let Some(t) = machine::unsigned(actual) => Term::Word(t, value),
            _ => Term::Element(actual.clone(), value),
        })
    }

    // A caller with Lookup<bool> cannot forward its receiver to Lookup<i64>.
    // A forwarded generic argument must agree with all ordinary arguments.
    pub(super) fn supplies(
        &self,
        project: &Project<'_>,
        owner: usize,
        f: &Function<'_>,
        scope: &mut State,
        id: TraitId,
        (receiver, bound): &(&str, crate::parser::TraitRef),
    ) -> Result<bool, Diagnostic> {
        let Some(Operation(_, _, types)) = self.methods.values().find(|op| op.0 == id) else {
            return Ok(false);
        };
        let mut accepts = |formal: Option<&TypeName>, actual: &str| -> Result<bool, Diagnostic> {
            Ok(match formal {
                Some(TypeName::Named(t))
                    if f.generics.contains(&t.as_str())
                        || element_parameter(project, owner, f, t)? =>
                {
                    scope.bind_element(t, actual)
                }
                // Never compare two unresolved nested type variables by spelling.
                Some(ty) if ty.any_name(&|n| f.generics.contains(&n)) => false,
                Some(ty) => {
                    let expected = record::resolve(project, owner, ty, &f.generics, f.pos)?;
                    record::element_key(project, &expected, f.pos)? == actual
                }
                None => self.ty == actual,
            })
        };
        for (i, &param) in project.trait_decl(id).parameters.iter().enumerate() {
            if !accepts(bound.arguments.get(i), &types[param])? {
                return Ok(false);
            }
        }
        for (name, expected) in &bound.equalities {
            let Some(actual) = types.get("Self::Item") else {
                return Ok(false);
            };
            if name != "Item" || !accepts(Some(expected), actual)? {
                return Ok(false);
            }
        }
        if let Some(item) = types.get("Self::Item")
            && !scope.bind_element(&format!("{receiver}::Item"), item)
        {
            return Ok(false);
        }
        Ok(true)
    }
}

impl Verifier<'_, '_> {
    // Sample rows and explicit calls instantiate the same generic signature.
    // Resolve the supplied types in the caller, before entering the callee.
    pub(super) fn bind_types(
        &self,
        s: &mut State,
        f: &Function<'_>,
        args: &[TypeName],
        bindings: &HashMap<String, Ty>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        use crate::parser::ConstLiteral;
        let names = crate::parser::samples::types::parameters(f);
        if names.len() != args.len() {
            return Err(error(pos, "wrong number of generic arguments"));
        }
        for (i, (name, ty)) in names.into_iter().zip(args).enumerate() {
            if let Some(param) = f.const_parameters.iter().find(|p| p.index == i) {
                let value = match (param.ty, ty) {
                    ("bool", TypeName::Const(ConstLiteral::Bool(b))) => Term::Bool(V::boolean(*b)),
                    ("usize", TypeName::Const(ConstLiteral::Integer(n)))
                        if usize::try_from(*n).is_ok() =>
                    {
                        Term::Word(Ty::Usize, V::from(*n))
                    }
                    ("i64", TypeName::Const(ConstLiteral::Integer(n)))
                        if i64::try_from(*n).is_ok() =>
                    {
                        Term::Int(V::from(*n))
                    }
                    _ => {
                        return Err(error(
                            pos,
                            format!("expected a {} constant for {name}", param.ty),
                        ));
                    }
                };
                s.vars.insert(name.into(), value);
            } else {
                let actual = self
                    .project
                    .bound_type(self.owner, ty, bindings, None, pos)?;
                s.elements.insert(
                    name.into(),
                    record::element_key(self.project, &actual, pos)?,
                );
                s.concrete.insert(name.into(), actual);
            }
        }
        Ok(())
    }

    // Bind V::Item before building any parameters. The argument using it
    // can precede V itself, and a declaration default is not an equality.
    pub(super) fn declare_bounds(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
    ) -> Result<(), Diagnostic> {
        // A universal check gets fresh constants and opaque type parameters.
        // A concrete example or caller has already bound the same names.
        for param in &f.const_parameters {
            if !s.vars.contains_key(param.name) {
                let value = self.input(s, &TypeName::Named(param.ty.into()), f.pos)?;
                s.vars.insert(param.name.into(), value);
            }
        }
        for &name in &f.generics {
            s.concrete
                .entry(name.into())
                .or_insert_with(|| Ty::type_parameter(name));
            if !f.bounds.iter().any(|(t, _)| *t == name) {
                s.elements.entry(name.into()).or_insert_with(|| name.into());
            }
        }
        if let Some(FunctionId::Override(m, b, _)) = self.method_id(f) {
            let imp = &self.project.modules[m].file.implementations[b];
            let types = imp
                .generics
                .iter()
                .map(|&name| (name.to_owned(), Ty::type_parameter(name)))
                .collect();
            if let Some(item) = self.project.implementation_item(m, b, types)? {
                let key = self.solver.views.register(self.project, &item, f.pos)?;
                s.elements.insert("Self::Item".into(), key);
            }
        }
        if f.bounds
            .iter()
            .any(|(_, bound)| !bound.equalities.is_empty())
        {
            // Use the ordinary dependency walk for B: Lookup<Item = A::Item>.
            // Each rigid projection gets one name, shared by all its aliases.
            let mut types = f
                .generics
                .iter()
                .map(|&name| (name.to_owned(), Ty::type_parameter(name)))
                .collect();
            self.project
                .symbolic_bounds(self.owner, &f.bounds, &mut types, &[], f.pos)?;
            let mut symbols = HashMap::new();
            for (param, bound) in &f.bounds {
                let id = self.project.trait_id(self.owner, bound, f.pos)?;
                if !self.project.trait_decl(id).has_single_item() {
                    continue;
                }
                let name = format!("{param}::Item");
                let ty = types
                    .get(&name)
                    .ok_or_else(|| error(f.pos, format!("ambiguous associated type {name}")))?;
                let key = match ty {
                    Ty::Infer(i) => symbols.entry(*i).or_insert_with(|| name.clone()).clone(),
                    ty => self.solver.views.register(self.project, ty, f.pos)?,
                };
                s.elements.insert(name, key);
            }
        }
        self.declare_comparisons(f, s)
    }

    // Both spellings of a known equality, e.g. V::Item and Entry, must
    // agree with every return path, including in an unused generic helper.
    pub(super) fn generic_result(
        &self,
        s: &State,
        f: &Function<'_>,
        mut value: Term,
    ) -> Result<Term, Diagnostic> {
        let Some(ty) = &f.returns else {
            return Ok(value);
        };
        let valid = if let TypeName::Named(n) = ty
            && (element_parameter(self.project, self.owner, f, n)?
                || !self.sample && self.method.is_none() && f.generics.contains(&n.as_str())
                || self.method.is_none() && f.is_generic() && scalar(n))
        {
            value = value.into_element();
            value.element_type().as_deref() == Some(s.elements.get(n).unwrap_or(n).as_str())
        } else if self.method.is_none()
            && f.is_generic()
            && s.elements.keys().any(|name| name.ends_with("::Item"))
            && record::declaration(self.project, self.owner, ty, f.pos)?.is_some()
        {
            let result = self.parameter_type(f, ty)?;
            let expected = record::element_key(self.project, &result, f.pos)?;
            match &value {
                Term::Record(r) => r.key() == expected,
                Term::Element(key, _) => *key == expected,
                _ => false,
            }
        } else {
            true
        };
        if !valid {
            return Err(error(f.pos, "incompatible generic contract return type"));
        }
        Ok(value)
    }

    // At declaration time E is an opaque identity. A client with a bound
    // such as Lookup<bool> must instead receive a boolean proposition.
    pub(super) fn signature_input(
        &mut self,
        s: &mut State,
        ty: &TypeName,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        if let TypeName::Named(n) = ty
            && let Some(actual) = s.elements.get(n)
        {
            if let Some(layout) = s.concrete.get(n).cloned()
                && matches!(
                    self.project.nominal_item(&layout),
                    Some(Item::Struct(..) | Item::Enum(..))
                )
            {
                return self.data_input(s, &layout, pos);
            }
            if scalar(actual) {
                return self.input(s, &TypeName::Named(actual.clone()), pos);
            }
            return Ok(Term::Element(actual.clone(), self.solver.fresh(Sort::Int)));
        }
        match ty {
            TypeName::Named(n) if n == "Null" => Ok(Term::Unit),
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "Option"
                && let [TypeName::Named(n)] = arguments.as_slice()
                && (s.elements.contains_key(n) || s.concrete.contains_key(n)) =>
            {
                let layout =
                    self.project
                        .bound_type(self.owner, ty, &s.type_bindings(), None, pos)?;
                let shape = self
                    .field_choice(&layout, pos)?
                    .ok_or_else(|| error(pos, "unsupported generic Option payload"))?;
                Ok(self.solver.fresh_choice(&mut s.facts, shape))
            }
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "Vec"
                && let [TypeName::Named(n)] = arguments.as_slice()
                && let Some(element) = s.elements.get(n) =>
            {
                Ok(self.sequence_input(s, element.clone()))
            }
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "Array"
                && let [TypeName::Named(item), length] = arguments.as_slice()
                && (scalar(item)
                    || s.elements.contains_key(item)
                    || s.concrete.contains_key(item)) =>
            {
                let len = match length {
                    TypeName::Named(n) if let Some(Term::Word(Ty::Usize, len)) = s.vars.get(n) => {
                        len.clone()
                    }
                    TypeName::Const(crate::parser::ConstLiteral::Integer(n)) if *n >= 0 => {
                        V::from(*n)
                    }
                    _ => return Err(error(pos, "expected a fixed array length")),
                };
                Ok(self.sequence_with_length(s, s.elements.get(item).unwrap_or(item).clone(), len))
            }
            TypeName::Tuple(types) => {
                let fields = types
                    .iter()
                    .map(|ty| self.signature_input(s, ty, pos))
                    .collect::<Result<_, _>>()?;
                Term::tuple(fields, pos)
            }
            _ => self.input(s, ty, pos),
        }
    }

    pub(super) fn contract_operation(&self, id: TraitId, slot: usize) -> Result<bool, Diagnostic> {
        let method = &self.project.trait_decl(id).methods[slot];
        let f = &method.function;
        if !f.contract.active() {
            return Ok(self
                .project
                .contracts
                .borrow()
                .trait_reads
                .contains(&(id, slot)));
        }
        if method.provided {
            // verify guards against both direct and mutual recursion.
            verify(self.project, id.owner, f)
                .map_err(|e| e.in_file(&self.project.modules[id.owner].source))?;
        }
        Ok(supported(self.project.trait_decl(id), f))
    }

    pub(super) fn bound_parameter(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
        ty: &str,
    ) -> Result<Option<Term>, Diagnostic> {
        let mut methods = BTreeMap::new();
        let mut item_bound = false;
        for (t, bound) in &f.bounds {
            if *t != ty || bound.call_signature {
                continue;
            }
            let id = self.project.trait_id(self.owner, bound, f.pos)?;
            let tr = self.project.trait_decl(id);
            if !bound.equalities.is_empty() && !tr.has_single_item() {
                continue;
            }
            let mut operations = Vec::new();
            for (slot, method) in tr.methods.iter().enumerate() {
                if self.contract_operation(id, slot)? {
                    operations.push((slot, method.function.name));
                }
            }
            if operations.is_empty() {
                continue;
            }
            if tr.has_single_item() {
                if item_bound {
                    return Err(error(
                        f.pos,
                        format!("ambiguous associated type {ty}::Item"),
                    ));
                }
                item_bound = true;
            }
            let mut types = parameters(tr, ty);
            if let Some(item) = types.get_mut("Self::Item")
                && let Some(actual) = s.elements.get(item)
            {
                item.clone_from(actual);
            }
            for (&param, arg) in tr.parameters.iter().zip(&bound.arguments) {
                if let TypeName::Named(n) = arg
                    && element_parameter(self.project, self.owner, f, n)?
                {
                    types.insert(param.into(), s.elements.get(n).unwrap_or(n).clone());
                    continue;
                }
                let arg = record::resolve(self.project, self.owner, arg, &f.generics, f.pos)?;
                types.insert(
                    param.into(),
                    record::element_key(self.project, &arg, f.pos)?,
                );
            }
            for &param in &tr.parameters[bound.arguments.len()..] {
                types.insert(param.into(), ty.into());
            }
            for (slot, name) in operations {
                let operation = Operation(id, slot, types.clone());
                if methods.insert(name.to_string(), operation).is_some() {
                    return Err(error(f.pos, format!("ambiguous trait contract for {name}")));
                }
            }
        }
        if methods.is_empty() {
            return Ok(None);
        }
        let receiver = Receiver {
            ty: ty.into(),
            methods,
            fields: Env::new(),
            indexed: BTreeMap::new(),
        };
        self.fresh_receiver(s, &receiver, f.pos).map(Some)
    }

    pub(super) fn fresh_receiver(
        &mut self,
        s: &mut State,
        receiver: &Receiver,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let mut next = receiver.clone();
        let mut reads = Vec::new();
        for (name, Operation(id, slot, types)) in &receiver.methods {
            let f = &self.project.trait_decl(*id).methods[*slot].function;
            if matches!(&f.parameters[..], [p] if p.reference && !p.mutable)
                && f.contract.requires.is_empty()
                && let Some(ty) = &f.returns
            {
                let mut scope = State::default();
                scope.elements.extend(types.clone());
                let term = self.signature_input(&mut scope, ty, pos)?;
                s.facts.extend(scope.facts);
                next.fields.insert(name.clone(), term.clone());
                reads.push((id.owner, f, types, term));
            } else if indexed_read(f) {
                next.indexed
                    .insert(name.clone(), self.solver.fresh(Sort::Array));
            }
        }
        let value = Term::Abstract(Box::new(next));
        // Bind all observations first. For example is_empty can promise a
        // relationship with len regardless of declaration order.
        for (owner, f, types, result) in reads {
            let mut scope = s.scope();
            scope.elements.extend(types.clone());
            scope.vars.insert("self".into(), value.clone());
            let old = std::mem::replace(&mut self.old, scope.vars.clone());
            let module = std::mem::replace(&mut self.owner, owner);
            scope.vars.insert("result".into(), result);
            for clause in &f.contract.ensures {
                let fact = self.post(&scope, clause)?;
                scope.facts.push(fact.clone());
                s.facts.push(fact);
            }
            self.owner = module;
            self.old = old;
        }
        Ok(value)
    }

    pub(super) fn bound_read(
        &mut self,
        s: &State,
        receiver: &Receiver,
        name: &str,
        args: &[Term],
        pos: Position,
        logic: bool,
    ) -> Result<Term, Diagnostic> {
        let bad = || {
            error(
                pos,
                format!("expected a total read-only trait contract for {name}"),
            )
        };
        let Operation(id, slot, types) = receiver.methods.get(name).ok_or_else(bad)?;
        let target = FunctionId::Default(*id, *slot);
        if !logic {
            self.checked.calls.insert(pos, target);
        }
        if args.is_empty() {
            return receiver.fields.get(name).cloned().ok_or_else(bad);
        }
        let [Term::Int(index)] = args else {
            return Err(bad());
        };
        let (owner, f) = self.project.function(target);
        let value = receiver
            .indexed_value(name, f.returns.as_ref().ok_or_else(bad)?, index)
            .ok_or_else(bad)?;
        if self.reads.stack.contains(&target) || self.reads.stack.len() >= 32 {
            return Err(error(pos, "recursive trait read precondition"));
        }
        let mut scope = s.scope();
        scope.elements.extend(types.clone());
        scope
            .vars
            .insert("self".into(), Term::Abstract(Box::new(receiver.clone())));
        let arg = f.parameters[1].name;
        if arg == "result" || scope.vars.insert(arg.into(), args[0].clone()).is_some() {
            return Err(bad());
        }
        // Check the query in the current branch, without exporting any
        // assumptions from this use to the other side of a short circuit.
        let first = self.solver.mark();
        self.solver.prove(
            s,
            pos,
            "read-only argument range",
            &index.between(i64::MIN, i64::MAX),
        );
        self.reads.stack.push(target);
        let old = std::mem::take(&mut self.old);
        let module = std::mem::replace(&mut self.owner, owner);
        self.conditions(f, &mut scope, Some(pos))?;
        self.owner = module;
        self.old = old;
        self.reads.stack.pop();
        self.solver.site(first, pos, "call");
        Ok(value)
    }

    pub(super) fn call_result(
        &mut self,
        s: &mut State,
        id: FunctionId,
        f: &Function<'_>,
        ty: &TypeName,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        if let FunctionId::Free(owner, _) = id
            && !self.project.cfg.planned(owner, f)
            && let Some(summary) = self
                .project
                .contracts
                .borrow()
                .verified(owner, f)
                .and_then(|v| v.reduction)
        {
            return self.reduction_call(s, f, summary, pos);
        }
        if matches!(id, FunctionId::Default(..))
            && let [_, arg] = &f.parameters[..]
            && let Some(Term::Abstract(receiver)) = s.vars.get("self")
            && let Some(Term::Int(index)) = s.vars.get(arg.name)
            && let Some(value) = receiver.indexed_value(f.name, ty, index)
        {
            if let Ok((ty, n)) = machine::integer(&value, pos) {
                s.facts.push(machine::range(ty, n));
            }
            return Ok(value);
        }
        self.result_input(s, f, ty, pos)
    }

    pub(super) fn receiver_call(
        &mut self,
        caller: &Function<'_>,
        s: &mut State,
        nodes: &Nodes<'_>,
    ) -> Result<Option<Term>, Diagnostic> {
        let (base, name, args, at) = match nodes {
            [
                (
                    Expr::Callee {
                        name: target,
                        dotted: true,
                    },
                    _,
                ),
                rest @ ..,
                (
                    Expr::Call {
                        name,
                        dotted: true,
                        arguments,
                        types,
                        ..
                    },
                    pos,
                ),
            ] if target == name && types.is_empty() => {
                let Some((base, name)) = name.rsplit_once("::") else {
                    return Ok(None);
                };
                (base, name, call::arguments_of(rest, arguments), *pos)
            }
            [
                (Expr::Name(base), _),
                (Expr::ArgumentValue(1), _),
                rest @ ..,
                (
                    Expr::Method {
                        name,
                        arguments,
                        types,
                        field_first: false,
                        ..
                    },
                    pos,
                ),
            ] if types.is_empty() => (
                base.as_str(),
                *name,
                call::arguments_of(rest, arguments),
                *pos,
            ),
            _ => return Ok(None),
        };
        let Some(Term::Abstract(receiver)) = s.vars.get(base) else {
            return Ok(None);
        };
        // A chain such as self.get(i).beq(x) compares the result of get.
        // Only a direct call here can write back to the original receiver.
        let Some(args) = args else { return Ok(None) };
        if receiver.fields.contains_key(name) {
            return Ok(None);
        }
        let bad = || {
            error(
                at,
                format!("expected a matching public trait contract for {name}"),
            )
        };
        let Operation(id, slot, types) = receiver.methods.get(name).ok_or_else(bad)?;
        let target = FunctionId::Default(*id, *slot);
        let (_, f) = self.project.function(target);
        if f.parameters.len() != args.len() + 1 {
            return Err(bad());
        }
        let mut scope = s.scope();
        scope.elements.extend(types.clone());
        let first = self.solver.mark();
        scope
            .vars
            .insert("self".into(), Term::Abstract(receiver.clone()));
        let mut writes = Vec::new();
        if f.parameters[0].mutable {
            if self.loop_depth != 0
                || !caller
                    .parameters
                    .iter()
                    .any(|p| p.name == base && p.mutable)
            {
                return Err(error(
                    at,
                    "expected a mutable trait receiver outside a loop",
                ));
            }
            writes.push(("self", base));
        }
        for (p, (arg, nodes)) in f.parameters[1..].iter().zip(args) {
            if arg.label.is_some() || arg.access != Access::Read {
                return Err(bad());
            }
            let value = self.eval(s, nodes, false)?.into_element();
            if !observations::matches_reader_type(&scope, p.ty.as_ref(), &value) {
                return Err(bad());
            }
            if p.name == "result" || scope.vars.insert(p.name.into(), value).is_some() {
                return Err(bad());
            }
        }
        self.restore_receiver(s)?;
        self.apply_summary(s, scope, target, first, at, writes, caller)
            .map(Some)
    }
}

impl Compiler<'_, '_> {
    // At a concrete call, a public precondition may ask more than the trait
    // promises for all receivers (for example that this bag is nonempty).
    // Only the call site can use the actual representation to establish it.
    pub(super) fn bound_facts(
        &self,
        v: &mut Verifier<'_, '_>,
        s: &mut State,
        input: usize,
        receiver: &Receiver,
        selected: &[usize],
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let ty = &self.steps[input].ty;
        let Some(crate::modules::Item::Struct(m, i)) = self.project.nominal_item(ty) else {
            return Ok(());
        };
        if receiver.fields.is_empty() {
            return Ok(());
        }
        let value = v.record_input(s, (m, i), Some(ty))?;
        let Term::Record(record) = &value else {
            unreachable!()
        };
        self.record_facts(input, record, s, pos)?;
        v.invariants(s, &value, None)?;
        for (name, promised) in &receiver.fields {
            let Operation(id, slot, _) = receiver.methods[name];
            let mut candidates = selected
                .iter()
                .map(|&index| self.project.instance(index))
                .filter(|item| item.trait_id == id && item.receiver == *ty);
            let Some(item) = candidates.next() else {
                continue;
            };
            if candidates.next().is_some() {
                return Err(error(pos, format!("ambiguous trait contract for {name}")));
            }
            let target = item.read_method(slot);
            let (_, f) = self.project.function(target.definition);
            if !matches!(promised, Term::Int(_) | Term::Bool(_))
                || !f.contract.requires.is_empty()
                || !f.contract.loops.is_empty()
                || observations::inspect(&f.body).is_err()
            {
                continue;
            }
            let actual = v.observe(s, &value, target, &[], pos)?;
            actual.same_sort(promised, pos)?;
            s.facts.push(promised.scalar(pos)?.eqv(actual.scalar(pos)?));
        }
        Ok(())
    }
}
