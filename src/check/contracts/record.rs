//! A record is a snapshot of its fields. A write replaces one projection
//! in the current snapshot and leaves the entry snapshot untouched.
use super::*;
mod views;
use crate::{
    check::places::OriginPart,
    modules::{FunctionId, Item, Project, match_type},
    parser::Parameter,
};
pub(super) use views::Views;

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub(super) struct Record {
    pub(super) decl: (usize, usize),
    pub(super) arguments: Vec<Argument>,
    pub(super) fields: Env,
    // Only immutable snapshots can also serve as sequence elements.
    // Their fields use the same projections as indexed reads.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) identity: Option<V>,
}

// Unify actual types with the same matcher as ordinary impl selection.
// Only the logical element identity needs to be stored in a VC archive.
#[derive(Clone, PartialEq, Eq, serde::Serialize)]
#[serde(transparent)]
pub(super) struct Argument {
    pub(super) element: String,
    #[serde(skip)]
    pub(super) ty: Ty,
}

pub(super) fn record_arguments(
    project: &Project<'_>,
    types: &[Ty],
    pos: Position,
) -> Result<Vec<Argument>, Diagnostic> {
    types
        .iter()
        .map(|ty| {
            Ok(Argument {
                element: element_key(project, ty, pos)?,
                ty: ty.clone(),
            })
        })
        .collect()
}

// Keep aliases of one declaration equal, and distinguish identically named
// records from different modules without embedding file paths in the VC.
pub(super) fn element_key(
    project: &Project<'_>,
    ty: &Ty,
    pos: Position,
) -> Result<String, Diagnostic> {
    if let Some(t) = ty.parameter_name() {
        return Ok(t.into());
    }
    if let Some((element, len)) = ty.array_parts() {
        return Ok(format!(
            "Array<{},{}>",
            element_key(project, element, pos)?,
            len
        ));
    }
    if let Some(fields) = ty.tuple_fields() {
        let names = fields
            .iter()
            .map(|t| element_key(project, t, pos))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(format!("({})", names.join(",")));
    }
    if let Ty::Struct(s) = ty
        && let Some(Item::Struct(m, i)) = project.nominal_item(ty)
    {
        let args =
            s.0.arguments
                .iter()
                .map(|arg| element_key(project, arg, pos))
                .collect::<Result<Vec<_>, _>>()?;
        return Ok(record_key((m, i), &args));
    }
    if let Ty::Enum(e) = ty
        && let Some(Item::Enum(m, i)) = project.nominal_item(ty)
    {
        let args =
            e.0.arguments
                .iter()
                .map(|arg| element_key(project, arg, pos))
                .collect::<Result<Vec<_>, _>>()?;
        return Ok(format!("enum{}", record_key((m, i), &args)));
    }
    if let Some(t) = ty.vector_element() {
        return Ok(format!("Vec<{}>", element_key(project, &t, pos)?));
    }
    if matches!(ty, Ty::I64 | Ty::Bool | Ty::String | Ty::Null) || ty.unsigned_bits().is_some() {
        return Ok(format!("{ty:?}"));
    }
    Err(error(pos, format!("unsupported struct argument {ty:?}")))
}

fn record_key((m, i): (usize, usize), arguments: &[String]) -> String {
    format!("#{m}:{i}<{}>", arguments.join(","))
}

pub(super) fn resolve(
    project: &Project<'_>,
    owner: usize,
    ty: &TypeName,
    generics: &[&str],
    pos: Position,
) -> Result<Ty, Diagnostic> {
    let types = generics
        .iter()
        .map(|&t| (t.into(), Ty::type_parameter(t)))
        .collect();
    project.bound_type(owner, ty, &types, None, pos)
}

pub(super) fn validate(project: &Project<'_>) -> Result<(), Diagnostic> {
    for (m, module) in project.modules.iter().enumerate() {
        for (i, record) in module.file.structs.iter().enumerate() {
            if record.invariants.is_empty() && record.sequence_model.is_none() {
                continue;
            }
            project.contracts.borrow_mut().has_invariants |= !record.invariants.is_empty();
            // Check even unused declarations, before a method can assume them.
            let mut v = Verifier::new(project, m);
            let mut state = State::default();
            let value = v
                .record_input(&mut state, (m, i), None)
                .map_err(|e| e.in_file(&module.source))?;
            v.solver.labels.record("self", &value);
            v.invariants(&mut state, &value, None)
                .map_err(|e| e.in_file(&module.source))?;
            if record.sequence_model.is_some() {
                v.sequence_model(&state, &value, record.pos)?;
            }
            // Prove all projections well-defined at the declaration, even
            // if no method or client ever mentions the view.
            if v.solver.mark() != 0 {
                project
                    .contracts
                    .borrow_mut()
                    .check_invariant(project, m, record.name, record.pos, v.solver)
                    .map_err(|e| e.in_file(&module.source))?;
            }
        }
    }
    Ok(())
}

pub(super) fn vector_item(ty: &TypeName) -> Option<&TypeName> {
    if let TypeName::Applied {
        constructor,
        arguments,
    } = ty
        && constructor == "Vec"
        && let [item] = arguments.as_slice()
    {
        return Some(item);
    }
    None
}

pub(super) fn declaration(
    project: &Project<'_>,
    owner: usize,
    ty: &TypeName,
    pos: Position,
) -> Result<Option<(usize, usize)>, Diagnostic> {
    let name = match ty {
        TypeName::Named(name)
        | TypeName::Applied {
            constructor: name, ..
        } => name,
        _ => return Ok(None),
    };
    Ok(match project.type_item(owner, name, pos, None)? {
        Some(Item::Struct(m, i)) if project.modules[m].file.structs[i].refinement.is_none() => {
            let count = match ty {
                TypeName::Applied { arguments, .. } => arguments.len(),
                _ => 0,
            };
            if project.modules[m].file.structs[i].parameters.len() != count {
                return Err(error(
                    pos,
                    format!("wrong number of type arguments for {name}"),
                ));
            }
            Some((m, i))
        }
        _ => None,
    })
}

impl Record {
    pub(super) fn stores(&self, element: &str) -> bool {
        self.fields.values().any(|t| match t {
            Term::Seq(xs) => xs.element == element,
            Term::ElementOption { element: key, .. } => key == element,
            _ => false,
        })
    }

    pub(super) fn key(&self) -> String {
        let arguments = self
            .arguments
            .iter()
            .map(|a| a.element.clone())
            .collect::<Vec<_>>();
        record_key(self.decl, &arguments)
    }

    pub(super) fn element(&self) -> Option<Term> {
        let value = self.identity.clone()?;
        Some(Term::Element(self.key(), value))
    }

    pub(super) fn matches(
        &self,
        project: &Project<'_>,
        owner: usize,
        ty: &TypeName,
        f: &Function<'_>,
        scope: &mut State,
    ) -> Result<bool, Diagnostic> {
        let TypeName::Applied { arguments, .. } = ty else {
            return Ok(self.arguments.is_empty());
        };
        if arguments.len() != self.arguments.len() {
            return Ok(false);
        }
        match_parameters(
            project,
            owner,
            f,
            scope,
            arguments
                .iter()
                .zip(self.arguments.iter().map(|arg| &arg.ty)),
        )
    }
}

// Use nominal type identity even when a caller and a declaration spell
// the same record differently. Nested type arguments bind left to right.
pub(super) fn match_parameters<'t>(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
    scope: &mut State,
    arguments: impl IntoIterator<Item = (&'t TypeName, &'t Ty)>,
) -> Result<bool, Diagnostic> {
    let Some(bindings) = match_arguments(project, owner, &f.generics, arguments, f.pos)? else {
        return Ok(false);
    };
    for (name, ty) in f.generics.iter().zip(bindings) {
        if let Some(ty) = ty {
            if !scope.bind_element(name, &element_key(project, &ty, f.pos)?) {
                return Ok(false);
            }
            if matches!(ty, Ty::Struct(_)) && ty.parameter_name().is_none() {
                scope.concrete.insert((*name).into(), ty);
            }
        }
    }
    Ok(true)
}

pub(super) fn match_arguments<'t>(
    project: &Project<'_>,
    owner: usize,
    generics: &[&str],
    arguments: impl IntoIterator<Item = (&'t TypeName, &'t Ty)>,
    pos: Position,
) -> Result<Option<Vec<Option<Ty>>>, Diagnostic> {
    let types = generics
        .iter()
        .enumerate()
        .map(|(i, &t)| (t.into(), Ty::Infer(i)))
        .collect();
    let mut bindings = vec![None; generics.len()];
    for (param, actual) in arguments {
        let pattern = project.bound_type(owner, param, &types, None, pos)?;
        if !match_type(&pattern, actual, &mut bindings) {
            return Ok(None);
        }
    }
    Ok(Some(bindings))
}

impl Verifier<'_, '_> {
    // Calls, predicates and lemma applications must agree on the type
    // of a sequence, including the module of any record it contains.
    pub(super) fn match_sequence_item(
        &self,
        owner: usize,
        f: &Function<'_>,
        scope: &mut State,
        item: &TypeName,
        element: &str,
    ) -> Result<bool, Diagnostic> {
        if let TypeName::Named(t) = item
            && f.generics.contains(&t.as_str())
        {
            return Ok(scope.bind_element(t, element));
        }
        if let Some(actual) = self.solver.views.layout(element) {
            return match_parameters(self.project, owner, f, scope, [(item, actual)]);
        }
        Ok(matches!(item, TypeName::Named(t) if t == element &&
            (bound::scalar(t) || float::format(t).is_some())))
    }

    pub(super) fn parameter_type(&self, f: &Function<'_>, ty: &TypeName) -> Result<Ty, Diagnostic> {
        let generics: &[&str] = match self.method {
            Some(FunctionId::Override(m, b, _)) => {
                &self.project.modules[m].file.implementations[b].generics
            }
            Some(FunctionId::Inherent(m, b, _)) => {
                &self.project.modules[m].file.inherent[b].generics
            }
            _ => &[],
        };
        let params = [generics, &f.generics].concat();
        resolve(self.project, self.owner, ty, &params, f.pos)
    }

    pub(super) fn parameter(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
        p: &Parameter<'_>,
    ) -> Result<Term, Diagnostic> {
        let ty =
            p.ty.as_ref()
                .ok_or_else(|| error(f.pos, "contract needs input types"))?;
        let receiver;
        let ty = if p.name == "self" && matches!(ty, TypeName::Named(n) if n == "Self") {
            let session = self.project.contracts.borrow();
            let method = session
                .methods
                .get(&(self.owner, f.pos))
                .ok_or_else(|| error(f.pos, "expected a method receiver"))?;
            self.method = Some(method.definition);
            if let crate::modules::FunctionId::Default(id, _) = method.definition {
                drop(session);
                return self.default_receiver(s, f, id);
            }
            receiver = method.receiver.clone();
            &receiver
        } else {
            ty
        };
        if let Some(item) = vector_item(ty)
            && !item.any_name(&|n| n.starts_with("Self::"))
            && !matches!(item, TypeName::Named(n) if f.generics.contains(&n.as_str()))
            && (declaration(self.project, self.owner, item, f.pos)?.is_some()
                || self.custom_enum(item, f.pos)?)
        {
            let item = self.parameter_type(f, item)?;
            let element = self.solver.views.register(self.project, &item, f.pos)?;
            return Ok(self.sequence_input(s, element));
        }
        let value = self.signature_input(s, ty, f.pos);
        if value.is_err()
            && let TypeName::Named(n) = ty
            && let Some(Term::Record(r)) = s.vars.get("self")
            && r.arguments.iter().any(|a| a.element == *n)
            && r.stores(n)
        {
            return Ok(Term::Element(n.clone(), self.solver.fresh(Sort::Int)));
        }
        if value.is_err()
            && let TypeName::Named(n) = ty
            && f.generics.contains(&n.as_str())
            && (p.reference || p.mutable)
            && let Some(receiver) = self.bound_parameter(s, f, n)?
        {
            return Ok(receiver);
        }
        if value.is_err()
            && !p.mutable
            && let TypeName::Named(n) = ty
            && (f.generics.contains(&n.as_str())
                || bound::element_parameter(self.project, self.owner, f, n)?
                || matches!(self.method, Some(FunctionId::Override(m, b, _))
                    if self.project.modules[m].file.implementations[b].generics.contains(&n.as_str())))
        {
            return Ok(Term::Element(n.clone(), self.solver.fresh(Sort::Int)));
        }
        if value.is_err()
            && !matches!(ty, TypeName::Named(n) if f.generics.contains(&n.as_str()))
            && let Some(decl) = declaration(self.project, self.owner, ty, f.pos)?
        {
            let ty = self.model_type(s, f, ty)?;
            // A specialized impl stores a whole Entry just as its generic
            // counterpart stores a T. Keep its identity for push and insert.
            if self.method.is_some()
                && !p.mutable
                && !p.reference
                && let Some(Term::Record(r)) = s.vars.get("self")
            {
                let key = element_key(self.project, &ty, f.pos)?;
                if r.stores(&key) {
                    return Ok(Term::Element(key, self.solver.fresh(Sort::Int)));
                }
            }
            // A standalone function may take the item before the vector.
            // Keep the record snapshot for checking its invariants and
            // literal argument facts, and its identity for writes.
            if !p.reference && !p.mutable {
                if s.elements.iter().any(|(name, key)| {
                    name.ends_with("::Item") && self.solver.views.layout(key) == Some(&ty)
                }) {
                    let id = self.solver.fresh(Sort::Int);
                    return self.projected_record(&ty, id, f.pos);
                }
                for other in f.parameters.iter().filter(|q| q.mutable) {
                    if let Some(item) = other.ty.as_ref().and_then(vector_item)
                        && !item.any_name(&|n| n.starts_with("Self::"))
                        && declaration(self.project, self.owner, item, f.pos)? == Some(decl)
                        && self.parameter_type(f, item)? == ty
                    {
                        self.solver.views.register(self.project, &ty, f.pos)?;
                        let id = self.solver.fresh(Sort::Int);
                        return self.projected_record(&ty, id, f.pos);
                    }
                }
            }
            return self.record_input(s, decl, Some(&ty));
        }
        if value.is_err() && self.custom_enum(ty, f.pos)? {
            let layout = self.model_type(s, f, ty)?;
            return self.data_input(s, &layout, f.pos);
        }
        value
    }

    pub(super) fn record_input(
        &mut self,
        s: &mut State,
        decl: (usize, usize),
        source: Option<&Ty>,
    ) -> Result<Term, Diagnostic> {
        self.record_snapshot(s, decl, source, false)
    }

    pub(super) fn record_snapshot(
        &mut self,
        s: &mut State,
        decl: (usize, usize),
        source: Option<&Ty>,
        comparison: bool,
    ) -> Result<Term, Diagnostic> {
        let record = &self.project.modules[decl.0].file.structs[decl.1];
        let layout = match source {
            Some(Ty::Struct(r)) => r.clone(),
            Some(_) => return Err(error(record.pos, "expected a record type")),
            None => self.project.record_type(
                decl.0,
                decl.1,
                record
                    .parameters
                    .iter()
                    .map(|t| Ty::type_parameter(t))
                    .collect(),
                &mut vec![],
            )?,
        };
        let arguments = record_arguments(self.project, &layout.0.arguments, record.pos)?;
        let mut fields = Env::new();
        let owner = std::mem::replace(&mut self.owner, decl.0);
        for ((name, ty, pos), field) in record.fields.iter().zip(&layout.0.fields) {
            // Look up the instantiated field, including nested parameters
            // and concrete Vec<Entry> fields declared in another module.
            let value = if comparison {
                // Use the instantiated type, including renamed parameters.
                // Nested comparisons see one identity per field, never the
                // representation hidden behind that field's LawfulEq.
                let key = element_key(self.project, &field.ty, *pos)?;
                if matches!(field.ty, Ty::Struct(_)) {
                    self.equality_types.insert(key.clone());
                    Term::Element(key, self.solver.fresh(Sort::Int))
                } else {
                    self.input(s, &TypeName::Named(key), *pos)?
                }
            } else if let Some(t) = field.ty.vector_element()
                && (matches!(t, Ty::Struct(_) | Ty::Enum(_))
                    || ty.any_name(&|n| record.parameters.contains(&n)))
            {
                let element = self.solver.views.register(self.project, &t, *pos)?;
                self.sequence_input(s, element)
            } else if matches!(field.ty, Ty::Struct(_) | Ty::Enum(_) | Ty::Null) {
                self.data_input(s, &field.ty, *pos)?
            } else if ty.any_name(&|n| record.parameters.contains(&n)) {
                let key = element_key(self.project, &field.ty, *pos)?;
                self.input(s, &TypeName::Named(key), *pos)?
            } else {
                self.input(s, ty, *pos)?
            };
            fields.insert(name.clone(), value);
        }
        self.owner = owner;
        Ok(Term::Record(Box::new(Record {
            decl,
            arguments,
            fields,
            identity: None,
        })))
    }

    // Only the type's own fields are in scope. At entry the invariant is
    // available by induction. At each construction or write it is a goal.
    pub(super) fn invariants(
        &mut self,
        s: &mut State,
        value: &Term,
        at: Option<Position>,
    ) -> Result<(), Diagnostic> {
        let Term::Record(r) = value else {
            unreachable!()
        };
        let (m, i) = r.decl;
        let clauses = &self.project.modules[m].file.structs[i].invariants;
        if clauses.is_empty() {
            return Ok(());
        }
        if self.invariant_stack.contains(&r.decl) {
            return Err(error(clauses[0].pos, "recursive struct invariant"));
        }
        self.invariant_stack.push(r.decl);
        let owner = std::mem::replace(&mut self.owner, m);
        let old = std::mem::take(&mut self.old);
        let mut scope = s.scope();
        scope.vars.insert("self".into(), value.clone());
        for clause in clauses {
            let start = self.solver.mark();
            let goal = self.clause(&scope, clause)?;
            let origin = at.map(|pos| {
                let id = self.solver.prove(s, pos, "struct invariant", &goal);
                self.solver.site(start, pos, "struct invariant");
                Origin::Goal(id)
            });
            // The next invariant may use a slice whose bounds follow from
            // this clause. Its own conclusion cannot justify those bounds.
            scope.assume(goal.clone(), origin);
            s.assume(goal, origin);
        }
        self.owner = owner;
        self.old = old;
        self.invariant_stack.pop();
        Ok(())
    }

    pub(super) fn record_field(
        &self,
        record: &Record,
        name: &str,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        self.project.check_public_fields(
            self.owner,
            record.decl.0,
            record.decl.1,
            Some(name),
            pos,
        )?;
        record
            .fields
            .get(name)
            .cloned()
            .ok_or_else(|| error(pos, format!("unknown field {name}")))
    }

    pub(super) fn assign_field(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        base: &str,
        field: &str,
        mut value: Term,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !f.parameters.iter().any(|p| p.name == base && p.mutable) {
            return Err(error(
                pos,
                "verified field writes require a mutable parameter",
            ));
        }
        let Some(Term::Record(record)) = s.vars.get_mut(base) else {
            return Err(error(pos, "expected a struct receiver"));
        };
        let previous = self.record_field(record, field, pos)?;
        previous.same_sort(&value, pos)?;
        self.solver.share(&mut value);
        record.fields.insert(field.into(), value);
        let (m, i) = record.decl;
        if !self.project.modules[m].file.structs[i]
            .invariants
            .is_empty()
        {
            if base == "self" && self.method.is_some() {
                s.dirty = Some(pos);
            } else {
                let current = s.get(base, pos)?;
                self.invariants(s, &current, Some(pos))?;
            }
            self.checked.record_writes.insert((pos, m, i));
        }
        Ok(())
    }

    pub(super) fn restore_receiver(&mut self, s: &mut State) -> Result<(), Diagnostic> {
        if let Some(pos) = s.dirty.take() {
            let current = s.get("self", pos)?;
            self.invariants(s, &current, Some(pos))?;
        }
        Ok(())
    }

    // Only retain length expressions that are identical on every exit.
    // The contents of the field can be completely different after a loop.
    pub(super) fn record_length_effects(&mut self, f: &Function<'_>, s: &State) {
        let mut effects = HashMap::new();
        for p in f.parameters.iter().filter(|p| p.mutable) {
            let (Some(Term::Record(before)), Some(Term::Record(after))) =
                (self.old.get(p.name), s.vars.get(p.name))
            else {
                continue;
            };
            for (field, value) in &before.fields {
                let (Term::Seq(a), Some(Term::Seq(b))) = (value, after.fields.get(field)) else {
                    continue;
                };
                let change = if b.len == a.len {
                    LengthChange::Same
                } else if b.len == a.len.plus(1) {
                    LengthChange::Push
                } else {
                    continue;
                };
                effects.insert((p.name.into(), field.clone()), change);
            }
        }
        if let Some(prior) = &mut self.checked.field_lengths {
            prior.retain(|key, change| effects.get(key) == Some(change));
        } else {
            self.checked.field_lengths = Some(effects);
        }
    }
}

impl Compiler<'_, '_> {
    // A loop may carry the entire receiver in one block argument. Record
    // only concrete lengths on the new SSA value, never element facts.
    pub(in crate::check) fn track_field_lengths(
        &mut self,
        owner: usize,
        f: &Function<'_>,
        param: &str,
        input: usize,
        output: usize,
    ) {
        let session = self.project.contracts.borrow();
        // A shared default only knows the trait's operations. After
        // specialization we can recover a field length at a conditional
        // write-back if every incoming record has the same known length.
        if matches!(
            session.methods.get(&(owner, f.pos)).map(|m| m.definition),
            Some(FunctionId::Default(..))
        ) && let Instruction::BlockArgument(slot) = self.steps[output].instruction
            && let Ty::Struct(ty) = &self.steps[output].ty
        {
            let incoming = self.all_predecessors();
            let edges = &incoming[self.steps[output].block];
            let mut known = HashMap::new();
            for field in &ty.0.fields {
                if field.ty.vector_element().is_none() {
                    continue;
                }
                let length = |edge: &&[usize]| {
                    let &source = edge.get(slot)?;
                    if source >= output {
                        return None;
                    }
                    self.projected_length(source, Some(&field.name))
                };
                let mut lengths = edges.iter().map(length);
                if let Some(Some(n)) = lengths.next()
                    && lengths.all(|next| next == Some(n))
                {
                    known.insert(field.name.clone(), n);
                }
            }
            if !known.is_empty() {
                self.vector_field_lengths
                    .entry(output)
                    .or_default()
                    .extend(known);
            }
        }
        let Some(effects) = session
            .verified(owner, f)
            .and_then(|v| v.field_lengths.as_ref())
        else {
            return;
        };
        for ((base, field), change) in effects {
            if base != param {
                continue;
            }
            let Some(len) = self.projected_length(input, Some(field)) else {
                continue;
            };
            let len = match change {
                LengthChange::Same => len,
                LengthChange::Push => {
                    let Some(len) = len.checked_add(1) else {
                        continue;
                    };
                    len
                }
                LengthChange::Pop => len.saturating_sub(1),
            };
            self.vector_field_lengths
                .entry(output)
                .or_default()
                .insert(field.clone(), len);
        }
    }

    pub(super) fn record_argument(
        &self,
        id: usize,
        record: &Record,
        arg: usize,
        value: &V,
        facts: &mut Vec<V>,
    ) {
        let first = self.first_local_step();
        let actual = self.projection_origin_since(arg, vec![], first);
        if actual.0 < first {
            return;
        }
        for (field, term) in &record.fields {
            if let Term::Int(x) = term
                && self.projection_origin_since(id, vec![OriginPart::Field(field.clone())], first)
                    == actual
            {
                facts.push(x.eqv(value));
            }
        }
    }

    pub(in crate::check) fn check_record_invariant(
        &self,
        module: usize,
        id: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !self.project.contracts.borrow().has_invariants {
            return Ok(());
        }
        let Some(Item::Struct(m, i)) = self.project.nominal_item(&self.steps[id].ty) else {
            return Ok(());
        };
        let decl = &self.project.modules[m].file.structs[i];
        if decl.invariants.is_empty() {
            return Ok(());
        }
        // A universal proof of this write has branch and entry facts that
        // are no longer available during concrete method lowering.
        if let Some(frame) = self.calls.last().and_then(|frame| frame.function)
            && let (owner, f) = self.project.function(frame)
            && owner == module
            && self
                .project
                .contracts
                .borrow()
                .verified(owner, f)
                .is_some_and(|v| v.record_writes.contains(&(pos, m, i)))
        {
            return Ok(());
        }
        let mut v = Verifier::new(self.project, m);
        let mut s = State::default();
        let value = v.record_input(&mut s, (m, i), None)?;
        v.solver.labels.record("self", &value);
        let Term::Record(record) = &value else {
            unreachable!()
        };
        self.record_facts(id, record, &mut s, pos)?;
        v.invariants(&mut s, &value, Some(pos))?;
        self.project.contracts.borrow_mut().check_invariant(
            self.project,
            module,
            decl.name,
            pos,
            v.solver,
        )
    }

    // Follow the current SSA projection through constructors and field
    // replacements. Never import facts from a different call frame.
    pub(super) fn record_facts(
        &self,
        id: usize,
        record: &Record,
        s: &mut State,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let (m, i) = record.decl;
        if self.project.nominal_item(&self.steps[id].ty) != Some(Item::Struct(m, i)) {
            return Err(error(pos, "contract receiver type mismatch"));
        }
        let first = self.first_local_step();
        for (name, term) in &record.fields {
            if let Term::Seq(xs) = term {
                if let Some(len) = self.projected_length(id, Some(name)) {
                    s.facts.push(xs.len.eqv(len));
                }
                continue;
            }
            let (origin, path) =
                self.projection_origin_since(id, vec![OriginPart::Field(name.clone())], first);
            if origin < first {
                continue;
            }
            if path.is_empty() && matches!(term, Term::Record(_) | Term::Enum(_) | Term::Tuple(_)) {
                self.aggregate_facts(origin, term, &mut s.facts);
                continue;
            }
            if path.is_empty()
                && matches!(
                    term,
                    Term::CheckedInt { .. } | Term::Outcome { .. } | Term::ElementOption { .. }
                )
            {
                self.constructor_facts(origin, term, &mut s.facts);
                continue;
            }
            let literal = match (&self.steps[origin].instruction, path.as_slice()) {
                (Instruction::Literal(v), []) => Some(v),
                (Instruction::Literal(Value::Struct(ty, values)), [OriginPart::Field(key)]) => {
                    ty.0.fields
                        .iter()
                        .position(|f| f.name == *key)
                        .map(|k| &values.0[k])
                }
                _ => None,
            };
            let fact = match (term, literal) {
                (Term::Int(x), Some(Value::I64(n))) => x.eqv(*n),
                (Term::Word(t, x), Some(n))
                    if *t == n.ty()
                        && let Some(n) = n.unsigned() =>
                {
                    x.eqv(i128::from(n))
                }
                (Term::Bool(x), Some(Value::Bool(b))) => x.eqv(V::boolean(*b)),
                (Term::Int(x), _) if path.is_empty() => {
                    let (lo, hi) = self.bounds(origin, 8);
                    x.between(lo, hi)
                }
                _ => continue,
            };
            s.facts.push(fact);
        }
        Ok(())
    }
}
