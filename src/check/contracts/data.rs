//! Finite user-defined data. Each enum has one tag and a separate tuple
//! per variant. Only the tuple selected by the tag is observable.
use super::*;
use crate::{
    modules::Item,
    parser::{Argument, MatchArm},
};

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub(super) struct Enumeration {
    pub decl: (usize, usize),
    pub arguments: Vec<record::Argument>,
    pub tag: V,
    pub variants: Vec<Vec<Term>>,
}

impl Term {
    pub(super) fn nominal(&self) -> Option<(Item, &[record::Argument])> {
        match self {
            Term::Record(r) => Some((Item::Struct(r.decl.0, r.decl.1), &r.arguments)),
            Term::Enum(e) => Some((Item::Enum(e.decl.0, e.decl.1), &e.arguments)),
            _ => None,
        }
    }

    pub(super) fn nominal_type(
        &self,
        project: &crate::modules::Project<'_>,
        at: Position,
    ) -> Result<Ty, Diagnostic> {
        let (item, args) = self
            .nominal()
            .ok_or_else(|| error(at, "expected a struct or enum"))?;
        let args = args.iter().map(|arg| arg.ty.clone()).collect();
        match item {
            Item::Struct(m, i) => Ok(Ty::Struct(project.record_type(m, i, args, &mut vec![])?)),
            Item::Enum(m, i) => Ok(Ty::Enum(project.enum_type(m, i, args, &mut vec![])?)),
            _ => unreachable!(),
        }
    }

    // Only a constant that fits can acquire the width of an unsigned field.
    fn initialize(&mut self, mut value: Term, pos: Position) -> Result<(), Diagnostic> {
        value.resolve_constructor(Some(self), &None, pos)?;
        if let (Term::Word(ty, _), Term::Int(n)) = (&*self, &value)
            && let airr_proof_ir::vc::Node::Int(i) = n.node()
            && (0..=machine::max(ty)).contains(i)
        {
            value = Term::Word(ty.clone(), n.clone());
        }
        self.same_sort(&value, pos)?;
        *self = value;
        Ok(())
    }
}

impl State {
    // Keep a type argument rigid in a universal proof. A direct call may
    // instead bind it to a scalar or to the caller's own type parameter.
    pub(super) fn type_bindings(&self) -> HashMap<String, Ty> {
        let mut types: HashMap<_, _> = self.concrete.clone().into_iter().collect();
        for (name, element) in &self.elements {
            types
                .entry(name.clone())
                .or_insert_with(|| match element.as_str() {
                    "bool" => Ty::Bool,
                    "i64" => Ty::I64,
                    n => machine::unsigned(n).unwrap_or_else(|| Ty::type_parameter(n)),
                });
        }
        types
    }
}

impl Verifier<'_, '_> {
    // At entry a nested record is valid only on paths on which it exists.
    // Never use the invariant of an inactive variant to prove a goal.
    pub(super) fn entry_invariants(
        &mut self,
        s: &mut State,
        term: &Term,
    ) -> Result<(), Diagnostic> {
        match term {
            Term::Record(r) => {
                for field in r.fields.values() {
                    self.entry_invariants(s, field)?;
                }
                self.invariants(s, term, None)?;
            }
            Term::Enum(e) => {
                for (tag, fields) in e.variants.iter().enumerate() {
                    if !fields.iter().any(|f| f.nominal().is_some()) {
                        continue;
                    }
                    let mut edge = s.scope();
                    let guard = e.tag.eqv(tag);
                    edge.facts.push(guard.clone());
                    let first = edge.facts.len();
                    for field in fields {
                        self.entry_invariants(&mut edge, field)?;
                    }
                    for fact in &edge.facts[first..] {
                        s.assume(guard.implies(fact), None);
                    }
                }
            }
            _ => (),
        }
        Ok(())
    }

    pub(super) fn custom_enum(&self, ty: &TypeName, pos: Position) -> Result<bool, Diagnostic> {
        let name = match ty {
            TypeName::Named(n) | TypeName::Applied { constructor: n, .. } => n,
            _ => return Ok(false),
        };
        Ok(
            matches!(self.project.type_item(self.owner, name, pos, None)?,
            Some(Item::Enum(m,i)) if !self.project.is_standard(m)
                && self.project.modules[m].file.enums[i].successor.is_none()),
        )
    }

    pub(super) fn result_input(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
        ty: &TypeName,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let value = self.signature_input(s, ty, pos);
        if value.is_err()
            && let TypeName::Named(n) = ty
            && f.generics.contains(&n.as_str())
        {
            return Ok(Term::Element(n.clone(), self.solver.fresh(Sort::Int)));
        }
        if value.is_err()
            && (record::declaration(self.project, self.owner, ty, pos)?.is_some()
                || self.custom_enum(ty, pos)?)
        {
            let layout = self.model_type(s, f, ty)?;
            return self.data_input(s, &layout, pos);
        }
        value
    }

    pub(super) fn model_type(
        &self,
        s: &State,
        f: &Function<'_>,
        ty: &TypeName,
    ) -> Result<Ty, Diagnostic> {
        if self.method.is_none() && !f.generics.is_empty() {
            self.project
                .bound_type(self.owner, ty, &s.type_bindings(), None, f.pos)
        } else {
            self.parameter_type(f, ty)
        }
    }

    pub(super) fn data_input(
        &mut self,
        s: &mut State,
        ty: &Ty,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        if let Some(name) = ty.parameter_name() {
            return Ok(Term::Element(name.into(), self.solver.fresh(Sort::Int)));
        }
        if let Some(element) = ty.vector_element() {
            let key = self.solver.views.register(self.project, &element, pos)?;
            return Ok(self.sequence_input(s, key));
        }
        if let Some((element, len)) = ty.array_parts() {
            let key = self.solver.views.register(self.project, element, pos)?;
            return Ok(self.sequence_with_length(s, key, len.into()));
        }
        if let Ty::Struct(t) = ty
            && t.is_tuple()
        {
            let fields =
                t.0.fields
                    .iter()
                    .map(|f| self.data_input(s, &f.ty, pos))
                    .collect::<Result<_, _>>()?;
            return Term::tuple(fields, pos);
        }
        if let Some(shape) = self.field_choice(ty, pos)? {
            return Ok(self.solver.fresh_choice(&mut s.facts, shape));
        }
        match (self.project.nominal_item(ty), ty) {
            (Some(Item::Struct(m, i)), _)
                if self.project.modules[m].file.structs[i].refinement.is_none() =>
            {
                self.record_input(s, (m, i), Some(ty))
            }
            (Some(Item::Enum(m, i)), Ty::Enum(layout))
                if !self.project.is_standard(m) && !layout.0.variants.is_empty() =>
            {
                let tag = self.solver.fresh(Sort::Int);
                s.facts.push(tag.between(0, layout.0.variants.len() - 1));
                let variants = layout
                    .0
                    .variants
                    .iter()
                    .map(|v| {
                        v.fields
                            .iter()
                            .map(|field| self.data_input(s, field, pos))
                            .collect()
                    })
                    .collect::<Result<_, _>>()?;
                Ok(Term::Enum(Box::new(Enumeration {
                    decl: (m, i),
                    arguments: record::record_arguments(self.project, &layout.0.arguments, pos)?,
                    tag,
                    variants,
                })))
            }
            (_, Ty::Null) => Ok(Term::Unit),
            _ if self.sample
                && let Some(fmt) = float::width(ty) =>
            {
                Ok(self.solver.fresh_float(fmt, &mut s.facts))
            }
            _ if ty.integer_bits().is_some() || *ty == Ty::Bool => {
                self.input(s, &TypeName::Named(format!("{ty:?}")), pos)
            }
            _ => Err(error(
                pos,
                format!("unsupported contract field type {ty:?}"),
            )),
        }
    }

    // The ordinary resolver supplies declaration identity, visibility and
    // substituted field types. A template's fresh symbols never become
    // assumptions about a constructor's actual arguments.
    pub(super) fn construct_data(
        &mut self,
        s: &State,
        item: Item,
        types: &[TypeName],
        arguments: &[Argument<'_>],
        args: Vec<Term>,
        hint: Option<&TypeName>,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let bad = || error(pos, "expected a constructor matching the declared fields");
        let (decl, arity) = match item {
            Item::Struct(m, i) => {
                let def = &self.project.modules[m].file.structs[i];
                if def.refinement.is_some()
                    || def.proof_field.is_some()
                    || def.fields.len() != args.len()
                    || arguments
                        .iter()
                        .any(|arg| arg.label.is_some() == def.positional)
                {
                    return Err(bad());
                }
                self.project
                    .check_public_fields(self.owner, m, i, None, pos)?;
                (item, def.parameters.len())
            }
            Item::Variant(m, i, _) => (
                Item::Enum(m, i),
                self.project.modules[m].file.enums[i].parameters.len(),
            ),
            _ => return Err(bad()),
        };
        let types = match hint {
            Some(TypeName::Applied {
                constructor,
                arguments,
            }) if types.is_empty()
                && arity > 0
                && self.project.type_item(self.owner, constructor, pos, None)? == Some(decl) =>
            {
                arguments.as_slice()
            }
            _ => types,
        };
        let params = if types.len() == arity {
            types
                .iter()
                .map(|ty| {
                    self.project
                        .bound_type(self.owner, ty, &s.type_bindings(), None, pos)
                })
                .collect::<Result<Vec<_>, _>>()?
        } else if types.is_empty()
            && let Some((_, params)) = s
                .vars
                .get("result")
                .and_then(Term::nominal)
                .filter(|(id, _)| *id == decl)
        {
            params.iter().map(|arg| arg.ty.clone()).collect()
        } else {
            return Err(error(pos, "expected concrete constructor type arguments"));
        };
        let ty = match item {
            Item::Struct(m, i) => {
                Ty::Struct(self.project.record_type(m, i, params, &mut vec![])?)
            }
            Item::Variant(m, i, _) => {
                Ty::Enum(self.project.enum_type(m, i, params, &mut vec![])?)
            }
            _ => unreachable!(),
        };
        let mut result = self.data_input(&mut State::default(), &ty, pos)?;
        match (&mut result, item) {
            (Term::Record(record), Item::Struct(m, i)) => {
                let def = &self.project.modules[m].file.structs[i];
                let mut seen = HashSet::new();
                for (j, (arg, value)) in arguments.iter().zip(args).enumerate() {
                    let name = arg.label.unwrap_or(&def.fields[j].0);
                    if !seen.insert(name) {
                        return Err(bad());
                    }
                    record
                        .fields
                        .get_mut(name)
                        .ok_or_else(bad)?
                        .initialize(value, pos)?;
                }
                self.invariants(&mut s.clone(), &result, Some(pos))?;
            }
            (Term::Enum(e), Item::Variant(_, _, tag)) => {
                let fields = &mut e.variants[tag];
                if fields.len() != args.len() || arguments.iter().any(|a| a.label.is_some()) {
                    return Err(bad());
                }
                e.tag = V::from(tag);
                for (field, value) in fields.iter_mut().zip(args) {
                    field.initialize(value, pos)?;
                }
            }
            _ => return Err(bad()),
        }
        Ok(result)
    }

    pub(super) fn enum_match(
        &mut self,
        s: &State,
        arms: &[MatchArm<'_>],
        value: &Enumeration,
        logic: bool,
        target: Option<&Term>,
        result: Option<&TypeName>,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let bad = || {
            error(
                pos,
                "expected an exhaustive enum match with distinct variants",
            )
        };
        let mut seen = HashSet::new();
        let mut branches = Vec::new();
        let mut remaining = V::boolean(true);
        for (index, arm) in arms.iter().enumerate() {
            if !arm.null_fields.is_empty() {
                return Err(bad());
            }
            let mut edge = s.clone();
            let guard = if arm.variant == "_"
                && index + 1 == arms.len()
                && arm.bindings.is_empty()
                && seen.len() < value.variants.len()
            {
                remaining.clone()
            } else {
                let Some(Item::Variant(m, i, tag)) =
                    self.project
                        .resolve_item(self.owner, &arm.variant, arm.pos, None)?
                else {
                    return Err(bad());
                };
                if (m, i) != value.decl
                    || !seen.insert(tag)
                    || arm.bindings.len() != value.variants[tag].len()
                {
                    return Err(bad());
                }
                for (&name, field) in arm.bindings.iter().zip(&value.variants[tag]) {
                    if name != "_" && edge.vars.insert(name.into(), field.clone()).is_some() {
                        return Err(error(arm.pos, "match pattern shadows a binding"));
                    }
                }
                let hit = value.tag.eqv(tag);
                remaining = remaining.and(hit.not());
                hit
            };
            let term = self.match_arm(edge, arm, &guard, logic, target, result)?;
            branches.push((guard, term));
        }
        if seen.len() != value.variants.len() && !arms.last().is_some_and(|arm| arm.variant == "_")
        {
            return Err(bad());
        }
        let (_, mut result) = branches.pop().ok_or_else(bad)?;
        for (guard, branch) in branches.into_iter().rev() {
            result = body::join(&guard, &branch, &result, pos)?;
        }
        Ok(result)
    }
}
