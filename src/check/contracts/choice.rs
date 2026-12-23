//! Option and Result values are tagged unions. A payload is meaningful
//! only under its matching guard. Propagation checks the whole failure exit
//! before adding the success guard to the continuation.
use super::*;
use crate::modules::Item;

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Constructor {
    None,
    Ok(Ty, V),
    Err(Ty, V),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Shape {
    Integers(Ty, Option<Ty>),
    Element(String),
}

impl Shape {
    // Independent inputs and indexed fields use the same representation.
    // An indexed field reads each component from its own column.
    pub(super) fn term(self, tag: V, mut read: impl FnMut(&str, Option<&Ty>) -> V) -> Term {
        match self {
            Self::Integers(ty, Some(err_ty)) => Term::Outcome {
                value: read("value", Some(&ty)),
                error: read("error", Some(&err_ty)),
                ty,
                err_ty,
                ok: tag,
            },
            Self::Integers(ty, None) => Term::CheckedInt {
                value: read("value", Some(&ty)),
                ty,
                some: tag,
            },
            Self::Element(element) => Term::ElementOption {
                value: read("value", None),
                element,
                some: tag,
            },
        }
    }
}

impl Compiler<'_, '_> {
    // At an ordinary AirR call only a local constructor establishes its
    // tag. Never give the inactive field a value from the active one.
    pub(super) fn constructor_facts(&self, id: usize, term: &Term, facts: &mut Vec<V>) {
        if id < self.first_local_step() {
            return;
        }
        let Instruction::Apply(Operator::Variant(layout, tag), args) = &self.steps[id].instruction
        else {
            return;
        };
        let (guard, hit, payload) = match (term, layout.0.variants[*tag].name.as_str()) {
            (Term::CheckedInt { some, value, .. }, "Some") => (some, true, value),
            (Term::CheckedInt { some, .. } | Term::ElementOption { some, .. }, "None") => {
                facts.push(some.not());
                return;
            }
            (
                Term::ElementOption {
                    some,
                    value,
                    element,
                },
                "Some",
            ) => {
                facts.push(some.clone());
                if element == "bool"
                    && let [arg] = args.as_slice()
                    && let Instruction::Literal(Value::Bool(b)) =
                        &self.steps[self.original_id(*arg)].instruction
                {
                    facts.push(value.eqv(i64::from(*b)));
                }
                return;
            }
            (Term::Outcome { ok, value, .. }, "Ok") => (ok, true, value),
            (Term::Outcome { ok, error, .. }, "Err") => (ok, false, error),
            _ => return,
        };
        let [arg] = args.as_slice() else { return };
        facts.push(if hit { guard.clone() } else { guard.not() });
        if self.steps[*arg].ty == Ty::I64 {
            let (lo, hi) = self.bounds(*arg, 8);
            facts.push(payload.between(lo, hi));
        } else if let Instruction::Literal(v) = &self.steps[self.original_id(*arg)].instruction
            && let Some(n) = v.unsigned()
        {
            facts.push(payload.eqv(i128::from(n)));
        }
    }
}

impl Term {
    // Keep an opaque element identity from standing in for a scalar field.
    pub(super) fn matches_type(&self, ty: &TypeName) -> bool {
        match (ty, self) {
            (TypeName::Named(n), Self::Unit) => n == "Null",
            (TypeName::Named(n), Self::Bool(_)) => n == "bool",
            (TypeName::Named(n), Self::Int(_)) => n == "i64",
            (TypeName::Named(n), Self::Float(fmt, ..)) => n == fmt.name(),
            (TypeName::Named(n), Self::Word(t, _)) => machine::unsigned(n).as_ref() == Some(t),
            (TypeName::Tuple(types), Self::Tuple(fields)) => {
                types.len() == fields.len()
                    && fields
                        .iter()
                        .zip(types)
                        .all(|(field, ty)| field.matches_type(ty))
            }
            (_, Self::Seq(xs)) => sequence::result_type(ty).is_some_and(|(element, length)| {
                xs.element == element && length.is_none_or(|n| xs.len == V::from(n))
            }),
            _ => false,
        }
    }

    // None has no payload type. Ok and Err supply just one of the two.
    // A field or equality operand takes precedence over the return type.
    pub(super) fn resolve_constructor(
        &mut self,
        context: Option<&Term>,
        output: &Option<Shape>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let Self::Constructor(ctor) = self else {
            return Ok(());
        };
        let expected = context.and_then(Term::choice).or_else(|| output.clone());
        *self = match (ctor, expected) {
            (Constructor::None, Some(Shape::Element(element))) => Self::ElementOption {
                element,
                some: V::boolean(false),
                value: 0.into(),
            },
            (Constructor::None, Some(Shape::Integers(ty, None))) => Self::CheckedInt {
                ty,
                some: V::boolean(false),
                value: 0.into(),
            },
            (Constructor::Ok(actual, v), Some(Shape::Integers(ty, Some(err_ty))))
                if *actual == ty =>
            {
                Self::Outcome {
                    ty,
                    err_ty,
                    ok: V::boolean(true),
                    value: v.clone(),
                    error: 0.into(),
                }
            }
            (Constructor::Err(actual, v), Some(Shape::Integers(ty, Some(err_ty))))
                if *actual == err_ty =>
            {
                Self::Outcome {
                    ty,
                    err_ty,
                    ok: V::boolean(false),
                    value: 0.into(),
                    error: v.clone(),
                }
            }
            _ => {
                return Err(error(
                    pos,
                    "expected a standard Option or Result constructor matching the target type",
                ));
            }
        };
        Ok(())
    }

    pub(super) fn option_parts(&self) -> Option<(&V, Self)> {
        match self {
            Self::CheckedInt { some, ty, value } => {
                Some((some, machine::result(ty, value.clone())))
            }
            Self::ElementOption {
                element,
                some,
                value,
            } => {
                let hit = if element == "bool" {
                    Self::Bool(value.eqv(1))
                } else {
                    Self::Element(element.clone(), value.clone())
                };
                Some((some, hit))
            }
            _ => None,
        }
    }

    pub(super) fn choice(&self) -> Option<Shape> {
        match self {
            Self::CheckedInt { ty, .. } => Some(Shape::Integers(ty.clone(), None)),
            Self::Outcome { ty, err_ty, .. } => {
                Some(Shape::Integers(ty.clone(), Some(err_ty.clone())))
            }
            Self::ElementOption { element, .. } => Some(Shape::Element(element.clone())),
            _ => None,
        }
    }

    // Called after same_sort. Inactive payloads are unconstrained, including
    // the value of a failed checked arithmetic operation.
    pub(super) fn choice_equality(&self, other: &Self) -> Option<V> {
        fn parts(t: &Term) -> Option<(&V, &V, Option<&V>)> {
            match t {
                Term::CheckedInt { some, value, .. } | Term::ElementOption { some, value, .. } => {
                    Some((some, value, None))
                }
                Term::Outcome {
                    ok, value, error, ..
                } => Some((ok, value, Some(error))),
                _ => None,
            }
        }
        let (tag, x, e) = parts(self)?;
        let (other_tag, y, f) = parts(other)?;
        // Boolean cells use the same test as match and unwrap_or.
        let values = if matches!(self, Self::ElementOption { element, .. } if element == "bool") {
            x.eqv(1).eqv(y.eqv(1))
        } else {
            x.eqv(y)
        };
        let equal = tag.eqv(other_tag).and(tag.implies(values));
        Some(match (e, f) {
            (Some(e), Some(f)) => equal.and(tag.not().implies(e.eqv(f))),
            _ => equal,
        })
    }
}

impl Solver {
    pub(super) fn fresh_choice(&mut self, facts: &mut Vec<V>, shape: Shape) -> Term {
        let tag = self.fresh(Sort::Bool);
        shape.term(tag, |_, ty| {
            let value = self.fresh(Sort::Int);
            if let Some(ty) = ty {
                facts.push(machine::range(ty, &value));
            }
            value
        })
    }
}

impl Verifier<'_, '_> {
    // Field types have already been substituted in their defining module.
    // An alias of the standard enum is fine, an unrelated homonym is not.
    pub(super) fn field_choice(
        &mut self,
        ty: &Ty,
        pos: Position,
    ) -> Result<Option<Shape>, Diagnostic> {
        let Ty::Enum(layout) = ty else {
            return Ok(None);
        };
        let (module, types) = match (layout.0.name.as_str(), layout.0.arguments.as_slice()) {
            ("Option", [t]) if t.integer_bits().is_some() => {
                ("option", Shape::Integers(t.clone(), None))
            }
            ("Option", [t @ (Ty::Struct(_) | Ty::Bool)]) => {
                let key = self.solver.views.register(self.project, t, pos)?;
                ("option", Shape::Element(key))
            }
            ("Result", [t, e]) if t.integer_bits().is_some() && e.integer_bits().is_some() => {
                ("result", Shape::Integers(t.clone(), Some(e.clone())))
            }
            _ => return Ok(None),
        };
        if self.project.nominal_item(ty)
            != Some(self.project.std_item(&[module, &layout.0.name], pos)?)
        {
            return Err(error(pos, "expected the standard Option or Result type"));
        }
        Ok(Some(types))
    }

    pub(super) fn choice_type(
        &self,
        owner: usize,
        ty: &TypeName,
        pos: Position,
    ) -> Result<Option<Shape>, Diagnostic> {
        let TypeName::Applied {
            constructor,
            arguments,
        } = ty
        else {
            return Ok(None);
        };
        let module = match constructor.as_str() {
            "Option" => "option",
            "Result" => "result",
            _ => return Ok(None),
        };
        let integer = |a: &TypeName| match a {
            TypeName::Named(n) if n == "i64" => Some(Ty::I64),
            TypeName::Named(n) => machine::unsigned(n),
            _ => None,
        };
        let types = match arguments.as_slice() {
            [TypeName::Named(n)] if module == "option" && n == "bool" => {
                Some(Shape::Element(n.clone()))
            }
            [a] if module == "option" => integer(a).map(|t| Shape::Integers(t, None)),
            [a, b] if module == "result" => integer(a)
                .zip(integer(b))
                .map(|(t, e)| Shape::Integers(t, Some(e))),
            _ => None,
        };
        if types.is_some()
            && self.project.resolve_item(owner, constructor, pos, None)?
                != Some(self.project.std_item(&[module, constructor], pos)?)
        {
            return Err(error(pos, "expected the standard Option or Result type"));
        }
        Ok(types)
    }

    // The impl generics are available once the receiver has been bound.
    // A generic Option's type is needed even on an exit returning just None.
    pub(super) fn return_choice(&self, f: &Function<'_>) -> Result<Option<Shape>, Diagnostic> {
        let Some(
            ty @ TypeName::Applied {
                constructor,
                arguments,
            },
        ) = &f.returns
        else {
            return Ok(None);
        };
        if let [item] = arguments.as_slice()
            && self
                .project
                .resolve_item(self.owner, constructor, f.pos, None)?
                == Some(self.project.std_item(&["option", "Option"], f.pos)?)
        {
            let ty = self.parameter_type(f, item)?;
            return Ok(Some(if ty.integer_bits().is_some() {
                Shape::Integers(ty, None)
            } else {
                Shape::Element(record::element_key(self.project, &ty, f.pos)?)
            }));
        }
        self.choice_type(self.owner, ty, f.pos)
    }

    pub(super) fn variant(
        &self,
        name: &str,
        arg: Option<&Term>,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let bad = || error(pos, "expected a standard Option or Result constructor");
        let Some(Item::Variant(m, i, tag)) =
            self.project.resolve_item(self.owner, name, pos, None)?
        else {
            return Err(bad());
        };
        let variant = self.project.modules[m].file.enums[i].variants[tag].0;
        if Item::Enum(m, i) == self.project.std_item(&["option", "Option"], pos)? {
            return match (variant, arg) {
                ("Some", Some(a)) => {
                    let element = match a {
                        Term::Bool(v) => Some(Term::bool_element(v)),
                        Term::Element(..) => Some(a.clone()),
                        Term::Record(r) => r.element(),
                        _ => None,
                    };
                    if let Some(Term::Element(element, value)) = element {
                        return Ok(Term::ElementOption {
                            element,
                            some: V::boolean(true),
                            value,
                        });
                    }
                    let (ty, value) = machine::integer(a, pos)?;
                    Ok(Term::CheckedInt {
                        ty: ty.clone(),
                        some: V::boolean(true),
                        value: value.clone(),
                    })
                }
                ("None", None) => Ok(Term::Constructor(Constructor::None)),
                _ => Err(bad()),
            };
        }
        if Item::Enum(m, i) != self.project.std_item(&["result", "Result"], pos)? {
            return Err(bad());
        }
        let (actual, v) = machine::integer(arg.ok_or_else(bad)?, pos)?;
        Ok(Term::Constructor(match variant {
            "Ok" => Constructor::Ok(actual.clone(), v.clone()),
            "Err" => Constructor::Err(actual.clone(), v.clone()),
            _ => return Err(bad()),
        }))
    }

    pub(super) fn postconditions(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        value: Term,
    ) -> Result<(), Diagnostic> {
        if self.reads.capture(s, &value) {
            return Ok(());
        }
        self.restore_receiver(s)?;
        self.record_length_effects(f, s);
        if (self.output.is_some()
            || f.returns.is_some() && matches!(value, Term::ElementOption { .. }))
            && value.choice() != self.output
        {
            return Err(error(f.pos, "incompatible contract return type"));
        }
        // Check every exit, even when both branches return explicitly.
        // Opaque element identities cannot stand for scalar propositions.
        let value = self.generic_result(s, f, value)?;
        if let Some(ty) = &f.returns
            && (matches!(value, Term::Float(..))
                || matches!(ty, TypeName::Named(n) if float::format(n).is_some()))
            && !value.matches_type(ty)
        {
            return Err(error(
                f.pos,
                "incompatible floating-point contract return type",
            ));
        }
        let data = if value.nominal().is_some()
            && let Some(ty) = &f.returns
            && !self.sample
            && self.method.is_none()
        {
            if self.parameter_type(f, ty)? != value.nominal_type(self.project, f.pos)? {
                return Err(error(f.pos, "incompatible contract return type"));
            }
            true
        } else {
            false
        };
        let generic = match (&f.returns, &value) {
            (Some(TypeName::Named(n)), Term::Element(t, _)) => {
                n == t && f.generics.contains(&n.as_str())
            }
            (Some(ty), _)
                if !self.sample
                    && self.method.is_none()
                    && let Some(TypeName::Named(n)) = record::vector_item(ty)
                    && f.generics.contains(&n.as_str()) =>
            {
                if !matches!(&value, Term::Seq(xs) if &xs.element == n) {
                    return Err(error(f.pos, "incompatible generic contract return type"));
                }
                true
            }
            _ => false,
        };
        self.checked.typed_result &= data
            || generic
            || f.returns.as_ref().is_some_and(|ty| value.matches_type(ty))
            || matches!(self.output, Some(Shape::Integers(..)))
            || matches!(&self.output, Some(Shape::Element(n)) if n == "bool");
        self.check_override_result(f, s, &value)?;
        if matches!(self.method, Some(crate::modules::FunctionId::Default(..))) {
            if f.returns.is_some()
                && !observations::matches_reader_type(s, f.returns.as_ref(), &value)
            {
                return Err(error(f.pos, "incompatible default method return type"));
            }
            // A default body, like an override, must satisfy the public
            // promise for the arguments supplied by the caller.
            for p in &f.parameters {
                if !p.mutable {
                    s.vars.insert(p.name.into(), self.old[p.name].clone());
                }
            }
        }
        s.vars.insert("result".into(), value);
        for clause in &f.contract.ensures {
            let start = self.solver.mark();
            let goal = self.post(s, clause)?;
            self.solver.prove(s, clause.pos, "ensures", &goal);
            self.solver.site(start, clause.pos, "ensures");
        }
        self.method_postconditions(f, s)?;
        Ok(())
    }

    pub(super) fn propagate(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        input: Term,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let (guard, value, failure) = match (input, &self.output) {
            (
                Term::Outcome {
                    ty,
                    err_ty,
                    ok,
                    value,
                    error,
                },
                Some(Shape::Integers(out, Some(e))),
            ) if *e == err_ty => {
                let failure = Term::Outcome {
                    ty: out.clone(),
                    err_ty,
                    ok: V::boolean(false),
                    value: 0.into(),
                    error,
                };
                (ok, machine::result(&ty, value), failure)
            }
            (Term::CheckedInt { ty, some, value }, Some(Shape::Integers(out, None))) => {
                let failure = Term::CheckedInt {
                    ty: out.clone(),
                    some: V::boolean(false),
                    value: 0.into(),
                };
                (some, machine::result(&ty, value), failure)
            }
            _ => {
                return Err(error(
                    pos,
                    "verified ? requires the same Option or Result error type",
                ));
            }
        };
        let mut exit = s.clone();
        exit.facts.push(guard.not());
        self.postconditions(f, &mut exit, failure)?;
        s.facts.push(guard);
        Ok(value)
    }
}
