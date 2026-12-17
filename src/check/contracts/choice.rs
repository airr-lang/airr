//! Scalar Option and Result values are tagged unions. A payload is meaningful
//! only under its matching guard. Propagation checks the whole failure exit
//! before adding the success guard to the continuation.
use super::*;
use crate::modules::Item;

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
            (Term::CheckedInt { some, .. }, "None") => {
                facts.push(some.not());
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
    pub(super) fn choice(&self) -> Option<(Ty, Option<Ty>)> {
        match self {
            Self::CheckedInt { ty, .. } => Some((ty.clone(), None)),
            Self::Outcome { ty, err_ty, .. } => Some((ty.clone(), Some(err_ty.clone()))),
            _ => None,
        }
    }
}

impl Verifier<'_, '_> {
    pub(super) fn choice_type(
        &self,
        owner: usize,
        ty: &TypeName,
        pos: Position,
    ) -> Result<Option<(Ty, Option<Ty>)>, Diagnostic> {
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
            [a] if module == "option" => integer(a).map(|t| (t, None)),
            [a, b] if module == "result" => integer(a).zip(integer(b).map(Some)),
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

    pub(super) fn variant(
        &self,
        name: &str,
        arg: Option<&Term>,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let bad = || {
            error(
                pos,
                "expected a standard Option or Result constructor with an integer payload",
            )
        };
        let Some(Item::Variant(m, i, tag)) =
            self.project.resolve_item(self.owner, name, pos, None)?
        else {
            return Err(bad());
        };
        let variant = self.project.modules[m].file.enums[i].variants[tag].0;
        if Item::Enum(m, i) == self.project.std_item(&["option", "Option"], pos)? {
            return match (variant, arg) {
                ("Some", Some(a)) => {
                    let (ty, value) = machine::integer(a, pos)?;
                    Ok(Term::CheckedInt {
                        ty: ty.clone(),
                        some: V::boolean(true),
                        value: value.clone(),
                    })
                }
                ("None", None) if let Some((ty, None)) = &self.output => Ok(Term::CheckedInt {
                    ty: ty.clone(),
                    some: V::boolean(false),
                    value: 0.into(),
                }),
                _ => Err(bad()),
            };
        }
        let Some((ty, Some(err_ty))) = &self.output else {
            return Err(bad());
        };
        if Item::Enum(m, i) != self.project.std_item(&["result", "Result"], pos)? {
            return Err(bad());
        }
        let hit = variant == "Ok";
        let (actual, v) = machine::integer(arg.ok_or_else(bad)?, pos)?;
        if actual != if hit { ty } else { err_ty } {
            return Err(bad());
        }
        Ok(Term::Outcome {
            ty: ty.clone(),
            err_ty: err_ty.clone(),
            ok: V::boolean(hit),
            value: if hit { v.clone() } else { 0.into() },
            error: if hit { 0.into() } else { v.clone() },
        })
    }

    pub(super) fn postconditions(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        value: Term,
    ) -> Result<(), Diagnostic> {
        if self.output.is_some() && value.choice() != self.output {
            return Err(error(f.pos, "incompatible contract return type"));
        }
        // Check every exit, even when both branches return explicitly.
        // Opaque element identities cannot stand for scalar propositions.
        self.checked.scalar_result &= match (&f.returns, &value) {
            (Some(TypeName::Named(n)), Term::Bool(_)) => n == "bool",
            (Some(TypeName::Named(n)), Term::Int(_)) => n == "i64",
            (Some(TypeName::Named(n)), Term::Word(t, _)) => {
                machine::unsigned(n).as_ref() == Some(t)
            }
            _ => self.output.is_some() && value.choice() == self.output,
        };
        s.vars.insert("result".into(), value);
        for clause in &f.contract.ensures {
            let start = self.solver.mark();
            let goal = self.post(s, clause)?;
            self.solver.prove(s, clause.pos, "ensures", &goal);
            self.solver.site(start, clause.pos, "ensures");
        }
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
                Some((out, Some(e))),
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
            (Term::CheckedInt { ty, some, value }, Some((out, None))) => {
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
