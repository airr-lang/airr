//! Erased sequence views and the effects of standard vector field updates.
use super::*;
use crate::parser::Access;

// A fixed array carries its length in the signature. A Vec only acquires
// a specific length from its implementation or its postconditions.
pub(super) fn result_type(ty: &TypeName) -> Option<(&str, Option<i128>)> {
    let TypeName::Applied {
        constructor,
        arguments,
    } = ty
    else {
        return None;
    };
    match (constructor.as_str(), arguments.as_slice()) {
        ("Vec", [TypeName::Named(n)]) if bound::scalar(n) => Some((n, None)),
        (
            "Array",
            [
                TypeName::Named(n),
                TypeName::Const(crate::parser::ConstLiteral::Integer(len)),
            ],
        ) if bound::scalar(n) && *len >= 0 => Some((n, Some(*len))),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::check) enum LengthChange {
    Same,
    Push,
    Pop,
}

impl Compiler<'_, '_> {
    pub(in crate::check) fn vector_update(
        &self,
        module: usize,
        pos: Position,
    ) -> Option<LengthChange> {
        let (owner, f) = self.project.function(self.calls.last()?.function?);
        if owner != module {
            return None;
        }
        self.project
            .contracts
            .borrow()
            .verified(owner, f)?
            .vector_updates
            .get(&pos)
            .copied()
    }
}

// Loop write discovery and symbolic execution must recognize exactly
// the same places. A missed update would leave stale loop-entry facts.
pub(super) fn field_update<'a>(
    nodes: &'a Nodes<'a>,
) -> Option<(&'a str, &'a str, call::Direct<'a>)> {
    let [
        (Expr::Name(base), _),
        (Expr::Field(field), _),
        (Expr::ArgumentValue(2), _),
        rest @ ..,
        (
            Expr::Method {
                name,
                field_first: false,
                arguments,
                types,
                ..
            },
            at,
        ),
    ] = nodes
    else {
        return None;
    };
    if !types.is_empty() || !matches!(*name, "push" | "insert" | "pop" | "swap") {
        return None;
    }
    Some((
        base,
        field,
        call::Direct {
            name,
            at: *at,
            args: call::arguments_of(rest, arguments)?,
        },
    ))
}

impl Term {
    // A sequence write stores the entire value. Subsequent reads of any
    // field use the same identity as the original immutable snapshot.
    pub(super) fn into_element(self) -> Self {
        if let Self::Record(record) = &self
            && let Some(element) = record.element()
        {
            return element;
        }
        self
    }
}

impl Verifier<'_, '_> {
    pub(super) fn sequence_literal(
        &mut self,
        values: &[Term],
        element: &str,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let mut data = self.solver.fresh(Sort::Array);
        for (i, value) in values.iter().enumerate() {
            if value.element_type().as_deref() != Some(element)
                || !self.sample && matches!(value, Term::Element(..))
            {
                return Err(error(pos, format!("expected {element} sequence elements")));
            }
            let cell = match value {
                Term::Bool(x) => Term::bool_element(x),
                _ => value.clone(),
            };
            data = data.write(&V::from(i), cell.scalar(pos)?);
            // Bound expression depth for large literals.
            if i % 32 == 31 && !self.solver.indexed {
                self.solver.conditions.define(&mut data, Sort::Array);
            }
        }
        let len = V::from(values.len());
        Ok(Term::Seq(Seq {
            counts: data.counts(&len),
            data,
            len,
            element: element.into(),
        }))
    }

    // Both endpoints are read from the same snapshot. Keep the two
    // transfers in Seq::swap so a permutation proof survives the update.
    pub(super) fn swap_elements(
        &mut self,
        s: &State,
        xs: &mut Seq,
        binding: Option<&str>,
        indices: (&Nodes<'_>, &Nodes<'_>),
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let start = self.solver.mark();
        let a = self.eval(s, indices.0, false)?;
        let b = self.eval(s, indices.1, false)?;
        let (i, j) = (a.int(pos)?, b.int(pos)?);
        xs.check(&mut self.solver, s, pos, i);
        xs.check(&mut self.solver, s, pos, j);
        if let Some(name) = binding {
            if let Some(obs) = &mut self.footprint {
                obs.access(pos, prefix::Access::Swap(i.clone(), j.clone()));
            }
            self.stable_swap(name, xs, i, j, s, pos)?;
        } else if let Some(obs) = &mut self.footprint {
            obs.unsupported = true;
        }
        self.checked.sites.insert((pos, Operator::Index));
        self.solver.site(start, pos, "swap");
        if let Some(trace) = &mut self.solver.trace {
            trace.call(
                pos,
                trace::Operation::Swap {
                    data: xs.data.clone(),
                    left: i.clone(),
                    right: j.clone(),
                },
            );
        }
        xs.swap(i, j, pos)
    }

    pub(super) fn sequence_model(
        &mut self,
        s: &State,
        term: &Term,
        pos: Position,
    ) -> Result<Seq, Diagnostic> {
        let (m, i) = match term {
            Term::Record(record) => record.decl,
            Term::Element(key, _)
                if let Some(ty) = self.solver.views.layout(key)
                    && let Some(crate::modules::Item::Struct(m, i)) =
                        self.project.nominal_item(ty) =>
            {
                (m, i)
            }
            _ => return term.seq(pos).cloned(),
        };
        let module = &self.project.modules[m];
        let model = module.file.structs[i]
            .sequence_model
            .as_ref()
            .ok_or_else(|| error(pos, "struct has no sequence model"))?;
        // Evaluate both current and old views at the definition site. Export
        // just the sequence, never the owner's field access privileges.
        let mut scope = s.scope();
        scope.vars.insert("self".into(), term.clone());
        let owner = std::mem::replace(&mut self.owner, m);
        let method = self.method.take();
        let result = self.eval(&scope, model, true);
        self.method = method;
        self.owner = owner;
        match result.map_err(|e| e.in_file(&module.source))? {
            Term::Seq(seq) => Ok(seq),
            _ => Err(
                error(model[0].1, "sequence model must use a preceding Vec field")
                    .in_file(&module.source),
            ),
        }
    }

    pub(super) fn vector_field_call(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        nodes: &Nodes<'_>,
    ) -> Result<Option<Term>, Diagnostic> {
        let Some((base, field, call)) = field_update(nodes) else {
            return Ok(None);
        };
        let call::Direct { name, args, at } = call;
        let bad = || error(at, "expected a standard vector update on a mutable field");
        if args
            .iter()
            .any(|(a, _)| a.label.is_some() || a.access != Access::Read)
        {
            return Err(bad());
        }
        let Some(Term::Record(record)) = s.vars.get(base) else {
            return Err(bad());
        };
        let Term::Seq(mut xs) = self.record_field(record, field, at)? else {
            return Err(bad());
        };
        let start = self.solver.mark();
        let result = match (name, args.as_slice()) {
            ("swap", [(_, a), (_, b)]) => {
                self.swap_elements(s, &mut xs, None, (a, b), at)?;
                self.assign_field(f, s, base, field, Term::Seq(xs), at)?;
                return Ok(Some(Term::Unit));
            }
            ("push", [(_, value)]) | ("insert", [_, (_, value)]) => {
                let index = if name == "insert" {
                    let i = self.eval(s, args[0].1, false)?.int(at)?.clone();
                    self.solver
                        .prove(s, at, "insert index", &V::from(0).le(&i).and(i.le(&xs.len)));
                    i
                } else {
                    xs.len.clone()
                };
                let item = self.eval(s, value, false)?.into_element();
                xs.at(&index).same_sort(&item, at)?;
                self.solver
                    .prove(s, at, "vector length after insertion", &xs.len.lt(i64::MAX));
                if name == "insert" {
                    // Before the new slot keep the original prefix. Beyond
                    // the slot the old element at k now lives at k + 1.
                    xs.data = xs.data.append(&index.plus(1), &xs.data.offset(&index));
                }
                xs.data = xs.data.write(&index, item.scalar(at)?);
                xs.len = xs.len.plus(1);
                if name == "insert" {
                    Term::Bool(V::boolean(true))
                } else {
                    Term::Unit
                }
            }
            ("pop", []) => {
                let some = V::from(0).lt(&xs.len);
                let last = xs.len.minus(1);
                let item = xs.at(&last);
                xs.len = some.choose(&last, &V::from(0));
                match item {
                    Term::Int(value) => Term::CheckedInt {
                        ty: Ty::I64,
                        some,
                        value,
                    },
                    Term::Word(ty, value) => Term::CheckedInt { ty, some, value },
                    Term::Element(element, value) => Term::ElementOption {
                        element,
                        some,
                        value,
                    },
                    _ => return Err(bad()),
                }
            }
            _ => return Err(bad()),
        };
        xs.counts = xs.data.counts(&xs.len);
        self.solver.site(start, at, "vector field update");
        self.checked.vector_updates.insert(
            at,
            if name == "pop" {
                LengthChange::Pop
            } else {
                LengthChange::Push
            },
        );
        self.assign_field(f, s, base, field, Term::Seq(xs), at)?;
        Ok(Some(result))
    }
}
