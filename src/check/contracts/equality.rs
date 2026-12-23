//! A logical element has an opaque identity. Only a checked comparison
//! of whole values may expose that identity to executable code.
use super::*;
use crate::modules::{Item, Project, ReadReceiver, TraitId};
use crate::parser::TraitImpl;

pub(super) fn standard_trait(project: &Project<'_>) -> Result<Option<TraitId>, Diagnostic> {
    let Ok(Item::Trait(id)) = project.std_item(&["cmp", "LawfulEq"], Position::START) else {
        return Ok(None);
    };
    let decl = project.trait_decl(id);
    if !crate::modules::instances::equality_schema(decl) {
        return Err(error(
            decl.pos,
            "expected LawfulEq::eq_iff to state a.beq(b) <-> a == b",
        )
        .in_file(&project.modules[id.owner].source));
    }
    Ok(Some(id))
}

fn scalar_identity(a: &Term, b: &Term, pos: Position) -> Result<V, Diagnostic> {
    a.same_sort(b, pos)?;
    Ok(a.scalar(pos)?.eqv(b.scalar(pos)?))
}

// Check field instances under exactly the bounds available to this impl.
// Each nominal field is smaller than the containing record. Its own law is
// checked independently, even if it is declared later or in another module.
fn check_fields(
    project: &Project<'_>,
    owner: usize,
    imp: &TraitImpl<'_>,
    id: TraitId,
) -> Result<(), Diagnostic> {
    let scope = ReadReceiver::implementation(owner, imp);
    project.with_receiver(&scope, imp.pos, |ty| {
        let Ty::Struct(layout) = ty else {
            return Ok(());
        };
        for field in &layout.0.fields {
            let ty = &field.ty;
            if matches!(ty, Ty::I64 | Ty::Bool) || ty.unsigned_bits().is_some() {
                continue;
            }
            let supported = match ty {
                Ty::Struct(_) | Ty::Infer(_) => {
                    let candidates = project.candidates(id, ty, Some(&[]), imp.pos)?;
                    matches!(candidates.as_slice(), [index]
                        if matches!(ty, Ty::Infer(_)) || project.instance(*index).source.is_some())
                }
                _ => false,
            };
            if !supported {
                return Err(error(
                    imp.pos,
                    format!("field {} requires LawfulEq", field.name),
                ));
            }
            if let Some(method) = project.inherent_method("beq", ty, imp.pos)?
                && project.method_visible(owner, method, false)
            {
                return Err(error(
                    imp.pos,
                    "expected the verified std::cmp::LawfulEq::beq implementation",
                ));
            }
        }
        Ok(())
    })
}

pub(super) fn prove(
    project: &Project<'_>,
    owner: usize,
    imp: &TraitImpl<'_>,
    id: TraitId,
) -> Result<(), Diagnostic> {
    let bad = || error(imp.pos, "expected a pure borrowed equality expression");
    let [f] = &imp.methods[..] else {
        return Err(bad());
    };
    let ([x, y], [body]) = (&f.parameters[..], &f.body[..]) else {
        return Err(bad());
    };
    if f.name != "beq"
        || f.is_generic()
        || f.is_async
        || f.const_only
        || f.allow_panic
        || f.infer_raises
        || f.raises.is_some()
        || f.contract.active()
        || x.name == y.name
        || !f
            .parameters
            .iter()
            .all(|p| p.reference && !p.mutable && p.default.is_none())
    {
        return Err(bad());
    }
    order::inspect(body, true, &mut |_| true)?;
    let mut v = Verifier::new(project, owner);
    let mut s = State::default();
    let ty = record::resolve(project, owner, &imp.receiver, &imp.generics, imp.pos)?;
    if matches!(ty, Ty::Struct(_)) {
        check_fields(project, owner, imp, id)?;
    }
    let mut input = |name: &str| {
        let value = if let Some(Item::Struct(m, i)) = project.nominal_item(&ty) {
            v.record_snapshot(&mut s, (m, i), Some(&ty), true)?
        } else {
            v.input(&mut s, &imp.receiver, f.pos)?
        };
        v.solver.labels.record(name, &value);
        s.vars.insert(name.into(), value.clone());
        Ok::<_, Diagnostic>(value)
    };
    let a = input(x.name)?;
    let b = input(y.name)?;
    v.check_standard_equality(id)?;
    // Do not call PartialEq here. A user comparison can ignore fields.
    // Construct the logical equality independently of the method body.
    let expected = match (&a, &b) {
        (Term::Record(a), Term::Record(b)) => {
            let mut same = V::boolean(true);
            for (name, value) in &a.fields {
                same = same.and(scalar_identity(value, &b.fields[name], f.pos)?);
            }
            same
        }
        _ => scalar_identity(&a, &b, f.pos)?,
    };
    let actual = v.eval(&s, &body.expression, false)?;
    let goal = actual.bool(f.pos)?.eqv(expected);
    let decl = project.trait_decl(id);
    let proof = &imp.laws[0];
    let kind = "equality equivalence";
    let start = v.solver.prove(&s, proof.pos, kind, &goal);
    v.solver.site(start, proof.pos, kind);
    v.solver.comparison = Some(order::Instance {
        declaration: (id.owner, decl.pos),
        receiver: imp.receiver.to_string(),
        field: None,
        laws: vec![(proof.name.into(), decl.laws[0].pos, proof.pos)],
    });
    v.solver.check(project, owner, f, None)?;
    // At monomorphization a concrete type may expose an inherent beq that
    // was invisible on the generic parameter. Recheck actual dispatch.
    project
        .contracts
        .borrow_mut()
        .observations
        .insert((owner, f.pos));
    Ok(())
}

impl Verifier<'_, '_> {
    pub(super) fn check_standard_equality(&self, id: TraitId) -> Result<(), Diagnostic> {
        let project = self.project;
        if self.equality_types.is_empty() || project.contracts.borrow().equality_checked {
            return Ok(());
        }
        // Verify the implicit standard implementations on first use. User
        // impls are checked even if no call selects them.
        for (m, module) in project.modules.iter().enumerate() {
            if project.is_standard(m) && !module.owned {
                for imp in &module.file.implementations {
                    if project.trait_id(m, &imp.trait_name, imp.pos)? == id {
                        order::match_laws(project, m, project.trait_decl(id), imp, None)?;
                        prove(project, m, imp, id).map_err(|e| e.in_file(&module.source))?;
                    }
                }
            }
        }
        project.contracts.borrow_mut().equality_checked = true;
        Ok(())
    }

    pub(super) fn equal_elements(
        &mut self,
        a: &Term,
        b: &Term,
        pos: Position,
        logic: bool,
    ) -> Result<Term, Diagnostic> {
        let bad = || {
            error(
                pos,
                "beq requires the same type with a std::cmp::LawfulEq bound",
            )
        };
        let Some(ty) = a.element_type() else {
            return Err(bad());
        };
        if !self.equality_types.contains(ty.as_ref()) || a.same_sort(b, pos).is_err() {
            return Err(bad());
        }
        let (x, y) = (a.scalar(pos)?, b.scalar(pos)?);
        let result = x.eqv(y);
        if !logic && let Some(trace) = &mut self.solver.trace {
            trace.call(
                pos,
                trace::Operation::Compare {
                    element: ty.into_owned(),
                    left: x.clone(),
                    right: y.clone(),
                    result: result.clone(),
                },
            );
        }
        Ok(Term::Bool(result))
    }
}
