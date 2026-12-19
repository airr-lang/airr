//! Law-bearing, borrowed comparisons. Check the law statements before using
//! their finite-rank model, and prove each instance with its own method body.
use super::*;
use crate::modules::{Item, Project, TraitId};
use crate::parser::{Trait, TraitImpl};

// Signature preflight also runs before name resolution for Cargo stubs.
// Check the actual trait identity again before publishing any Rust.
pub(crate) fn ordered_sequence(f: &Function<'_>) -> bool {
    let ([t], [(parameter, bound)]) = (&f.generics[..], &f.bounds[..]) else {
        return false;
    };
    t == parameter
        && *t != "TotalPreorder"
        && f.contract.active()
        && bound.arguments.is_empty()
        && bound.equalities.is_empty()
        && !bound.call_signature
        && f.const_parameters.is_empty()
        && (f.returns.is_none() || matches!(&f.returns, Some(TypeName::Named(n)) if n == "bool"))
        && f.parameters.iter().any(|p| p.mutable)
        && f.parameters.iter().all(|p| match &p.ty {
            Some(TypeName::Applied {
                constructor,
                arguments,
            }) => {
                constructor == "Vec"
                    && p.mutable
                    && matches!(&arguments[..], [TypeName::Named(n)] if n == t)
            }
            Some(TypeName::Named(n)) => {
                !p.mutable && !p.reference && matches!(n.as_str(), "i64" | "bool")
            }
            _ => false,
        })
}

#[derive(serde::Serialize)]
pub(super) struct Instance {
    declaration: (usize, Position),
    receiver: String,
    field: Option<String>,
    laws: Vec<(String, Position, Position)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Law {
    Total,
    Transitive,
}

fn signature(f: &Function<'_>, receiver: Option<&TypeName>) -> bool {
    let mut names = HashSet::new();
    !f.is_generic()
        && !f.is_async
        && !f.allow_panic
        && !f.infer_raises
        && f.raises.is_none()
        && f.returns.is_none()
        && f.parameters.iter().all(|p| {
            !p.mutable
                && !p.reference
                && p.default.is_none()
                && names.insert(p.name)
                && p.name != "self"
                && p.ty.as_ref().is_some_and(|ty| {
                    matches!(ty, TypeName::Named(n) if n == "Self") || Some(ty) == receiver
                })
        })
}

// Shape-check the actual propositions, not the spelling of their names.
// A weaker (or vacuous) replacement must never authorize the rank model.
fn schema(project: &Project<'_>, owner: usize, law: &Function<'_>) -> Result<Law, Diagnostic> {
    let bad = || {
        error(
            law.pos,
            "expected a totality or transitivity law over Self::le",
        )
    };
    if !signature(law, None) || !matches!(law.parameters.len(), 2 | 3) {
        return Err(bad());
    }
    let mut v = Verifier::new(project, owner);
    let rank = v.solver.fresh(Sort::Array);
    v.solver.orders.insert("Self".into(), rank.clone());
    let mut s = State::default();
    let mut keys = vec![];
    for p in &law.parameters {
        let id = v.solver.fresh(Sort::Int);
        keys.push(rank.read(&id));
        s.vars
            .insert(p.name.into(), Term::Element("Self".into(), id));
    }
    let facts = law
        .contract
        .requires
        .iter()
        .map(|c| v.clause(&s, c))
        .collect::<Result<Vec<_>, _>>()?;
    let goal = v.clause(&s, &law.contract.ensures[0])?;
    if v.solver.mark() != 0 {
        return Err(bad());
    }
    match (keys.as_slice(), facts.as_slice()) {
        ([a, b], []) if goal == a.le(b).or(b.le(a)) => Ok(Law::Total),
        ([a, b, c], [ab, bc]) if *ab == a.le(b) && *bc == b.le(c) && goal == a.le(c) => {
            Ok(Law::Transitive)
        }
        _ => Err(bad()),
    }
}

fn schemas(project: &Project<'_>, id: TraitId) -> Result<Vec<Law>, Diagnostic> {
    let decl = project.trait_decl(id);
    let bad = || {
        error(
            decl.pos,
            "proof members require a borrowed binary le method",
        )
    };
    let [m] = decl.methods.as_slice() else {
        return Err(bad());
    };
    let f = &m.function;
    if !decl.parameters.is_empty()
        || !decl.associated.is_empty()
        || m.provided
        || f.name != "le"
        || f.is_generic()
        || f.parameters.len() != 2
        || f.parameters[0].name != "self"
        || !f.parameters.iter().all(|p| {
            p.reference
                && !p.mutable
                && p.default.is_none()
                && matches!(&p.ty, Some(TypeName::Named(n)) if n == "Self")
        })
        || !matches!(&f.returns, Some(TypeName::Named(n)) if n == "bool")
    {
        return Err(bad());
    }
    decl.laws
        .iter()
        .map(|law| schema(project, id.owner, law))
        .collect()
}

fn match_laws(decl: &Trait<'_>, imp: &TraitImpl<'_>) -> Result<(), Diagnostic> {
    for law in &decl.laws {
        let Some(proof) = imp.laws.iter().find(|f| f.name == law.name) else {
            return Err(error(
                imp.pos,
                format!("missing proof of {}::{}", decl.name, law.name),
            ));
        };
        if !signature(proof, Some(&imp.receiver)) || proof.parameters.len() != law.parameters.len()
        {
            return Err(error(
                proof.pos,
                format!("invalid proof signature for {}", law.name),
            ));
        }
    }
    if imp.laws.len() != decl.laws.len() {
        return Err(error(imp.pos, "unexpected proof member in impl"));
    }
    Ok(())
}

pub(super) fn validate(project: &Project<'_>) -> Result<(), Diagnostic> {
    let mut laws = HashMap::new();
    for (owner, module) in project.modules.iter().enumerate() {
        for (index, tr) in module.file.traits.iter().enumerate() {
            let id = TraitId { owner, index };
            if crate::modules::instances::algebraic(tr) {
                project
                    .validate_algebraic(id)
                    .map_err(|e| error(tr.pos, format!("{e:#}")).in_file(&module.source))?;
            } else if !tr.laws.is_empty() {
                laws.insert(
                    id,
                    schemas(project, id).map_err(|e| e.in_file(&module.source))?,
                );
            }
        }
    }
    for (owner, module) in project.modules.iter().enumerate() {
        for imp in &module.file.implementations {
            let id = project.trait_id(owner, &imp.trait_name, imp.pos)?;
            let decl = project.trait_decl(id);
            if crate::modules::instances::algebraic(decl) {
                return Err(error(
                    imp.pos,
                    "runtime impl cannot supply algebraic proof members yet",
                )
                .in_file(&module.source));
            }
            if decl.laws.is_empty() && imp.laws.is_empty() {
                continue;
            }
            match_laws(decl, imp).map_err(|e| e.in_file(&module.source))?;
            // As with other contracts, check implicit std on first proof use.
            if !project.is_standard(owner) || module.owned {
                prove(project, owner, imp, id, &laws[&id])
                    .map_err(|e| e.in_file(&module.source))?;
            }
        }
    }
    Ok(())
}

// The comparison must be a terminating expression over integer operands or
// one common integer field. Reject calls, effects and arithmetic (including
// potentially overflowing operations) before evaluating any logical branch.
fn inspect(body: &Statement<'_>, field: &mut Option<String>) -> Result<(), Diagnostic> {
    if body.binding.is_some()
        || body.pattern.is_some()
        || !body.destination.is_empty()
        || body.reference
    {
        return Err(error(
            body.position().unwrap_or(Position::START),
            "expected a pure comparison expression",
        ));
    }
    inspect_nodes(&body.expression, field)
}

fn inspect_nodes(nodes: &Nodes<'_>, field: &mut Option<String>) -> Result<(), Diagnostic> {
    for (expr, pos) in nodes {
        match expr {
            Expr::Name(_)
            | Expr::Number { .. }
            | Expr::Unary(Operator::Not)
            | Expr::Binary(
                Operator::Le
                | Operator::Lt
                | Operator::Gt
                | Operator::Ge
                | Operator::Eq
                | Operator::Ne,
            ) => (),
            Expr::Field(name) if field.as_deref().is_none_or(|s| s == *name) => {
                *field = Some((*name).into())
            }
            Expr::DottedName { projection, .. } => inspect_nodes(projection, field)?,
            Expr::Logical { rhs, .. } => inspect(rhs, field)?,
            _ => return Err(error(*pos, "expected a pure comparison on one integer key")),
        }
    }
    Ok(())
}

fn prove(
    project: &Project<'_>,
    owner: usize,
    imp: &TraitImpl<'_>,
    id: TraitId,
    laws: &[Law],
) -> Result<(), Diagnostic> {
    let decl = project.trait_decl(id);
    let bad = || {
        error(
            imp.pos,
            "expected a pure borrowed comparison on one integer key",
        )
    };
    let [f] = imp.methods.as_slice() else {
        return Err(bad());
    };
    let ([x, y], [body]) = (f.parameters.as_slice(), f.body.as_slice()) else {
        return Err(bad());
    };
    if !imp.generics.is_empty()
        || f.name != "le"
        || f.is_generic()
        || f.is_async
        || f.const_only
        || f.allow_panic
        || f.infer_raises
        || f.raises.is_some()
        || !f
            .parameters
            .iter()
            .all(|p| p.reference && !p.mutable && p.default.is_none())
    {
        return Err(bad());
    }
    let mut v = Verifier::new(project, owner);
    inspect(body, &mut v.projection)?;
    let ty = project.resolve_type(owner, &imp.receiver, imp.pos, None)?;
    let key = if let Some(name) = &v.projection {
        project.check_field(owner, &ty, name, f.pos)?;
        &ty.fields()
            .and_then(|fs| fs.iter().find(|f| &f.name == name))
            .ok_or_else(bad)?
            .ty
    } else {
        &ty
    };
    let (lo, hi) = match key {
        Ty::I64 => (i64::MIN, i64::MAX),
        Ty::U8 => (0, 255),
        _ => return Err(bad()),
    };
    let mut instance = Instance {
        declaration: (id.owner, decl.pos),
        receiver: imp.receiver.to_string(),
        field: v.projection.clone(),
        laws: vec![],
    };
    for (law, obligation) in laws.iter().zip(&decl.laws) {
        let proof = imp.laws.iter().find(|p| p.name == obligation.name).unwrap();
        instance
            .laws
            .push((proof.name.into(), obligation.pos, proof.pos));
        let mut s = State::default();
        let mut args = vec![];
        for p in &proof.parameters {
            let k = v.solver.fresh(Sort::Int);
            s.facts.push(k.between(lo, hi));
            s.vars.insert(p.name.into(), Term::Int(k.clone()));
            args.push(if v.projection.is_some() {
                Term::Element(instance.receiver.clone(), k)
            } else {
                Term::Int(k)
            });
        }
        let mut le = |i: usize, j: usize| -> Result<V, Diagnostic> {
            let mut env = State::default();
            env.vars.insert(x.name.into(), args[i].clone());
            env.vars.insert(y.name.into(), args[j].clone());
            Ok(v.eval(&env, &body.expression, false)?.bool(f.pos)?.clone())
        };
        let ab = le(0, 1)?;
        // Concrete i64 calls instantiate the logical preorder with integer
        // <=. Totality and transitivity alone would also admit reverse order.
        if ty == Ty::I64 && ab != args[0].int(f.pos)?.le(args[1].int(f.pos)?) {
            return Err(error(f.pos, "expected the standard i64 comparison"));
        }
        let (kind, goal) = match law {
            Law::Total => ("comparison totality", ab.or(le(1, 0)?)),
            Law::Transitive => (
                "comparison transitivity",
                ab.and(le(1, 2)?).implies(le(0, 2)?),
            ),
        };
        let start = v.solver.prove(&s, proof.pos, kind, &goal);
        v.solver.site(start, proof.pos, kind);
    }
    v.solver.comparison = Some(instance);
    v.solver.check(project, owner, f, None)?;
    Ok(())
}

pub(super) fn is_preorder(
    project: &Project<'_>,
    owner: usize,
    bound: &crate::parser::TraitRef,
    pos: Position,
) -> bool {
    project.trait_id(owner, bound, pos).is_ok_and(|id| {
        project.std_item(&["cmp", "TotalPreorder", "le"], pos).ok()
            == Some(Item::TraitMethod(id, 0))
    })
}

// Only symbolic parameters of verified module exports can carry a
// dictionary supplied by Rust. Concrete calls always select and verify
// the AirR implementation.
pub(crate) fn ordered_parameter(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
    name: &str,
) -> bool {
    f.contract.active()
        && f.bounds.iter().any(|(t, bound)| {
            *t == name
                && bound.arguments.is_empty()
                && bound.equalities.is_empty()
                && !bound.call_signature
                && is_preorder(project, owner, bound, f.pos)
        })
}

impl Compiler<'_, '_> {
    pub(in crate::check) fn abstract_order(&self, ty: &Ty) -> bool {
        ty.parameter_name().is_some()
            && self
                .calls
                .last()
                .and_then(|frame| frame.function)
                .is_some_and(|id| {
                    let (owner, f) = self.project.function(id);
                    f.generics.iter().any(|t| {
                        self.type_arguments.get(*t) == Some(ty)
                            && ordered_parameter(self.project, owner, f, t)
                    })
                })
    }
}

impl Verifier<'_, '_> {
    pub(super) fn declare_orders(&mut self, f: &Function<'_>) -> Result<(), Diagnostic> {
        let project = self.project;
        for (name, bound) in &f.bounds {
            let id = project.trait_id(self.owner, bound, f.pos)?;
            if project
                .std_item(&["cmp", "TotalPreorder", "le"], f.pos)
                .ok()
                != Some(Item::TraitMethod(id, 0))
            {
                continue;
            }
            if !project.contracts.borrow().orders_checked {
                let laws = schemas(project, id)?;
                if !laws.contains(&Law::Total) || !laws.contains(&Law::Transitive) {
                    return Err(error(
                        f.pos,
                        "TotalPreorder needs totality and transitivity",
                    ));
                }
                for (owner, module) in project.modules.iter().enumerate() {
                    if project.is_standard(owner) && !module.owned {
                        for imp in &module.file.implementations {
                            if project.trait_id(owner, &imp.trait_name, imp.pos)? == id {
                                prove(project, owner, imp, id, &laws)
                                    .map_err(|e| e.in_file(&module.source))?;
                            }
                        }
                    }
                }
                project.contracts.borrow_mut().orders_checked = true;
            }
            let rank = self.solver.fresh(Sort::Array);
            self.solver.orders.insert((*name).into(), rank);
        }
        Ok(())
    }

    pub(super) fn compare(
        &mut self,
        a: &Term,
        b: &Term,
        pos: Position,
        logic: bool,
    ) -> Result<Term, Diagnostic> {
        // The standard i64 preorder is integer <=. Executable method
        // dispatch still requires its own checked implementation.
        if logic && let (Term::Int(x), Term::Int(y)) = (a, b) {
            return Ok(Term::Bool(x.le(y)));
        }
        // On any finite input the equivalence classes of a total preorder
        // admit integer ranks. This map need not be injective. Permutations
        // and equality continue to use whole element identities.
        if let (Term::Element(ty, x), Term::Element(other, y)) = (a, b)
            && ty == other
            && let Some(rank) = self.solver.orders.get(ty)
        {
            let result = rank.read(x).le(rank.read(y));
            if !logic && let Some(trace) = &mut self.solver.trace {
                trace.call(
                    pos,
                    trace::Operation::Compare {
                        element: ty.clone(),
                        left: x.clone(),
                        right: y.clone(),
                        result: result.clone(),
                    },
                );
            }
            return Ok(Term::Bool(result));
        }
        Err(error(
            pos,
            "le requires the same type with a std::cmp::TotalPreorder bound",
        ))
    }
}
