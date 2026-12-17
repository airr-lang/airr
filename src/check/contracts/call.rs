//! Modular verification of direct procedure calls. A summary is available
//! only after verifying the callee, including its transitive obligations.
use super::*;
use crate::{
    modules::{FunctionId, Item},
    parser::{Access, Argument},
};

pub(super) struct Direct<'a> {
    pub name: &'a str,
    pub(super) at: Position,
    pub args: Vec<(&'a Argument<'a>, &'a Nodes<'a>)>,
}

// Peel off complete postfix arguments from right to left, so nested calls
// cannot change the place marked as modified by a loop.
pub(super) fn direct<'a>(nodes: &'a Nodes<'a>) -> Option<Direct<'a>> {
    let [
        (
            Expr::Callee {
                name: target,
                dotted: false,
            },
            _,
        ),
        rest @ ..,
        (
            Expr::Call {
                name,
                dotted: false,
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
    if target != name || !types.is_empty() {
        return None;
    }
    let mut rest = rest;
    let mut args = vec![];
    for arg in arguments.iter().rev() {
        let [before @ .., (Expr::ArgumentValue(n), _)] = rest else {
            return None;
        };
        let (prefix, value) = before.split_at(before.len().checked_sub(*n)?);
        args.push((arg, value));
        rest = prefix;
    }
    args.reverse();
    rest.is_empty().then_some(Direct {
        name,
        at: *at,
        args,
    })
}

#[derive(serde::Serialize)]
pub(super) struct Use {
    module: usize,
    function: String,
    definition: Position,
    pub(super) position: Position,
    pub(super) arguments: Env,
    writes: Vec<(String, String, Term)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<Term>,
    first: usize,
    end: usize,
    ensures: Vec<V>,
}

impl Verifier<'_, '_> {
    // Evaluate every actual in the entry state. Delay all write-backs until
    // the callee's preconditions have been checked on this snapshot.
    fn bind_call<'a>(
        &mut self,
        caller: &Function<'_>,
        s: &State,
        call: Direct<'a>,
        owner: usize,
        f: &Function<'a>,
        scope: &mut State,
    ) -> Result<Vec<(&'a str, &'a str)>, Diagnostic> {
        let at = call.at;
        let name = call.name;
        let mut places = HashMap::new();
        let mut writes = vec![];
        for (i, (p, (arg, nodes))) in f.parameters.iter().zip(call.args).enumerate() {
            let ty = p.ty.as_ref().expect("verified parameter has a type");
            let problem = |why: &str| {
                let access = if p.mutable {
                    "mut "
                } else if p.reference {
                    "ref "
                } else {
                    ""
                };
                error(
                    nodes.first().map_or(at, |n| n.1),
                    format!(
                        "verified call to {name}, argument {} for `{access}{}: {ty}` {why}",
                        i + 1,
                        p.name
                    ),
                )
            };
            if arg.label.is_some() {
                return Err(problem("must be positional"));
            }
            if p.default.is_some() {
                return Err(problem("has a default unsupported in verified calls"));
            }
            if (arg.access == Access::Mut) != p.mutable {
                return Err(problem(if p.mutable {
                    "requires a mut argument"
                } else {
                    "must be passed without mut"
                }));
            }
            let place = match nodes {
                [(Expr::Name(place), _)] => {
                    if let Some(prior) = places.insert(place, p.mutable)
                        && (prior || p.mutable)
                    {
                        return Err(problem(&format!(
                            "overlaps an aliased mutable argument `{place}`"
                        )));
                    }
                    Some(place)
                }
                _ => None,
            };
            if p.mutable {
                let Some(place) = place else {
                    return Err(problem(
                        "requires a single writable binding in verified code",
                    ));
                };
                if p.name == "_"
                    || !s.vars.contains_key(place)
                    || caller.contract.implicit.is_some_and(|(n, _)| n == place)
                {
                    return Err(problem("requires a named write-back target"));
                }
                if let Some(q) = caller.parameters.iter().find(|q| q.name == place) {
                    if q.reference {
                        return Err(problem(&format!(
                            "cannot write to read-only parameter `{place}`"
                        )));
                    }
                    // A by-value parameter passed on as mut changes only our
                    // local copy. Its caller must not assume the entry value.
                    if !q.mutable {
                        self.checked.reassigned.insert(place.clone());
                    }
                }
                writes.push((p.name, place.as_str()));
            }
            let term = self.eval(s, nodes, false)?;
            match (ty, &term) {
                (TypeName::Named(t), Term::Int(_)) if t == "i64" => (),
                (TypeName::Named(t), Term::Word(ty, _))
                    if machine::unsigned(t).as_ref() == Some(ty) =>
                {
                    ()
                }
                (TypeName::Named(t), Term::Bool(_)) if t == "bool" => (),
                (_, Term::CheckedInt { .. } | Term::Outcome { .. })
                    if self.choice_type(owner, ty, at)? == term.choice() =>
                {
                    ()
                }
                (
                    TypeName::Applied {
                        constructor,
                        arguments,
                    },
                    Term::Seq(seq),
                ) if constructor == "Vec" && (p.reference || p.mutable) => {
                    let (Some(place), [TypeName::Named(t)]) = (place, arguments.as_slice()) else {
                        return Err(problem(
                            "requires a sequence binding with a named element type",
                        ));
                    };
                    if f.generics.contains(&t.as_str()) {
                        if !scope.bind_element(t, &seq.element)
                            || (f.bounds.iter().any(|(n, _)| n == t)
                                && seq.element != "i64"
                                && !self.solver.orders.contains_key(&seq.element))
                        {
                            return Err(problem(
                                "has an incompatible generic element type or order",
                            ));
                        }
                    } else if t != &seq.element
                        || (!matches!(t.as_str(), "i64" | "bool") && machine::unsigned(t).is_none())
                    {
                        return Err(problem(&format!(
                            "cannot accept sequence elements of type {}",
                            seq.element
                        )));
                    }
                    if p.mutable {
                        if !caller
                            .parameters
                            .iter()
                            .any(|q| q.name == place && q.mutable)
                        {
                            return Err(problem(
                                "requires a mutable sequence parameter of the caller",
                            ));
                        }
                        if let Some(effects) = self.solver.stability.get_mut(place) {
                            if !self
                                .project
                                .contracts
                                .borrow()
                                .verified(owner, f)
                                .is_some_and(|summary| summary.stable.contains(p.name))
                            {
                                return Err(error(
                                    at,
                                    format!(
                                        "{name} does not prove a stable permutation of {}",
                                        p.name
                                    ),
                                ));
                            }
                            effects.push(stability::Effect::Call {
                                call: self.solver.calls.len(),
                                parameter: p.name.into(),
                            });
                        }
                    }
                }
                _ => {
                    let actual = match &term {
                        Term::Int(_) => "i64".into(),
                        Term::Word(t, _) => format!("{t:?}"),
                        Term::Bool(_) => "bool".into(),
                        Term::Seq(xs) => format!("Vec<{}>", xs.element),
                        _ => return Err(problem("uses an unsupported argument form")),
                    };
                    return Err(problem(&format!("has incompatible type `{actual}`")));
                }
            }
            scope.vars.insert(p.name.into(), term);
        }
        Ok(writes)
    }

    pub(super) fn invoke(
        &mut self,
        caller: &Function<'_>,
        s: &mut State,
        call: Direct<'_>,
    ) -> Result<Option<Term>, Diagnostic> {
        let at = call.at;
        let name = call.name;
        let Some(Item::Function(owner, index)) =
            self.project.resolve_item(self.owner, name, at, None)?
        else {
            return Ok(None);
        };
        let id = FunctionId::Free(owner, index);
        let (_, f) = self.project.function(id);
        if !f.contract.active() {
            return Ok(None);
        }
        let unsupported = |what: &str| {
            error(
                at,
                format!("verified call to {name} does not support {what}"),
            )
        };
        if s.vars.contains_key(name) {
            return Err(error(
                at,
                format!("local binding hides verified procedure {name}"),
            ));
        }
        if !f.return_origins.parameters().is_empty() {
            return Err(unsupported("borrowed results"));
        }
        if !f.const_parameters.is_empty() {
            return Err(unsupported("const parameters"));
        }
        if f.parameters.len() != call.args.len() {
            return Err(error(
                at,
                format!(
                    "verified call to {name} expects {} positional arguments, got {}",
                    f.parameters.len(),
                    call.args.len()
                ),
            ));
        }
        if f.bounds
            .iter()
            .any(|(_, bound)| !order::is_preorder(self.project, owner, bound, f.pos))
        {
            return Err(unsupported("trait bounds other than TotalPreorder"));
        }
        let module = &self.project.modules[owner];
        verify(self.project, owner, f).map_err(|e| e.in_file(&module.source))?;
        let first = self.solver.mark();
        let mut scope = s.scope();
        let writes = self.bind_call(caller, s, call, owner, f, &mut scope)?;
        if scope.elements.len() != f.generics.len() {
            return Err(unsupported("unresolved generic parameters"));
        }

        let caller_owner = std::mem::replace(&mut self.owner, owner);
        let old = std::mem::take(&mut self.old);
        let implicit = self.implicit.take();
        self.conditions(f, &mut scope, Some(at))?;
        let arguments = self.old.clone();
        // A by-value parameter can be reassigned in the procedure. Its
        // final value is private, while old(p) still denotes the actual.
        // Allocate these symbols in declaration order for stable replay.
        {
            let session = self.project.contracts.borrow();
            let summary = session.verified(owner, f).unwrap();
            if f.returns.is_some() && !summary.scalar_result {
                return Err(unsupported("this result type"));
            }
            for p in &f.parameters {
                if !p.mutable && summary.reassigned.contains(p.name) {
                    let t = self.input(&mut scope, p.ty.as_ref().unwrap(), at)?;
                    scope.vars.insert(p.name.into(), t);
                }
            }
        }
        let mut outputs = vec![];
        for (param, place) in writes {
            let mut output = scope.vars[param].clone();
            let first_fact = s.facts.len();
            if self
                .project
                .contracts
                .borrow()
                .verified(owner, f)
                .unwrap()
                .resized
                .contains(param)
            {
                if self.loop_depth != 0
                    || caller.contract.slices.contains_key(place)
                    || caller
                        .contract
                        .implicit
                        .is_some_and(|(_, src)| src == place)
                {
                    return Err(error(
                        at,
                        "resizing call requires a growable Vec outside a loop",
                    ));
                }
                self.checked.resized.insert(place.into());
                self.solver.fresh_length(&mut output, &mut s.facts, at)?;
            }
            self.solver
                .fresh_version(place, &mut output, &mut s.facts, at)?;
            scope.facts.extend_from_slice(&s.facts[first_fact..]);
            outputs.push((param.into(), place.into(), output.clone()));
            scope.vars.insert(param.into(), output.clone());
            s.vars.insert(place.into(), output);
        }
        // The result is a fresh value, even on successive calls with
        // identical arguments. Only the checked postconditions relate it
        // to the entry snapshot and the new versions of mutable arguments.
        let result = if let Some(ty) = &f.returns {
            let first_fact = s.facts.len();
            let term = self.input(s, ty, at)?;
            // The postcondition itself can index with result. Its bounds
            // must be checked with the same type facts as the caller gets.
            scope.facts.extend_from_slice(&s.facts[first_fact..]);
            scope.vars.insert("result".into(), term.clone());
            Some(term)
        } else {
            None
        };
        let index = self.solver.calls.len();
        let mut ensures = vec![];
        for (slot, clause) in f.contract.ensures.iter().enumerate() {
            let post = self.post(&scope, clause)?;
            let origin = Some(Origin::Postcondition { call: index, slot });
            scope.assume(post.clone(), origin);
            s.assume(post.clone(), origin);
            ensures.push(post);
        }
        self.owner = caller_owner;
        self.old = old;
        self.implicit = implicit;
        for g in &mut self.solver.conditions.goals[first..] {
            g.line = at.line;
            g.column = at.column;
        }
        self.solver.site(first, at, "call");
        if let Some(trace) = &mut self.solver.trace {
            trace.call(at, trace::Operation::Call { call: index });
        }
        self.solver.calls.push(Use {
            module: owner,
            function: f.name.into(),
            definition: f.pos,
            position: at,
            arguments,
            writes: outputs,
            result: result.clone(),
            first,
            end: self.solver.mark(),
            ensures,
        });
        self.checked.calls.insert(at, id);
        Ok(Some(result.unwrap_or(Term::Unit)))
    }
}
