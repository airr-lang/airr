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
    let (call, types) = typed_direct(nodes)?;
    types.is_empty().then_some(call)
}

pub(super) fn typed_direct<'a>(nodes: &'a Nodes<'a>) -> Option<(Direct<'a>, &'a [TypeName])> {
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
    if target != name {
        return None;
    }
    Some((
        Direct {
            name,
            at: *at,
            args: arguments_of(rest, arguments)?,
        },
        types,
    ))
}

type Arguments<'a> = Vec<(&'a Argument<'a>, &'a Nodes<'a>)>;

pub(super) fn arguments_of<'a>(
    mut rest: &'a Nodes<'a>,
    arguments: &'a [Argument<'a>],
) -> Option<Arguments<'a>> {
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
    rest.is_empty().then_some(args)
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
            let mut term = self.eval_as(s, nodes, false, None, Some(ty))?;
            let element_parameter = matches!(ty, TypeName::Named(n)
                if bound::element_parameter(self.project, owner, f, n)?);
            if element_parameter {
                term = term.into_element();
            } else {
                self.project_record_argument(owner, f, ty, &mut term, at)?;
            }
            match (ty, &term) {
                // Growable mutable vectors need the place and effect checks below.
                (_, arg)
                    if (!p.mutable || record::vector_item(ty).is_none())
                        && arg.matches_type(ty) =>
                {
                    ()
                }
                (TypeName::Named(t), arg)
                    if (f.generics.contains(&t.as_str())
                        && (!p.mutable || !f.bounds.iter().any(|(param, _)| param == t))
                        || !p.mutable && element_parameter)
                        && let Some(actual) = arg.element_type() =>
                {
                    if !scope.bind_element(t, &actual) {
                        return Err(problem("requires matching generic element types"));
                    }
                }
                (TypeName::Named(t), Term::Abstract(receiver))
                    if (p.reference || p.mutable) && f.generics.contains(&t.as_str()) =>
                {
                    if !scope.bind_element(t, &receiver.ty) || p.mutable && self.loop_depth != 0 {
                        return Err(problem("requires a matching trait receiver outside a loop"));
                    }
                }
                (TypeName::Named(t), Term::Record(_) | Term::Enum(_))
                    if f.generics.contains(&t.as_str()) =>
                {
                    let actual = term.nominal_type(self.project, at)?;
                    if !scope.bind_element(t, &record::element_key(self.project, &actual, at)?) {
                        return Err(problem("requires matching generic element types"));
                    }
                    scope.concrete.insert(t.clone(), actual);
                }
                (_, Term::Record(record)) if !element_parameter => {
                    if record::declaration(self.project, owner, ty, at)? != Some(record.decl)
                        || !record.matches(self.project, owner, ty, f, scope)?
                    {
                        return Err(problem("requires a matching borrowed struct"));
                    }
                    // This includes receivers selected inside a match, where
                    // the outer argument has no simple place name.
                    if s.dirty.is_some() || record.identity.is_some() {
                        self.invariants(scope, &term, Some(at))?;
                    }
                }
                (_, Term::Enum(_)) => {
                    let actual = term.nominal_type(self.project, at)?;
                    if !record::match_parameters(self.project, owner, f, scope, [(ty, &actual)])? {
                        return Err(problem("requires a matching enum"));
                    }
                }
                (
                    TypeName::Applied {
                        constructor,
                        arguments,
                    },
                    Term::Seq(seq),
                ) if constructor == "Array"
                    && let [item, TypeName::Named(n)] = arguments.as_slice()
                    && let Some(Term::Word(Ty::Usize, len)) = scope.vars.get(n) =>
                {
                    if len != &seq.len
                        || !self.match_sequence_item(owner, f, scope, item, &seq.element)?
                    {
                        return Err(problem("requires a matching array element and length"));
                    }
                }
                (
                    _,
                    Term::CheckedInt { .. } | Term::ElementOption { .. } | Term::Outcome { .. },
                ) if self.choice_type(owner, ty, at)? == term.choice() => (),
                (
                    TypeName::Applied {
                        constructor,
                        arguments,
                    },
                    Term::Seq(seq),
                ) if constructor == "Vec" && (p.reference || p.mutable) => {
                    let (Some(place), [item]) = (place, arguments.as_slice()) else {
                        return Err(problem("requires a sequence binding with one element type"));
                    };
                    if !self.match_sequence_item(owner, f, scope, item, &seq.element)? {
                        if let TypeName::Named(t) = item
                            && f.generics.contains(&t.as_str())
                        {
                            return Err(problem("has an incompatible generic element type"));
                        }
                        if self.solver.views.layout(&seq.element).is_some() {
                            return Err(problem("requires matching record element types"));
                        }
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
        types: &[TypeName],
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
        // A pure helper on unrelated arguments cannot see a half-updated
        // receiver. Passing self (or a projection) across the call can.
        if s.dirty.is_some()
            && call.args.iter().any(|(_, nodes)| {
                nodes.iter().any(|(node, _)|
            matches!(node, Expr::Name(n) if n == "self")
            || matches!(node, Expr::DottedName { name, .. } if name.starts_with("self::"))
        )
            })
        {
            self.restore_receiver(s)?;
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
        if types.is_empty() && !f.const_parameters.is_empty() {
            return Err(unsupported("inferred const parameters"));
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
        let module = &self.project.modules[owner];
        #[cfg(feature = "compiler")]
        if self.owner == 0 && owner == 0 {
            self.project.cfg.preview.record(at, f.name);
        }
        verify(self.project, owner, f).map_err(|e| e.in_file(&module.source))?;
        let first = self.solver.mark();
        let mut scope = s.scope();
        if !types.is_empty() {
            self.bind_types(&mut scope, f, types, &s.type_bindings(), at)?;
        }
        let writes = self.bind_call(caller, s, call, owner, f, &mut scope)?;
        // Check the bound on the actual item, whether supplied by a
        // Vec<T>, a single T, or both. An order alone gives no identity.
        for constraint @ (t, bound) in &f.bounds {
            let id = self.project.trait_id(owner, bound, f.pos)?;
            let actual = scope.elements.get(*t);
            if order::is_preorder(self.project, owner, bound, f.pos)
                && actual.is_some_and(|ty| ty == "i64" || self.solver.orders.contains_key(ty))
            {
                continue;
            }
            if self.project.contracts.borrow().equality_trait == Some(id)
                && actual.is_some_and(|ty| self.equality_types.contains(ty))
            {
                continue;
            }
            let receiver = f.parameters.iter().find_map(|p| {
                if matches!(&p.ty, Some(TypeName::Named(n)) if n == t)
                    && let Term::Abstract(r) = &scope.vars[p.name]
                {
                    Some(r.clone())
                } else {
                    None
                }
            });
            let Some(receiver) = receiver else {
                return Err(unsupported("a trait bound not supplied by the caller"));
            };
            if bound.call_signature
                || !receiver.supplies(self.project, owner, f, &mut scope, id, constraint)?
            {
                return Err(unsupported("a trait bound not supplied by the caller"));
            }
        }
        if f.generics
            .iter()
            .any(|name| !scope.elements.contains_key(*name))
        {
            return Err(unsupported("unresolved generic parameters"));
        }

        self.apply_summary(s, scope, id, first, at, writes, caller)
            .map(Some)
    }

    pub(super) fn apply_summary(
        &mut self,
        s: &mut State,
        mut scope: State,
        id: FunctionId,
        first: usize,
        at: Position,
        writes: Vec<(&str, &str)>,
        caller: &Function<'_>,
    ) -> Result<Term, Diagnostic> {
        let (owner, f) = self.project.function(id);
        let name = f.name;
        let caller_owner = std::mem::replace(&mut self.owner, owner);
        let old = std::mem::take(&mut self.old);
        let implicit = self.implicit.take();
        self.conditions(f, &mut scope, Some(at))?;
        let arguments = self.old.clone();
        // A by-value parameter can be reassigned in the procedure. Its
        // final value is private, while old(p) still denotes the actual.
        // Allocate these symbols in declaration order for stable replay.
        if matches!(id, FunctionId::Free(..) | FunctionId::Override(..))
            && !self.project.cfg.planned(owner, f)
        {
            let session = self.project.contracts.borrow();
            let summary = session.verified(owner, f).unwrap();
            if f.returns.is_some()
                && !summary.typed_result
                && !matches!(&f.returns, Some(TypeName::Named(name))
                    if bound::element_parameter(self.project, owner, f, name)? && scope.elements.contains_key(name))
            {
                return Err(error(
                    at,
                    format!("verified call to {name} does not support this result type"),
                ));
            }
            for p in &f.parameters {
                if !p.mutable && summary.reassigned.contains(p.name) {
                    // A generic callee can name its item differently from
                    // the caller. Keep the actual type of the input.
                    let t = if let Term::Element(ty, _) = &scope.vars[p.name] {
                        Term::Element(ty.clone(), self.solver.fresh(Sort::Int))
                    } else {
                        self.result_input(&mut scope, f, p.ty.as_ref().unwrap(), at)?
                    };
                    scope.vars.insert(p.name.into(), t);
                }
            }
        }
        let mut outputs = vec![];
        for (param, place) in writes {
            let mut output = scope.vars[param].clone();
            let first_fact = s.facts.len();
            if let Term::Abstract(receiver) = &output {
                output = self.fresh_receiver(s, receiver, at)?;
            } else if output.nominal().is_some() {
                // A whole-value replacement can change every field, including
                // vector lengths and the active variant. Preserve only its type.
                let ty = output.nominal_type(self.project, at)?;
                output = self.data_input(s, &ty, at)?;
            } else {
                let resized = if self.project.cfg.planned(owner, f) {
                    // A placeholder promises no length preservation. Never
                    // infer it from the particular write-backs in the table.
                    f.parameters.iter().any(|p| {
                        p.name == param && p.ty.as_ref().and_then(record::vector_item).is_some()
                    })
                } else {
                    self.project
                        .contracts
                        .borrow()
                        .verified(owner, f)
                        .unwrap()
                        .resized
                        .contains(param)
                };
                if resized {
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
            }
            scope.facts.extend_from_slice(&s.facts[first_fact..]);
            outputs.push((param.into(), place.into(), output.clone()));
            scope.vars.insert(param.into(), output.clone());
            s.vars.insert(place.into(), output);
        }
        // A pure indexed query reads the receiver's current snapshot.
        // Other results are fresh values constrained by the postconditions.
        let result = if let Some(ty) = &f.returns {
            let first_fact = scope.facts.len();
            let term = self.call_result(&mut scope, id, f, ty, at)?;
            // The postcondition itself can index with result. Its bounds
            // must be checked with the same type facts as the caller gets.
            s.facts.extend_from_slice(&scope.facts[first_fact..]);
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
        Ok(result.unwrap_or(Term::Unit))
    }
}
