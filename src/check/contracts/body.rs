use super::*;

pub(in crate::check) fn verify(
    project: &crate::modules::Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Result<(), Diagnostic> {
    let key = (owner, f.pos);
    let visited = |session: &ContractSession, function: &Function<'_>| {
        #[cfg(feature = "compiler")]
        if session.previewed.contains(&(owner, function.pos)) {
            return true;
        }
        session.verified(owner, function).is_some()
    };
    {
        let mut session = project.contracts.borrow_mut();
        if (!f.contract.active() && !session.methods.contains_key(&key)) || visited(&session, f) {
            return Ok(());
        }
        if session.checking.len() >= 32 || !session.checking.insert(key) {
            return Err(error(
                f.pos,
                "recursive contract call or call depth exceeded",
            ));
        }
    }
    let mut result = verify_body(project, owner, f);
    let mut session = project.contracts.borrow_mut();
    if let Err(e) = &mut result
        && e.file.is_none()
        && !project.is_standard(owner)
    {
        // A later declaration may already have been verified through a call.
        // Exclude the entire active call chain and successful summaries.
        let mut pending = project.modules[owner]
            .file
            .functions
            .iter()
            .filter(|other| {
                other.contract.active()
                    && !project.cfg.planned(owner, other)
                    && !session.checking.contains(&(owner, other.pos))
                    && !visited(&session, other)
            })
            .map(|other| other.name);
        let names = pending.by_ref().take(5).collect::<Vec<_>>();
        if !names.is_empty() {
            e.message
                .push_str("\n  Verification stopped before checking the contracts of ");
            e.message.push_str(&names.join(", "));
            let rest = pending.count();
            if rest > 0 {
                e.message.push_str(&format!(" and {rest} more"));
            }
        }
    }
    session.checking.remove(&key);
    result
}

fn verify_body(
    project: &crate::modules::Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Result<(), Diagnostic> {
    if f.tile || f.is_async || f.raises.is_some() || f.infer_raises || f.allow_panic {
        return Err(error(
            f.pos,
            "contracts require a synchronous no_panic function",
        ));
    }
    if let Some((measure, at)) = f.contract.decreases {
        let tail = crate::check::inductive::verify_measure(project, owner, f, measure, at)?;
        project.contracts.borrow_mut().record_body(
            owner,
            f,
            Verification {
                tail: Some(Box::new(tail)),
                ..Default::default()
            },
        );
        return Ok(());
    }
    let mut v = Verifier::new(project, owner);
    #[cfg(feature = "compiler")]
    if project.cfg.prefix_rewrites && owner == 0 && !f.bounds.is_empty() {
        v.footprint = Some(prefix::Footprint::default());
    }
    if v.footprint.is_some() || project.contracts.borrow().track_costs {
        v.solver.trace.get_or_insert_default();
        v.solver.locals.get_or_insert_default();
    }
    let mut s = State::default();
    v.declare_bounds(&mut s, f)?;
    for p in &f.parameters {
        let term = v.parameter(&mut s, f, p)?;
        v.entry_invariants(&mut s, &term)?;
        if p.name == "result" || s.vars.insert(p.name.into(), term).is_some() {
            return Err(error(f.pos, "invalid contract parameter"));
        }
    }
    v.output = v.return_choice(f)?;
    v.conditions(f, &mut s, None)?;
    v.track_stability(f, &s)?;
    #[cfg(feature = "compiler")]
    if owner == 0 && project.cfg.preview.active {
        sample::check_rows(project, owner, f)?;
    }
    #[cfg(feature = "compiler")]
    if project.cfg.planned(owner, f) {
        // Check the signature, including clauses for a task with no samples.
        // Never put this hypothetical summary in the verified body cache.
        // Check the signature in the same order as apply_summary. The
        // caller gets fresh outputs and earlier clauses may bound the
        // arguments of a later predicate. This state is preview-only.
        for p in f.parameters.iter().filter(|p| p.mutable) {
            let value = v.parameter(&mut s, f, p)?;
            s.vars.insert(p.name.into(), value);
        }
        // A writeback-only procedure has no result symbol, just as in apply_summary.
        if let Some(ty) = &f.returns {
            let output = v.result_input(&mut s, f, ty, f.pos)?;
            s.vars.insert("result".into(), output);
        }
        for clause in &f.contract.ensures {
            let post = v.post(&s, clause)?;
            s.assume(post, None);
        }
        v.solver.check(project, owner, f, None)?;
        project
            .contracts
            .borrow_mut()
            .previewed
            .insert((owner, f.pos));
        return Ok(());
    }
    let start = v.solver.mark();
    v.checked.typed_result = true;
    v.local_proofs = Some(&f.contract.proofs);
    let result = v.block(f, &mut s, &f.body)?;
    v.solver.read = read::EntryRead::request(&v, f, &s, start);
    v.solver.labels.reassigned(&v.checked.reassigned);
    if !v.early_exit && f.contract.loops.is_empty() && v.solver.calls.is_empty() {
        v.solver.replay = counterexample::Snapshot::capture(f, start, &v, &s.vars, &result);
    }
    if result != Term::Exit {
        if !v.early_exit {
            v.checked.reduction = v.reduction_summary(f, &result);
        }
        v.postconditions(f, &mut s, result)?;
    }
    if !f.return_origins.parameters().is_empty() && f.is_generic() {
        // Generic declarations may have no concrete calls. Check the source
        // even in that case, before allowing a borrowed result to escape.
        let result = f
            .body
            .last()
            .map(|stmt| stmt.expression.as_slice())
            .unwrap_or_default();
        if !matches!(result,[(Expr::Name(n),_), (Expr::IndexBase(_),_), .., (Expr::Index{..},_)]
            if f.return_origins.parameters().iter().any(|&i| f.parameters[i].name==n))
        {
            return Err(error(
                f.pos,
                "reference return must originate from a declared parameter",
            ));
        }
    }
    if !v.early_exit
        && let Some(plan) = &v.solver.trace
        && let Some(r) = v.recurrence(plan)
    {
        let target = v
            .count_target(plan, &r)
            .ok_or_else(|| error(f.pos, "invalid counting target"))?;
        #[cfg(feature = "compiler")]
        {
            v.checked.prefix = v.prefix_body(&r, &target.program);
        }
        let plan = v.solver.trace.as_mut().unwrap();
        plan.counting = Some(Box::new(target));
        plan.recurrence = Some(Box::new(r.clone()));
        v.checked.recurrence = Some(Box::new(r));
    }
    v.checked.read = v.solver.check(project, owner, f, None)?;
    if let Some(resources) = &f.contract.resources {
        recurrence::check_resources(resources, v.checked.recurrence.as_deref())?;
    }
    project
        .contracts
        .borrow_mut()
        .record_body(owner, f, v.checked);
    Ok(())
}

// A mutation is modeled only when the receiver is a single known place.
// Any other receiver is rejected by expression checking.
fn swap<'a>(nodes: &'a Nodes<'_>) -> Option<(&'a str, &'a Nodes<'a>, &'a Nodes<'a>)> {
    let [
        (Expr::Callee { name, dotted: true }, _),
        args @ ..,
        (
            Expr::Call {
                arguments, types, ..
            },
            _,
        ),
    ] = nodes
    else {
        return None;
    };
    let name = name.strip_suffix("::swap")?;
    if arguments.len() != 2
        || arguments
            .iter()
            .any(|a| a.label.is_some() || a.access != crate::parser::Access::Read)
        || !types.is_empty()
    {
        return None;
    }
    let [left @ .., (Expr::ArgumentValue(n), _)] = args else {
        return None;
    };
    let (a, b) = left.split_at(left.len().checked_sub(*n)?);
    let [a @ .., (Expr::ArgumentValue(_), _)] = a else {
        return None;
    };
    Some((name, a, b))
}

fn push<'a>(nodes: &'a Nodes<'_>) -> Option<(&'a str, &'a Nodes<'a>, Position)> {
    let [
        (Expr::Callee { name, dotted: true }, _),
        value @ ..,
        (Expr::ArgumentValue(n), _),
        (
            Expr::Call {
                arguments, types, ..
            },
            at,
        ),
    ] = nodes
    else {
        return None;
    };
    let [arg] = arguments.as_slice() else {
        return None;
    };
    if arg.label.is_some()
        || arg.access != crate::parser::Access::Read
        || !types.is_empty()
        || *n != value.len()
    {
        return None;
    }
    Some((name.strip_suffix("::push")?, value, *at))
}

#[derive(Default)]
struct LoopWrites<'a> {
    bindings: HashSet<&'a str>,
    grows: HashSet<&'a str>,
    fields: HashMap<&'a str, HashSet<&'a str>>,
    resized_fields: HashSet<(&'a str, &'a str)>,
}

impl<'a> LoopWrites<'a> {
    fn collect(&mut self, body: &'a [Statement<'a>]) {
        for stmt in body {
            if let [(Expr::Name(base), _), (Expr::Field(field), _)] = &stmt.destination[..] {
                self.fields.entry(base).or_default().insert(field);
                self.resized_fields.insert((base, field));
            } else if let Some(target) = stmt.element_write()
                && let Some(field) = target.field
            {
                self.fields.entry(target.base).or_default().insert(field);
            } else if let Some((name, _)) = stmt.binding {
                self.bindings.insert(name);
            }
            if let Some((name, _, _)) = swap(&stmt.expression) {
                self.bindings.insert(name);
            }
            if let Some((name, _, _)) = push(&stmt.expression) {
                self.bindings.insert(name);
                self.grows.insert(name);
            }
            let mut expr = stmt.expression.as_slice();
            while let [inner @ .., (Expr::Propagate | Expr::Return, _)] = expr {
                expr = inner;
            }
            if let Some((base, field, call)) = sequence::field_update(expr) {
                self.fields.entry(base).or_default().insert(field);
                if call.name != "swap" {
                    self.resized_fields.insert((base, field));
                }
            }
            if let Some((call, _)) = call::typed_direct(expr) {
                for (arg, nodes) in call.args {
                    if arg.access == crate::parser::Access::Mut
                        && let [(Expr::Name(n), _)] = nodes
                    {
                        self.bindings.insert(n);
                    }
                }
            }
            match expr.last().map(|n| &n.0) {
                Some(Expr::If { yes, no }) => {
                    self.collect(yes);
                    if let Some(no) = no {
                        self.collect(no);
                    }
                }
                Some(Expr::While { body, .. } | Expr::For { body, .. }) => self.collect(body),
                _ => (),
            }
        }
    }
}

impl Verifier<'_, '_> {
    fn local_proof(&mut self, s: &mut State, pos: Position) -> Result<bool, Diagnostic> {
        let Some(goals) = self.local_proofs.and_then(|proofs| proofs.get(&pos)) else {
            return Ok(false);
        };
        for clause in goals {
            let start = self.solver.mark();
            if clause.tactic.is_float() {
                let (goal, id) = self.float_claim(s, clause)?;
                self.solver.site(start, clause.pos, "local proof");
                s.assume(goal, self.solver.trace.as_ref().map(|_| Origin::Goal(id)));
                continue;
            }
            let before = self.solver.predicates.len();
            let goal = self.clause(s, clause)?;
            self.open_contract_goal(s, clause, &goal)?;
            let origin = if let ContractTactic::Arithmetic(tactic, at) = clause.tactic {
                self.lift_arithmetic(s, &goal, tactic, at)?
            } else if let Some(application) = &clause.apply {
                self.apply_lemma(s, clause, &goal, before, application)?
            } else if let Some(search) = &clause.search {
                Origin::Goal(self.search_lemmas(s, clause, &goal, before, search)?)
            } else {
                Origin::Goal(self.solver.prove(s, clause.pos, "local proof", &goal))
            };
            if clause.tactic == ContractTactic::Native {
                self.solver.native_steps.extend(start..self.solver.mark());
            }
            self.solver.site(start, clause.pos, "local proof");
            s.assume(goal, self.solver.trace.as_ref().map(|_| origin));
        }
        Ok(true)
    }

    pub(super) fn on_branch(
        &mut self,
        edge: &mut State,
        guard: V,
        run: impl FnOnce(&mut Self, &mut State) -> Result<Term, Diagnostic>,
    ) -> Result<Term, Diagnostic> {
        edge.facts.push(guard.clone());
        if let Some(trace) = &mut self.solver.trace {
            trace.path.push(guard);
        }
        let value = crate::with_stack(|| run(self, edge));
        if let Some(trace) = &mut self.solver.trace {
            trace.path.pop();
        }
        value
    }

    pub(super) fn arm_if<'a>(
        &mut self,
        s: &mut State,
        (test, pos): (&V, Position),
        (yes, no): (&[Statement<'a>], Option<&[Statement<'a>]>),
        writable: &[&'a str],
        target: Option<&Term>,
        hint: Option<&TypeName>,
    ) -> Result<Term, Diagnostic> {
        let mut a = s.clone();
        let mut b = s.clone();
        let left = self.on_branch(&mut a, test.clone(), |v, edge| {
            v.arm_block(edge, yes, writable, target, hint)
        })?;
        let right = self.on_branch(&mut b, test.not(), |v, edge| {
            v.arm_block(edge, no.unwrap_or_default(), writable, target, hint)
        })?;
        for &name in writable {
            if a.vars[name] != s.vars[name] || b.vars[name] != s.vars[name] {
                let mut merged = join(test, &a.vars[name], &b.vars[name], pos)?;
                self.solver.share(&mut merged);
                s.vars.insert(name.into(), merged);
            }
        }
        if no.is_some() {
            join(test, &left, &right, pos)
        } else {
            Ok(Term::Unit)
        }
    }

    // A match is evaluated as an expression. Only locals declared in this
    // arm may change, and only its final value reaches the enclosing state.
    pub(super) fn arm_block<'a>(
        &mut self,
        s: &mut State,
        body: &[Statement<'a>],
        inherited: &[&'a str],
        target: Option<&Term>,
        result: Option<&TypeName>,
    ) -> Result<Term, Diagnostic> {
        let mut writable = inherited.to_vec();
        let mut value = Term::Unit;
        for (index, stmt) in body.iter().enumerate() {
            let pos = stmt.position().unwrap_or(Position::START);
            if !stmt.destination.is_empty() {
                return Err(error(
                    pos,
                    "field and element writes are unsupported in verified match arms",
                ));
            }
            if stmt.reference || stmt.pattern.is_some() {
                return Err(error(
                    pos,
                    "expected a simple local binding in a verified match arm",
                ));
            }
            if self.local_proof(s, pos)? {
                value = Term::Unit;
                continue;
            }
            let previous;
            let (target, hint) = match stmt.binding {
                None if index + 1 == body.len() => (target, result),
                Some((name, _)) if stmt.binding_kind == BindingKind::Update => {
                    if !writable.contains(&name) {
                        return Err(error(
                            pos,
                            "can only update writable locals declared in this match arm",
                        ));
                    }
                    previous = s.get(name, pos)?;
                    (Some(&previous), None)
                }
                _ => (None, stmt.annotation.as_ref()),
            };
            value = match &stmt.expression[..] {
                [condition @ .., (Expr::If { yes, no }, at)] => {
                    let test = self.eval(s, condition, false)?;
                    self.arm_if(
                        s,
                        (test.bool(*at)?, *at),
                        (yes, no.as_deref()),
                        &writable,
                        target,
                        hint,
                    )?
                }
                nodes => self.eval_as(s, nodes, false, target, hint)?,
            };
            if let Some((name, _)) = stmt.binding {
                if matches!(value, Term::Record(_)) {
                    self.restore_receiver(s)?;
                }
                if name == "_" && stmt.binding_kind == BindingKind::Let {
                    value = Term::Unit;
                    continue;
                }
                if name == "result" || self.implicit.as_deref() == Some(name) {
                    return Err(error(pos, "reserved contract binding"));
                }
                if stmt.binding_kind == BindingKind::Update {
                    s.vars[name].same_sort(&value, pos)?;
                } else if s.vars.contains_key(name) {
                    return Err(error(pos, "cannot shadow a verified binding"));
                } else if stmt.binding_kind == BindingKind::Declare {
                    writable.push(name);
                }
                if let Some(obs) = &mut self.footprint {
                    obs.bindings.entry(name.into()).or_default().push(pos);
                    obs.unsupported |= matches!(value, Term::Seq(_));
                }
                self.solver.share(&mut value);
                s.vars.insert(name.into(), value);
                value = Term::Unit;
            }
        }
        Ok(value)
    }

    pub(super) fn block(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        body: &[Statement<'_>],
    ) -> Result<Term, Diagnostic> {
        self.block_as(f, s, body, None)
    }

    fn block_as(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        body: &[Statement<'_>],
        target: Option<&Term>,
    ) -> Result<Term, Diagnostic> {
        let mut result = Term::Unit;
        for (index, stmt) in body.iter().enumerate() {
            let pos = stmt.position().unwrap_or(f.pos);
            let nodes = &stmt.expression[..];
            if stmt.reference || stmt.pattern.is_some() {
                return Err(error(
                    pos,
                    "unsupported local borrow or pattern in verified code",
                ));
            }
            if self.local_proof(s, pos)? {
                result = Term::Unit;
                continue;
            }
            if stmt.binding.is_none()
                && stmt.destination.is_empty()
                && self.reduction_loop(f, s, nodes)?
            {
                result = Term::Unit;
                continue;
            }
            if let Some((name, item, at)) = push(nodes) {
                if stmt.binding.is_some()
                    || !stmt.destination.is_empty()
                    || !f.parameters.iter().any(|p| p.name == name && p.mutable)
                    || f.contract.slices.contains_key(name)
                    || f.contract.implicit.is_some_and(|(_, src)| src == name)
                    || self.checked.stable.contains(name)
                {
                    return Err(error(pos, "verified push requires a growable mut Vec"));
                }
                let mut xs = s.get(name, pos)?.seq(pos)?.clone();
                let start = self.solver.mark();
                let value = self.eval(s, item, false)?.into_element();
                xs.at(&xs.len).same_sort(&value, pos)?;
                self.solver
                    .prove(s, at, "vector length after push", &xs.len.lt(i64::MAX));
                self.solver.site(start, at, "push");
                xs.data = xs.data.write(&xs.len, value.scalar(pos)?);
                xs.len = xs.len.plus(1);
                xs.counts = xs.data.counts(&xs.len);
                self.solver.share_sequence(&mut xs);
                self.checked.resized.insert(name.into());
                self.checked.sites.insert((at, Operator::Append));
                s.vars.insert(name.into(), Term::Seq(xs));
                result = Term::Unit;
                continue;
            }
            if let Some((name, a, b)) = swap(nodes) {
                if f.parameters.iter().any(|p| p.name == name && p.reference) {
                    return Err(error(pos, "slice is read-only"));
                }
                if stmt.binding.is_some() {
                    return Err(error(pos, "expected a swap statement"));
                }
                let mut xs = s.get(name, pos)?.seq(pos)?.clone();
                self.swap_elements(s, &mut xs, Some(name), (a, b), pos)?;
                self.solver.share_sequence(&mut xs);
                s.vars.insert(name.into(), Term::Seq(xs));
                result = Term::Unit;
                continue;
            }
            let (nodes, exit) = match nodes {
                [expr @ .., (Expr::Return, _)] if stmt.binding.is_none() => (expr, true),
                _ => (nodes, false),
            };
            let (nodes, propagate) = match nodes {
                [expr @ .., (Expr::Propagate, _)] => (expr, true),
                _ => (nodes, false),
            };
            if exit || propagate {
                if f.contract.resources.is_some() {
                    return Err(error(
                        pos,
                        "early exits are unsupported in resource contracts",
                    ));
                }
                self.early_exit = true;
            }
            result = if let Some(value) = self.vector_field_call(f, s, nodes)? {
                value
            } else if let Some(value) = self.receiver_call(f, s, nodes)? {
                value
            } else if stmt.destination.is_empty()
                && let Some((call, types)) = call::typed_direct(nodes)
                && let Some(value) = self.invoke(f, s, call, types)?
            {
                value
            } else {
                // Only a branch's final value flows into the enclosing
                // assignment. Early returns and ? still use the function type.
                let target = match &stmt.destination[..] {
                    _ if exit || propagate => None,
                    [(Expr::Name(base), _), (Expr::Field(field), _)]
                        if let Some(Term::Record(r)) = s.vars.get(base) =>
                    {
                        r.fields.get(*field)
                    }
                    [] if stmt.binding.is_none() && index + 1 == body.len() => target,
                    _ => None,
                };
                match nodes {
                    [(Expr::While { condition, body }, at)] => {
                        self.repeat(f, s, *at, condition, body)?;
                        Term::Unit
                    }
                    [cond @ .., (Expr::If { yes, no }, _)] => {
                        let cond = self.eval(s, cond, false)?;
                        let cond = cond.bool(pos)?;
                        let mut a = s.clone();
                        let mut b = s.clone();
                        let left = self.on_branch(&mut a, cond.clone(), |v, edge| {
                            v.block_as(f, edge, yes, target)
                        })?;
                        let right = self.on_branch(&mut b, cond.not(), |v, edge| {
                            v.block_as(f, edge, no.as_deref().unwrap_or_default(), target)
                        })?;
                        if left == Term::Exit || right == Term::Exit {
                            if left == Term::Exit && right == Term::Exit {
                                return Ok(Term::Exit);
                            }
                            if stmt.binding.is_some() || exit || propagate {
                                return Err(error(
                                    pos,
                                    "expected a standalone guard before return",
                                ));
                            }
                            let (mut alive, value) = if left == Term::Exit {
                                (b, right)
                            } else {
                                (a, left)
                            };
                            alive.vars.retain(|name, _| s.vars.contains_key(name));
                            *s = alive;
                            result = value;
                            continue;
                        }
                        // Loop exits and local proofs remain true on their own edge.
                        let start = s.facts.len() + 1;
                        for i in start..a.facts.len() {
                            s.assume(cond.implies(&a.facts[i]), a.origins.get(&i).copied());
                        }
                        for i in start..b.facts.len() {
                            s.assume(cond.not().implies(&b.facts[i]), b.origins.get(&i).copied());
                        }
                        for (n, x) in &mut s.vars {
                            // Unchanged scalars already have a shared SSA value.
                            // Rebinding them here creates spurious choices at
                            // the next join, even for an empty proof branch.
                            if matches!(x, Term::Int(_) | Term::Word(..))
                                && *x == a.vars[n] && *x == b.vars[n]
                            {
                                continue;
                            }
                            *x = join(cond, &a.vars[n], &b.vars[n], pos)?;
                            self.solver.share(x);
                        }
                        s.dirty = a.dirty.or(b.dirty);
                        join(cond, &left, &right, pos)?
                    }
                    _ => {
                        let result = f.returns.as_ref().filter(|_| {
                            exit || (stmt.binding.is_none() && index + 1 == body.len())
                        });
                        self.eval_as(s, nodes, false, target, result)?
                    }
                }
            };
            if propagate {
                result = self.propagate(f, s, result, pos)?;
            }
            if exit {
                self.postconditions(f, s, result)?;
                return Ok(Term::Exit);
            }
            if let Some((name, _)) = stmt.binding {
                if matches!(result, Term::Record(_)) {
                    self.restore_receiver(s)?;
                }
                if let Some(obs) = &mut self.footprint {
                    obs.bindings.entry(name.into()).or_default().push(pos);
                }
                if self.checked.stable.contains(name) {
                    return Err(error(
                        pos,
                        "stable permutation requires verified swaps or calls",
                    ));
                }
                if name == "result" || f.contract.implicit.is_some_and(|(n, _)| n == name) {
                    return Err(error(pos, "reserved contract binding"));
                }
                if let Some(obs) = &mut self.footprint
                    && (!stmt.destination.is_empty() || matches!(result, Term::Seq(_)))
                {
                    obs.unsupported = true;
                }
                if !stmt.destination.is_empty() {
                    if let [(Expr::Name(base), _), (Expr::Field(field), _)] = &stmt.destination[..]
                    {
                        self.assign_field(f, s, base, field, result, pos)?;
                        result = Term::Unit;
                        continue;
                    }
                    if f.parameters.iter().any(|p| p.name == name && p.reference) {
                        return Err(error(pos, "slice is read-only"));
                    }
                    let Some(target) = stmt.element_write() else {
                        return Err(error(pos, "expected a single element write"));
                    };
                    let mut xs = if let Some(field) = target.field {
                        let Some(Term::Record(record)) = s.vars.get(target.base) else {
                            return Err(error(pos, "expected a struct receiver"));
                        };
                        let Term::Seq(xs) = self.record_field(record, field, pos)? else {
                            return Err(error(pos, "expected a vector field"));
                        };
                        xs
                    } else {
                        s.get(target.base, pos)?.seq(pos)?.clone()
                    };
                    if let [
                        (
                            Expr::Number {
                                digits,
                                negative: false,
                            },
                            at,
                        ),
                    ] = stmt.expression.as_slice()
                        && let Some(t) = machine::unsigned(&xs.element)
                    {
                        let literal = super::super::unsigned_literal(&t, digits, *at)?;
                        result = Term::Word(t, V::from(i128::from(literal.unsigned().unwrap())));
                    }
                    if self.checked.stable.contains(target.base) {
                        return Err(error(
                            pos,
                            "stable permutation requires verified swaps or calls",
                        ));
                    }
                    let start = self.solver.mark();
                    let index = self.eval(s, target.index, false)?;
                    let i = index.index(pos)?;
                    xs.check(&mut self.solver, s, pos, i);
                    self.solver.site(start, target.site, "write");
                    self.checked.sites.insert((target.site, Operator::Index));
                    xs.write(i, &result.into_element(), pos)?;
                    if let Some(field) = target.field {
                        self.assign_field(f, s, target.base, field, Term::Seq(xs), pos)?;
                    } else {
                        self.solver.share_sequence(&mut xs);
                        s.vars.insert(name.into(), Term::Seq(xs));
                    }
                } else {
                    if stmt.binding_kind == BindingKind::Update {
                        let previous = s.get(name, pos)?;
                        if matches!(previous, Term::Record(_) | Term::Abstract(_)) {
                            return Err(error(pos, "cannot replace a verified receiver"));
                        }
                        if matches!(previous, Term::Seq(_)) {
                            return Err(error(
                                pos,
                                "cannot replace a verified sequence or resize a slice",
                            ));
                        }
                        previous.same_sort(&result, pos)?;
                        if f.parameters.iter().any(|p| p.name == name) {
                            self.checked.reassigned.insert(name.into());
                        }
                    } else if s.vars.contains_key(name) {
                        return Err(error(pos, "cannot shadow a verified binding"));
                    }
                    self.solver.share(&mut result);
                    s.vars.insert(name.into(), result);
                }
                result = Term::Unit;
            }
        }
        Ok(result)
    }

    fn repeat(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        pos: Position,
        cond: &Nodes<'_>,
        body: &[Statement<'_>],
    ) -> Result<(), Diagnostic> {
        let (invariants, variant) = f
            .contract
            .loops
            .get(&pos)
            .ok_or_else(|| error(pos, "verified loop needs invariant and decreases"))?;
        let mut entries = Vec::new();
        for inv in invariants {
            let start = self.solver.mark();
            let goal = self.clause(s, inv)?;
            entries.push(self.solver.prove(s, inv.pos, "invariant at entry", &goal));
            self.solver.site(start, inv.pos, "invariant at entry");
        }
        // A push changes length as well as storage. Entry facts must keep
        // their original symbols, including the old length.
        let mut writes = LoopWrites::default();
        writes.collect(body);
        let mut closed = vec![];
        for (name, value) in &mut s.vars {
            if writes.bindings.contains(name.as_str()) {
                if writes.grows.contains(name.as_str()) {
                    self.solver.fresh_length(value, &mut s.facts, pos)?;
                }
                self.solver.fresh_version(name, value, &mut s.facts, pos)?;
            }
            let Some(fields) = writes.fields.get(name.as_str()) else {
                continue;
            };
            let Term::Record(record) = value else {
                return Err(error(pos, "expected a struct receiver"));
            };
            // Element writes and swaps preserve length. Any replacement
            // or resize, even in one branch, needs a fresh length too.
            for (field, term) in &mut record.fields {
                if fields.contains(field.as_str()) {
                    if matches!(term, Term::Seq(_))
                        && writes
                            .resized_fields
                            .contains(&(name.as_str(), field.as_str()))
                    {
                        self.solver.fresh_length(term, &mut s.facts, pos)?;
                    }
                    self.solver.fresh_version(
                        &format!("{name}.{field}"),
                        term,
                        &mut s.facts,
                        pos,
                    )?;
                }
            }
            let (m, i) = record.decl;
            if !self.project.modules[m].file.structs[i]
                .invariants
                .is_empty()
            {
                if name == "self" && self.method.is_some() {
                    // The loop can span an unfinished update. Never assume
                    // the receiver invariant until it has been restored.
                    s.dirty = Some(pos);
                } else {
                    // Other mutable records must close after every write.
                    closed.push(value.clone());
                }
            }
        }
        for record in closed {
            self.invariants(s, &record, None)?;
        }
        for (inv, &entry) in invariants.iter().zip(&entries) {
            let goal = self.clause(s, inv)?;
            s.assume(
                goal,
                self.solver.trace.as_ref().map(|_| Origin::Invariant(entry)),
            );
        }
        let first_call = self.solver.trace.as_ref().map_or(0, |p| p.calls.len());
        let test = self.eval(s, cond, false)?;
        let test = test.bool(pos)?;
        let mut step = s.clone();
        step.facts.push(test.clone());
        let before = self.eval(&step, variant, true)?;
        let before = before.index(pos)?;
        let lower_bound =
            self.solver
                .prove(&step, pos, "decreases lower bound", &V::from(0).le(before));
        let body_call = self.solver.trace.as_mut().map_or(0, |p| {
            p.path.push(test.clone());
            p.calls.len()
        });
        if let Some(obs) = &mut self.footprint {
            obs.in_body = true;
        }
        self.loop_depth += 1;
        if self.block(f, &mut step, body)? == Term::Exit {
            return Err(error(pos, "unconditional exit in verified loop"));
        }
        self.loop_depth -= 1;
        if let Some(obs) = &mut self.footprint {
            obs.in_body = false;
        }
        for (inv, &entry) in invariants.iter().zip(&entries) {
            let start = self.solver.mark();
            let goal = self.clause(&step, inv)?;
            let preservation = self
                .solver
                .prove(&step, inv.pos, "invariant preservation", &goal);
            self.solver.site(start, inv.pos, "invariant preservation");
            if let Some(trace) = &mut self.solver.trace {
                trace.preservation.insert(entry, preservation);
            }
        }
        let after = self.eval(&step, variant, true)?;
        let decrease = self.solver.prove(
            &step,
            pos,
            "strict decreases",
            &after.index(pos)?.lt(before),
        );
        if let Some(trace) = &mut self.solver.trace {
            trace.path.pop();
            trace.loops.push(trace::Loop {
                position: pos,
                path: trace.path.clone(),
                entries,
                guard: test.clone(),
                lower_bound,
                decrease,
                first_call,
                body_call,
                end_call: trace.calls.len(),
            });
        }
        s.facts.push(test.not());
        Ok(())
    }
}

pub(super) fn join(cond: &V, a: &Term, b: &Term, pos: Position) -> Result<Term, Diagnostic> {
    if a == b {
        return Ok(a.clone());
    }
    a.same_sort(b, pos)?;
    let choose = |x: &V, y: &V| {
        if x == y {
            x.to_owned()
        } else {
            cond.choose(x, y)
        }
    };
    Ok(match (a, b) {
        (Term::Tuple(xs), Term::Tuple(ys)) => Term::Tuple(
            xs.iter()
                .zip(ys)
                .map(|(x, y)| join(cond, x, y, pos))
                .collect::<Result<_, _>>()?,
        ),
        (Term::Abstract(x), Term::Abstract(y)) => {
            let mut merged = x.clone();
            for (name, value) in &mut merged.fields {
                *value = join(cond, value, &y.fields[name], pos)?;
            }
            for (name, data) in &mut merged.indexed {
                *data = choose(data, &y.indexed[name]);
            }
            Term::Abstract(merged)
        }
        (Term::Record(x), Term::Record(y)) => {
            let mut merged = x.clone();
            merged.identity = x
                .identity
                .as_ref()
                .zip(y.identity.as_ref())
                .map(|(a, b)| choose(a, b));
            for (name, value) in &mut merged.fields {
                *value = join(cond, value, &y.fields[name], pos)?;
            }
            Term::Record(merged)
        }
        (Term::Enum(x), Term::Enum(y)) => {
            let mut merged = x.clone();
            merged.tag = choose(&x.tag, &y.tag);
            for (fields, other) in merged.variants.iter_mut().zip(&y.variants) {
                for (field, rhs) in fields.iter_mut().zip(other) {
                    *field = join(cond, field, rhs, pos)?;
                }
            }
            Term::Enum(merged)
        }
        (Term::Seq(x), Term::Seq(y)) => Term::Seq(Seq {
            data: choose(&x.data, &y.data),
            len: choose(&x.len, &y.len),
            element: x.element.clone(),
            counts: choose(&x.counts, &y.counts),
        }),
        (Term::Int(x), Term::Int(y)) => Term::Int(choose(x, y)),
        (Term::Float(fmt, x, a), Term::Float(_, y, b)) => {
            Term::Float(*fmt, choose(x, y), choose(a, b))
        }
        (
            Term::Outcome {
                ty,
                err_ty,
                ok: a,
                value: x,
                error: e,
            },
            Term::Outcome {
                ok: b,
                value: y,
                error: f,
                ..
            },
        ) => Term::Outcome {
            ty: ty.clone(),
            err_ty: err_ty.clone(),
            ok: choose(a, b),
            value: choose(x, y),
            error: choose(e, f),
        },
        (Term::Word(t, x), Term::Word(_, y)) => Term::Word(t.clone(), choose(x, y)),
        (
            Term::CheckedInt {
                ty,
                some: a,
                value: x,
            },
            Term::CheckedInt {
                some: b, value: y, ..
            },
        ) => Term::CheckedInt {
            ty: ty.clone(),
            some: choose(a, b),
            value: choose(x, y),
        },
        (Term::BoundedResult { ok: a, value: x }, Term::BoundedResult { ok: b, value: y }) => {
            Term::BoundedResult {
                ok: choose(a, b),
                value: choose(x, y),
            }
        }
        (Term::Bool(x), Term::Bool(y)) => Term::Bool(choose(x, y)),
        (Term::Element(t, x), Term::Element(_, y)) => Term::Element(t.clone(), choose(x, y)),
        (
            Term::ElementOption {
                element,
                some: a,
                value: x,
            },
            Term::ElementOption {
                some: b, value: y, ..
            },
        ) => Term::ElementOption {
            element: element.clone(),
            some: choose(a, b),
            value: choose(x, y),
        },
        _ => return Err(error(pos, "unsupported conditional result")),
    })
}
