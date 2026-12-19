use super::*;

pub(in crate::check) fn verify(
    project: &crate::modules::Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Result<(), Diagnostic> {
    if !f.contract.active() || project.contracts.borrow().verified(owner, f).is_some() {
        return Ok(());
    }
    let key = (owner, f.pos);
    {
        let mut session = project.contracts.borrow_mut();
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
                    && !session.checking.contains(&(owner, other.pos))
                    && session.verified(owner, other).is_none()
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
    if let Some(ty) = &f.returns {
        v.output = v.choice_type(owner, ty, f.pos)?;
    }
    #[cfg(feature = "compiler")]
    if project.cfg.prefix_rewrites && owner == 0 && !f.bounds.is_empty() {
        v.footprint = Some(prefix::Footprint::default());
    }
    if v.footprint.is_some() || project.contracts.borrow().track_costs {
        v.solver.trace.get_or_insert_default();
        v.solver.locals.get_or_insert_default();
    }
    v.declare_orders(f)?;
    let mut s = State::default();
    for p in &f.parameters {
        let term = v.input(
            &mut s,
            p.ty.as_ref()
                .ok_or_else(|| error(f.pos, "contract needs input types"))?,
            f.pos,
        )?;
        if p.name == "result" || s.vars.insert(p.name.into(), term).is_some() {
            return Err(error(f.pos, "invalid contract parameter"));
        }
    }
    v.conditions(f, &mut s, None)?;
    v.track_stability(f, &s)?;
    let start = v.solver.mark();
    v.checked.scalar_result = true;
    let result = v.block(f, &mut s, &f.body)?;
    v.solver.read = read::EntryRead::request(&v, f, &s, start);
    v.solver.labels.reassigned(&v.checked.reassigned);
    if !v.early_exit && f.contract.loops.is_empty() && v.solver.calls.is_empty() {
        v.solver.replay = counterexample::Snapshot::capture(f, start, &v, &s.vars, &result);
    }
    if result != Term::Exit {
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

fn writes(body: &[Statement<'_>], out: &mut HashSet<String>, grows: &mut HashSet<String>) {
    for stmt in body {
        if let Some((name, _)) = stmt.binding {
            out.insert(name.into());
        }
        if let Some((name, _, _)) = swap(&stmt.expression) {
            out.insert(name.into());
        }
        if let Some((name, _, _)) = push(&stmt.expression) {
            out.insert(name.into());
            grows.insert(name.into());
        }
        let mut expr = stmt.expression.as_slice();
        while let [inner @ .., (Expr::Propagate | Expr::Return, _)] = expr {
            expr = inner;
        }
        if let Some(call) = call::direct(expr) {
            for (arg, nodes) in call.args {
                if arg.access == crate::parser::Access::Mut
                    && let [(Expr::Name(n), _)] = nodes
                {
                    out.insert(n.clone());
                }
            }
        }
        match expr.last().map(|n| &n.0) {
            Some(Expr::If { yes, no }) => {
                writes(yes, out, grows);
                if let Some(no) = no {
                    writes(no, out, grows);
                }
            }
            Some(Expr::While { body, .. }) => writes(body, out, grows),
            _ => (),
        }
    }
}

impl Verifier<'_, '_> {
    fn block(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        body: &[Statement<'_>],
    ) -> Result<Term, Diagnostic> {
        let mut result = Term::Unit;
        for stmt in body {
            let pos = stmt.position().unwrap_or(f.pos);
            let nodes = &stmt.expression[..];
            if stmt.reference || stmt.pattern.is_some() {
                return Err(error(
                    pos,
                    "unsupported local borrow or pattern in verified code",
                ));
            }
            if let Some(goals) = f.contract.proofs.get(&pos) {
                for clause in goals {
                    let start = self.solver.mark();
                    let before = self.solver.predicates.len();
                    let goal = self.clause(s, clause)?;
                    let id = if clause.apply.is_some() {
                        self.apply_lemma(s, clause, &goal, before)?
                    } else {
                        self.solver.prove(s, clause.pos, "local proof", &goal)
                    };
                    self.solver.site(start, clause.pos, "local proof");
                    s.assume(goal, self.solver.trace.as_ref().map(|_| Origin::Goal(id)));
                }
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
                let value = self.eval(s, item, false)?;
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
                self.checked.sites.insert((pos, Operator::Index));
                if f.parameters.iter().any(|p| p.name == name && p.reference) {
                    return Err(error(pos, "slice is read-only"));
                }
                if stmt.binding.is_some() {
                    return Err(error(pos, "expected a swap statement"));
                }
                let mut xs = s.get(name, pos)?.seq(pos)?.clone();
                let start = self.solver.mark();
                let (i, j) = (self.eval(s, a, false)?, self.eval(s, b, false)?);
                let (i, j) = (i.int(pos)?, j.int(pos)?);
                xs.check(&mut self.solver, s, pos, i);
                xs.check(&mut self.solver, s, pos, j);
                if let Some(obs) = &mut self.footprint {
                    obs.access(pos, prefix::Access::Swap(i.clone(), j.clone()));
                }
                self.stable_swap(name, &xs, i, j, s, pos)?;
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
                xs.swap(i, j, pos)?;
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
            result = if stmt.destination.is_empty()
                && let Some(call) = call::direct(nodes)
                && let Some(value) = self.invoke(f, s, call)?
            {
                value
            } else {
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
                        a.facts.push(cond.clone());
                        b.facts.push(cond.not());
                        if let Some(trace) = &mut self.solver.trace {
                            trace.path.push(cond.clone());
                        }
                        let left = self.block(f, &mut a, yes)?;
                        if let Some(trace) = &mut self.solver.trace {
                            trace.path.pop();
                            trace.path.push(cond.not());
                        }
                        let right = self.block(f, &mut b, no.as_deref().unwrap_or_default())?;
                        if let Some(trace) = &mut self.solver.trace {
                            trace.path.pop();
                        }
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
                            *x = join(cond, &a.vars[n], &b.vars[n], pos)?;
                            self.solver.share(x);
                        }
                        join(cond, &left, &right, pos)?
                    }
                    _ => self.eval(s, nodes, false)?,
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
                    if f.parameters.iter().any(|p| p.name == name && p.reference) {
                        return Err(error(pos, "slice is read-only"));
                    }
                    let [
                        (Expr::Name(base), _),
                        (Expr::IndexBase(_), _),
                        index @ ..,
                        (Expr::Index { range: false }, site),
                    ] = &stmt.destination[..]
                    else {
                        return Err(error(pos, "expected a single element write"));
                    };
                    let mut xs = s.get(base, pos)?.seq(pos)?.clone();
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
                    if self.checked.stable.contains(base.as_str()) {
                        return Err(error(
                            pos,
                            "stable permutation requires verified swaps or calls",
                        ));
                    }
                    let start = self.solver.mark();
                    let index = self.eval(s, index, false)?;
                    let i = index.index(pos)?;
                    xs.check(&mut self.solver, s, pos, i);
                    self.solver.site(start, *site, "write");
                    self.checked.sites.insert((*site, Operator::Index));
                    xs.write(i, &result, pos)?;
                    self.solver.share_sequence(&mut xs);
                    s.vars.insert(name.into(), Term::Seq(xs));
                } else {
                    if stmt.binding_kind == BindingKind::Update {
                        let previous = s.get(name, pos)?;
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
        let mut modified = HashSet::new();
        let mut grows = HashSet::new();
        writes(body, &mut modified, &mut grows);
        for (name, value) in &mut s.vars {
            if !modified.contains(name) {
                continue;
            }
            if grows.contains(name) {
                self.solver.fresh_length(value, &mut s.facts, pos)?;
            }
            self.solver.fresh_version(name, value, &mut s.facts, pos)?;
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
        (Term::Seq(x), Term::Seq(y)) => Term::Seq(Seq {
            data: choose(&x.data, &y.data),
            len: choose(&x.len, &y.len),
            element: x.element.clone(),
            counts: choose(&x.counts, &y.counts),
        }),
        (Term::Int(x), Term::Int(y)) => Term::Int(choose(x, y)),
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
        _ => return Err(error(pos, "unsupported conditional result")),
    })
}
