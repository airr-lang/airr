use super::*;
use crate::modules::Item;
use crate::parser::MatchArm;

impl Verifier<'_, '_> {
    pub(super) fn eval(
        &mut self,
        s: &State,
        nodes: &Nodes<'_>,
        logic: bool,
    ) -> Result<Term, Diagnostic> {
        let mut stack = Vec::<Term>::new();
        let mut indices = Vec::new();
        for (k, (node, at)) in nodes.iter().enumerate() {
            let pos = *at;
            if !logic {
                match node {
                    Expr::Name(n) if self.implicit.as_ref() == Some(n) => {
                        self.checked.needs_length = true;
                    }
                    Expr::Index { range } => {
                        self.checked.sites.insert((
                            pos,
                            if *range {
                                Operator::Slice
                            } else {
                                Operator::Index
                            },
                        ));
                    }
                    Expr::Binary(op) | Expr::Unary(op) => {
                        self.checked.sites.insert((pos, op.clone()));
                    }
                    _ => (),
                }
            }
            let bad = || error(pos, "unsupported expression in verified code");
            let pop = |v: &mut Vec<Term>| v.pop().ok_or_else(bad);
            let value = match node {
                Expr::Name(n) if n == "NULL" => Term::Unit,
                Expr::Name(n) if matches!(n.as_str(), "true" | "false") => {
                    Term::Bool(V::boolean(n == "true"))
                }
                Expr::Name(n) if let Some(Value::I64(x)) = crate::check::named_constant(n) => {
                    Term::Int(V::from(x))
                }
                Expr::Name(n)
                    if let Some(x) = crate::check::named_constant(n)
                        && let Some(k) = x.unsigned() =>
                {
                    Term::Word(x.ty(), V::from(i128::from(k)))
                }
                Expr::U8(n) => Term::Word(Ty::U8, V::from(i128::from(*n))),
                Expr::U32(n) => Term::Word(
                    Ty::RustNumber(crate::value::RustNumber::U32),
                    V::from(i128::from(*n)),
                ),
                Expr::U64(n) => Term::Word(
                    Ty::RustNumber(crate::value::RustNumber::U64),
                    V::from(i128::from(*n)),
                ),
                Expr::Usize(digits) => Term::Word(
                    Ty::Usize,
                    V::from(digits.parse::<usize>().map_err(|_| bad())?),
                ),
                Expr::Name(n)
                    if !s.vars.contains_key(n) && matches!(n.as_str(), "None" | "Option::None") =>
                {
                    self.variant(n, None, pos)?
                }
                Expr::Name(n) => s.get(n, pos)?,
                Expr::DottedName { projection, .. } => self.eval(s, projection, logic)?,
                Expr::Field(field) if self.projection.as_deref() == Some(field) => {
                    // Inside a checked comparison the only observable part
                    // of either record is this one integer projection.
                    let Term::Element(_, key) = pop(&mut stack)? else {
                        return Err(bad());
                    };
                    Term::Int(key)
                }
                Expr::Field(field) if *field == "value" => {
                    let Term::Finite(v) = pop(&mut stack)? else {
                        return Err(bad());
                    };
                    if logic {
                        Term::Int(v)
                    } else {
                        Term::Natural(v)
                    }
                }
                Expr::Number { digits, negative } => {
                    let n = digits.replace('_', "").parse::<i128>().map_err(|_| bad())?;
                    let n = if *negative { -n } else { n };
                    if i64::try_from(n).is_err() && u64::try_from(n).is_err() {
                        return Err(bad());
                    }
                    Term::Int(V::from(n))
                }
                Expr::Callee { .. } | Expr::ArgumentValue(_) => continue,
                Expr::IndexBase(_) => {
                    if self.solver.trace.is_some() {
                        indices.push(self.solver.mark());
                    }
                    continue;
                }
                Expr::Unary(Operator::Neg) => {
                    let x = pop(&mut stack)?;
                    self.arithmetic(s, V::from(0).minus(x.int(pos)?), logic, pos)
                }
                Expr::Unary(Operator::IntegerCast(t)) => {
                    let a = pop(&mut stack)?;
                    self.machine_cast(s, &a, t, pos)?
                }
                Expr::Unary(Operator::Not) => {
                    let x = pop(&mut stack)?;
                    match x {
                        Term::Word(t, v) => {
                            Term::Word(t.clone(), V::from(machine::max(&t)).minus(v))
                        }
                        Term::Int(v) => Term::Int(V::from(-1).minus(v)),
                        _ => Term::Bool(x.bool(pos)?.not()),
                    }
                }
                Expr::Binary(op) => {
                    let b = pop(&mut stack)?;
                    let a = pop(&mut stack)?;
                    // A vector-to-scalar comparison preserves the input
                    // length. Keep the exact SSA snapshot for later reads.
                    if let (Term::Seq(xs), Term::Int(rhs)) = (&a, &b)
                        && xs.element == "i64"
                        && matches!(
                            op,
                            Operator::Eq
                                | Operator::Ne
                                | Operator::Lt
                                | Operator::Le
                                | Operator::Gt
                                | Operator::Ge
                        )
                    {
                        stack.push(Term::Mask {
                            data: xs.data.clone(),
                            len: xs.len.clone(),
                            op: Box::new(op.clone()),
                            rhs: rhs.clone(),
                        });
                        continue;
                    }
                    if matches!(a, Term::Word(..))
                        || matches!(b, Term::Word(..))
                        || matches!(
                            op,
                            Operator::Div
                                | Operator::Rem
                                | Operator::BitAnd
                                | Operator::BitOr
                                | Operator::BitXor
                                | Operator::ShiftLeft
                                | Operator::ShiftRight
                        )
                    {
                        let term = self.machine_binary(s, op, &a, &b, logic, pos)?;
                        self.check_machine_term(&term, pos)?;
                        stack.push(term);
                        continue;
                    }
                    a.same_sort(&b, pos)?;
                    match op {
                        Operator::Eq | Operator::Ne => {
                            let eq = match (&a, &b) {
                                (Term::Seq(x), Term::Seq(y)) if logic => {
                                    let k = self.solver.fresh(Sort::Int);
                                    x.len.eqv(&y.len).and(
                                        k.forall(
                                            k.index(&x.len)
                                                .implies(x.data.read(&k).eqv(y.data.read(&k))),
                                        ),
                                    )
                                }
                                (Term::Element(..), _) if !logic => return Err(bad()),
                                (Term::Bool(x), Term::Bool(y))
                                    if logic && *y == V::boolean(true) =>
                                {
                                    x.clone()
                                }
                                _ => a.scalar(pos)?.eqv(b.scalar(pos)?),
                            };
                            Term::Bool(if *op == Operator::Eq { eq } else { eq.not() })
                        }
                        _ => {
                            let (x, y) = (a.int(pos)?, b.int(pos)?);
                            match op {
                                Operator::Add => self.arithmetic(s, x.plus(y), logic, pos),
                                Operator::Sub => self.arithmetic(s, x.minus(y), logic, pos),
                                Operator::Mul => self.arithmetic(s, x.times(y), logic, pos),
                                Operator::Lt => Term::Bool(x.lt(y)),
                                Operator::Le => Term::Bool(x.le(y)),
                                Operator::Gt => Term::Bool(y.lt(x)),
                                Operator::Ge => Term::Bool(y.le(x)),
                                _ => return Err(bad()),
                            }
                        }
                    }
                }
                Expr::Implies(rhs) if logic => {
                    let premise = pop(&mut stack)?.bool(pos)?.clone();
                    let mut edge = s.clone();
                    edge.facts.push(premise.clone());
                    let conclusion = self.eval(&edge, rhs, true)?;
                    Term::Bool(premise.implies(conclusion.bool(pos)?))
                }
                Expr::Iff if logic => {
                    let right = pop(&mut stack)?;
                    let left = pop(&mut stack)?;
                    Term::Bool(left.bool(pos)?.eqv(right.bool(pos)?))
                }
                Expr::Logical { op, rhs } => {
                    let left = pop(&mut stack)?;
                    let x = left.bool(pos)?;
                    let and = *op == LogicalOp::And;
                    let mut edge = s.clone();
                    edge.facts.push(if and { x.to_owned() } else { x.not() });
                    if !logic && let Some(trace) = &mut self.solver.trace {
                        trace.path.push(if and { x.clone() } else { x.not() });
                    }
                    let right = self.eval(&edge, &rhs.expression, logic)?;
                    if !logic && let Some(trace) = &mut self.solver.trace {
                        trace.path.pop();
                    }
                    let y = right.bool(pos)?;
                    Term::Bool(if and { x.and(y) } else { x.or(y) })
                }
                Expr::Index { range } => {
                    let start = indices.pop().unwrap_or_else(|| self.solver.mark());
                    let end = if *range { Some(pop(&mut stack)?) } else { None };
                    let at = pop(&mut stack)?;
                    if let Term::Finite(x) | Term::Natural(x) = &at
                        && !logic
                    {
                        self.solver.prove(
                            s,
                            pos,
                            "finite index conversion",
                            &x.between(0, i64::MAX),
                        );
                    }
                    let i = at.index(pos)?;
                    let xs = pop(&mut stack)?;
                    if let Term::Mask { data, len, op, rhs } = &xs
                        && !*range
                        && logic
                    {
                        self.solver.prove(s, pos, "index bounds", &i.index(len));
                        self.solver.site(start, pos, "logical read");
                        let x = data.read(i);
                        stack.push(Term::Bool(match **op {
                            Operator::Eq => x.eqv(rhs),
                            Operator::Ne => x.eqv(rhs).not(),
                            Operator::Lt => x.lt(rhs),
                            Operator::Le => x.le(rhs),
                            Operator::Gt => rhs.lt(x),
                            Operator::Ge => rhs.le(x),
                            _ => return Err(bad()),
                        }));
                        continue;
                    }
                    let seq = xs.seq(pos)?;
                    if let Some(end) = end {
                        let j = end.int(pos)?;
                        self.solver.prove(
                            s,
                            pos,
                            "slice bounds",
                            &i.between(0, j).and(j.le(&seq.len)),
                        );
                        self.solver
                            .site(start, pos, if logic { "logical slice" } else { "slice" });
                        // A prefix keeps the original coordinate system.
                        // Retain the slice bounds obligation above.
                        let (len, data) = if i == &V::from(0) {
                            (j.clone(), seq.data.clone())
                        } else {
                            (j.minus(i), seq.data.offset(i))
                        };
                        Term::Seq(Seq {
                            counts: data.counts(&len),
                            data,
                            len,
                            element: seq.element.clone(),
                        })
                    } else {
                        seq.check(&mut self.solver, s, pos, i);
                        if !logic && let Some(obs) = &mut self.footprint {
                            obs.access(pos, prefix::Access::Read(i.clone()));
                        }
                        self.solver
                            .site(start, pos, if logic { "logical read" } else { "read" });
                        seq.at(i)
                    }
                }
                Expr::Range if logic => {
                    let b = pop(&mut stack)?;
                    let a = pop(&mut stack)?;
                    Term::Domain(a.index(pos)?.clone(), b.index(pos)?.clone())
                }
                Expr::Match(arms) => match pop(&mut stack)? {
                    Term::BoundedResult { ok, value } if logic => {
                        self.result_match(s, arms, &ok, &value, pos)?
                    }
                    Term::CheckedInt { ty, some, value } => self.checked_match(
                        s,
                        arms,
                        &some,
                        (machine::result(&ty, value), None),
                        logic,
                        pos,
                    )?,
                    Term::Outcome {
                        ty,
                        err_ty,
                        ok,
                        value,
                        error,
                    } => self.checked_match(
                        s,
                        arms,
                        &ok,
                        (
                            machine::result(&ty, value),
                            Some(machine::result(&err_ty, error)),
                        ),
                        logic,
                        pos,
                    )?,
                    _ => return Err(bad()),
                },
                Expr::Method {
                    name,
                    field_first: false,
                    arguments,
                    types,
                    ..
                } if machine::method(name)
                    && types.is_empty()
                    && arguments
                        .iter()
                        .all(|a| a.label.is_none() && a.access == crate::parser::Access::Read) =>
                {
                    let args = stack.split_off(
                        stack
                            .len()
                            .checked_sub(arguments.len() + 1)
                            .ok_or_else(bad)?,
                    );
                    self.machine_method(s, name, &args, logic, pos)?
                }
                Expr::Method {
                    name: "le",
                    field_first: false,
                    arguments,
                    types,
                    ..
                } if types.is_empty()
                    && arguments.len() == 1
                    && arguments[0].label.is_none()
                    && arguments[0].access == crate::parser::Access::Read =>
                {
                    let b = pop(&mut stack)?;
                    let a = pop(&mut stack)?;
                    self.compare(&a, &b, pos, logic)?
                }
                Expr::Method {
                    name: "len",
                    arguments,
                    types,
                    ..
                } if arguments.is_empty() && types.is_empty() => {
                    Term::Int(pop(&mut stack)?.length(pos)?)
                }
                Expr::Call {
                    name,
                    dotted,
                    arguments,
                    types,
                    ..
                } => {
                    if arguments
                        .iter()
                        .any(|a| a.label.is_some() || a.access != crate::parser::Access::Read)
                    {
                        return Err(bad());
                    }
                    let mut args =
                        stack.split_off(stack.len().checked_sub(arguments.len()).ok_or_else(bad)?);
                    let mut fun = name.as_ref();
                    if *dotted {
                        let (receiver, method) = fun.split_once("::").ok_or_else(bad)?;
                        fun = method;
                        args.insert(0, s.get(receiver, pos)?);
                    }
                    if logic
                        && !*dotted
                        && let Some(crate::modules::Item::Relation(owner, index)) =
                            self.project.resolve_item(self.owner, fun, pos, None)?
                    {
                        if !types.is_empty() {
                            return Err(error(pos, "unexpected predicate type arguments"));
                        }
                        if matches!(
                            fun,
                            "length"
                                | "old"
                                | "Seq"
                                | "indices"
                                | "Permutation"
                                | "swap"
                                | "set"
                                | "concat"
                        ) {
                            return Err(error(
                                pos,
                                format!("ambiguous logical call {fun}, qualify the predicate"),
                            ));
                        }
                        stack.push(self.predicate(s, (owner, index), fun, args, pos)?);
                        continue;
                    }
                    if !types.is_empty()
                        && !(logic
                            && fun == "Seq"
                            && types.len() == 1
                            && args.len() == 1
                            && s.matches_element(&types[0], &args[0].seq(pos)?.element))
                    {
                        return Err(error(pos, "incompatible logical type argument"));
                    }
                    match (fun, args.as_slice()) {
                        (name, args) if *dotted && machine::method(name) => {
                            self.machine_method(s, name, args, logic, pos)?
                        }
                        (_, [Term::Int(limit), Term::Int(value)])
                            if !logic
                                && !*dotted
                                && !s.vars.contains_key(fun)
                                && let Some(Item::Struct(m, i)) =
                                    self.project.resolve_item(self.owner, fun, pos, None)?
                                && self.project.modules[m].file.structs[i]
                                    .nat_bound()
                                    .is_some() =>
                        {
                            self.solver
                                .prove(s, pos, "finite index", &value.index(limit));
                            self.checked
                                .sites
                                .insert((pos, Operator::Nat(crate::value::NatOp::FromIndex)));
                            Term::Finite(value.clone())
                        }
                        (_, [Term::Finite(value)])
                            if !logic && !*dotted && !s.vars.contains_key(fun) =>
                        {
                            let ok = self.result_variant(fun, pos)?;
                            Term::BoundedResult {
                                ok: V::boolean(ok),
                                value: value.clone(),
                            }
                        }
                        ("le", [a, b]) if *dotted => self.compare(a, b, pos, logic)?,
                        (_, [a])
                            if !*dotted
                                && !s.vars.contains_key(fun)
                                && matches!(
                                    fun.rsplit("::").next(),
                                    Some("Ok" | "Err" | "Some")
                                ) =>
                        {
                            self.variant(fun, Some(a), pos)?
                        }
                        ("len", [x]) if *dotted => {
                            if !logic && let Some(obs) = &mut self.footprint {
                                obs.lengths.push(pos);
                            }
                            Term::Int(x.length(pos)?)
                        }
                        ("length", [x]) if logic => Term::Int(x.length(pos)?),
                        ("old", [_]) if logic && !*dotted => {
                            if !self.expanding.is_empty() {
                                return Err(error(pos, "pass old values explicitly to predicates"));
                            }
                            let [
                                (Expr::Callee { .. }, _),
                                (Expr::Name(n), _),
                                (Expr::ArgumentValue(1), _),
                            ] = &nodes[k.saturating_sub(3)..k]
                            else {
                                return Err(error(pos, "old expects an entry parameter"));
                            };
                            self.old
                                .get(n)
                                .cloned()
                                .ok_or_else(|| error(pos, "old requires an entry parameter"))?
                        }
                        ("Seq", [x]) if logic => Term::Seq(x.seq(pos)?.clone()),
                        ("indices", [x]) if logic => Term::Domain(V::from(0), x.length(pos)?),
                        ("Permutation", [a, b]) if logic => {
                            a.same_sort(b, pos)?;
                            let (x, y) = (a.seq(pos)?, b.seq(pos)?);
                            Term::Bool(x.len.eqv(&y.len).and(x.counts.eqv(&y.counts)))
                        }
                        ("swap", [x, a, b]) if logic => {
                            let start = self.solver.mark();
                            let mut xs = x.seq(pos)?.clone();
                            let (i, j) = (a.index(pos)?, b.index(pos)?);
                            xs.check(&mut self.solver, s, pos, i);
                            xs.check(&mut self.solver, s, pos, j);
                            self.solver.site(start, pos, "logical swap");
                            xs.swap(i, j, pos)?;
                            Term::Seq(xs)
                        }
                        ("set", [x, a, b]) if logic => {
                            let mut xs = x.seq(pos)?.clone();
                            xs.check(&mut self.solver, s, pos, a.index(pos)?);
                            xs.write(a.index(pos)?, b, pos)?;
                            Term::Seq(xs)
                        }
                        ("concat", [a, b]) if logic => {
                            a.same_sort(b, pos)?;
                            let (x, y) = (a.seq(pos)?, b.seq(pos)?);
                            Term::Seq(Seq {
                                len: x.len.plus(&y.len),
                                data: x.data.append(&x.len, &y.data),
                                counts: x.counts.sum(&y.counts),
                                element: x.element.clone(),
                            })
                        }
                        _ => {
                            return Err(error(
                                pos,
                                format!("unsupported call {name} in verified code"),
                            ));
                        }
                    }
                }
                _ => return Err(bad()),
            };
            stack.push(value);
        }
        if stack.len() != 1 {
            return Err(error(
                nodes.first().map_or(Position::START, |n| n.1),
                "expected one logical value",
            ));
        }
        Ok(stack.pop().unwrap())
    }

    // Expression matches cannot silently discard side effects.
    fn checked_match(
        &mut self,
        s: &State,
        arms: &[MatchArm<'_>],
        some: &V,
        payloads: (Term, Option<Term>),
        logic: bool,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let is_result = payloads.1.is_some();
        let bad = || {
            error(
                pos,
                if is_result {
                    "expected one expression for each standard Result variant"
                } else {
                    "expected one expression for each standard Option variant"
                },
            )
        };
        let expected = if is_result {
            self.project.std_item(&["result", "Result"], pos)?
        } else {
            self.project.std_item(&["option", "Option"], pos)?
        };
        let mut branches = [None, None];
        for arm in arms {
            let Some(Item::Variant(m, i, tag)) =
                self.project
                    .resolve_item(self.owner, &arm.variant, arm.pos, None)?
            else {
                return Err(bad());
            };
            let [body] = arm.body.as_slice() else {
                return Err(bad());
            };
            if expected != Item::Enum(m, i)
                || arm.implicit_fallback
                || !arm.references.is_empty()
                || !arm.null_fields.is_empty()
                || body.binding.is_some()
                || !body.destination.is_empty()
                || body.pattern.is_some()
            {
                return Err(bad());
            }
            let hit = matches!(
                self.project.modules[m].file.enums[i].variants[tag].0,
                "Some" | "Ok"
            );
            let value = if hit {
                Some(&payloads.0)
            } else {
                payloads.1.as_ref()
            };
            let slot = &mut branches[usize::from(hit)];
            if slot.is_some() || arm.bindings.len() != usize::from(value.is_some()) {
                return Err(bad());
            }
            let mut edge = s.clone();
            if let [name] = arm.bindings.as_slice()
                && *name != "_"
                && edge
                    .vars
                    .insert((*name).into(), value.unwrap().clone())
                    .is_some()
            {
                return Err(error(arm.pos, "match pattern shadows a binding"));
            }
            let guard = if hit { some.clone() } else { some.not() };
            edge.facts.push(guard.clone());
            if !logic && let Some(trace) = &mut self.solver.trace {
                trace.path.push(guard);
            }
            *slot = Some(self.eval(&edge, &body.expression, logic)?);
            if !logic && let Some(trace) = &mut self.solver.trace {
                trace.path.pop();
            }
        }
        let [Some(miss), Some(hit)] = branches else {
            return Err(bad());
        };
        body::join(some, &hit, &miss, pos)
    }

    fn result_variant(&self, name: &str, pos: Position) -> Result<bool, Diagnostic> {
        if let Some(Item::Variant(m, i, tag)) =
            self.project.resolve_item(self.owner, name, pos, None)?
            && self.project.std_item(&["result", "Result"], pos)? == Item::Enum(m, i)
        {
            return Ok(self.project.modules[m].file.enums[i].variants[tag].0 == "Ok");
        }
        Err(error(pos, "expected a standard Result variant"))
    }

    fn result_match(
        &mut self,
        s: &State,
        arms: &[MatchArm<'_>],
        ok: &V,
        value: &V,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let bad = || error(pos, "expected one proposition for each Result variant");
        let mut branches = [None, None];
        for arm in arms {
            let ([name], [body]) = (arm.bindings.as_slice(), arm.body.as_slice()) else {
                return Err(bad());
            };
            if !arm.references.is_empty()
                || !arm.null_fields.is_empty()
                || body.binding.is_some()
                || !body.destination.is_empty()
                || body.pattern.is_some()
            {
                return Err(bad());
            }
            let success = self.result_variant(&arm.variant, arm.pos)?;
            let slot = &mut branches[usize::from(success)];
            if slot.is_some() {
                return Err(bad());
            }
            let mut edge = s.clone();
            edge.facts.push(if success { ok.clone() } else { ok.not() });
            if *name != "_"
                && edge
                    .vars
                    .insert((*name).into(), Term::Finite(value.clone()))
                    .is_some()
            {
                return Err(error(arm.pos, "match pattern shadows a binding"));
            }
            *slot = Some(
                self.eval(&edge, &body.expression, true)?
                    .bool(arm.pos)?
                    .clone(),
            );
        }
        let [Some(err), Some(hit)] = branches else {
            return Err(bad());
        };
        Ok(Term::Bool(ok.choose(&hit, &err)))
    }

    fn arithmetic(&mut self, s: &State, value: V, logic: bool, pos: Position) -> Term {
        if !logic {
            use airr_proof_ir::vc::Node::{Add, Mul, Sub};
            if (self.project.cfg.validator.is_some()
                || self.project.cfg.rewrite_mode == crate::cfg::RewriteMode::Search)
                && let Add(x, _) | Sub(x, _) | Mul(x, _) = value.node()
            {
                let mut guards = Vec::new();
                for fact in &s.facts {
                    comparisons(x, fact, &mut guards);
                }
                guards.sort_unstable();
                guards.dedup();
                // Forget excess facts conservatively. The protocol is bounded.
                guards.truncate(512);
                self.checked
                    .input_guards
                    .entry(pos)
                    .and_modify(|old| old.retain(|g| guards.binary_search(g).is_ok()))
                    .or_insert(guards);
            }
            self.solver.prove(
                s,
                pos,
                "absence of integer overflow",
                &value.between(i64::MIN, i64::MAX),
            );
        }
        Term::Int(value)
    }
}

// Use only positive conjuncts from the current path. Ignoring unsupported
// facts widens the interval and can only make deletion harder to certify.
fn comparisons(x: &V, fact: &V, guards: &mut Vec<[i64; 2]>) {
    use airr_proof_ir::vc::Node::{And, Int, Le, Lt};
    match fact.node() {
        And(a, b) => {
            comparisons(x, a, guards);
            comparisons(x, b, guards);
        }
        Le(a, b) | Lt(a, b) => {
            // Validator.lean: lower, above, upper, below. Lean handles strictness.
            let strict = i64::from(matches!(fact.node(), Lt(..)));
            if a == x
                && let Int(n) = b.node()
                && let Ok(v) = i64::try_from(*n)
            {
                guards.push([2 + strict, v]);
            }
            if b == x
                && let Int(n) = a.node()
                && let Ok(v) = i64::try_from(*n)
            {
                guards.push([strict, v]);
            }
        }
        _ => {}
    }
}
