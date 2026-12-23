use super::*;
use crate::modules::Item;
use crate::parser::MatchArm;

impl Term {
    pub(super) fn tuple(fields: Vec<Self>, pos: Position) -> Result<Self, Diagnostic> {
        if fields.iter().all(|x| {
            matches!(
                x,
                Self::Bool(_)
                    | Self::Int(_)
                    | Self::Word(..)
                    | Self::Float(..)
                    | Self::Unit
                    | Self::Tuple(_)
            )
        }) {
            Ok(Self::Tuple(fields))
        } else {
            Err(error(pos, "verified tuples require scalar fields"))
        }
    }
}

impl Verifier<'_, '_> {
    // Use the ordinary comparison rules for each field, including the
    // width of an unsuffixed integer in e.g. result == (0, false).
    fn field_equality(
        &mut self,
        s: &State,
        a: &Term,
        b: &Term,
        pos: Position,
    ) -> Result<V, Diagnostic> {
        match (a, b) {
            (Term::Record(x), Term::Record(y)) => {
                a.same_sort(b, pos)?;
                x.fields
                    .iter()
                    .try_fold(V::boolean(true), |eq, (name, field)| {
                        Ok(eq.and(self.field_equality(s, field, &y.fields[name], pos)?))
                    })
            }
            (Term::Enum(x), Term::Enum(y)) => {
                a.same_sort(b, pos)?;
                let mut eq = x.tag.eqv(&y.tag);
                for (tag, (xs, ys)) in x.variants.iter().zip(&y.variants).enumerate() {
                    for (left, right) in xs.iter().zip(ys) {
                        eq = eq.and(
                            x.tag
                                .eqv(tag)
                                .implies(self.field_equality(s, left, right, pos)?),
                        );
                    }
                }
                Ok(eq)
            }
            (Term::Element(t, x), Term::Element(u, y)) if t == u => Ok(x.eqv(y)),
            (Term::Seq(x), Term::Seq(y)) if x.element == y.element => {
                let k = self.solver.fresh(Sort::Int);
                Ok(x.len.eqv(&y.len).and(
                    k.forall(
                        k.index(&x.len)
                            .implies(x.data.read(&k).eqv(y.data.read(&k))),
                    ),
                ))
            }
            _ if let Some(eq) = a.choice_equality(b) => {
                a.same_sort(b, pos)?;
                Ok(eq)
            }
            (Term::Tuple(xs), Term::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).try_fold(V::boolean(true), |eq, (x, y)| {
                    Ok(eq.and(self.field_equality(s, x, y, pos)?))
                })
            }
            (Term::Unit, Term::Unit) => Ok(V::boolean(true)),
            (Term::Float(f, x, _), Term::Float(t, y, _)) if f == t => Ok(f.equal(x, y)),
            (Term::Bool(x), Term::Bool(y)) | (Term::Int(x), Term::Int(y)) => Ok(x.eqv(y)),
            (Term::Word(..), _) | (_, Term::Word(..)) => self
                .machine_binary(s, &Operator::Eq, a, b, true, pos)?
                .bool(pos)
                .cloned(),
            _ => Err(a.incompatible(b, pos)),
        }
    }

    pub(super) fn eval(
        &mut self,
        s: &State,
        nodes: &Nodes<'_>,
        logic: bool,
    ) -> Result<Term, Diagnostic> {
        self.eval_as(s, nodes, logic, None, None)
    }

    pub(super) fn eval_as(
        &mut self,
        s: &State,
        nodes: &Nodes<'_>,
        logic: bool,
        target: Option<&Term>,
        result: Option<&TypeName>,
    ) -> Result<Term, Diagnostic> {
        if !logic && let Some(value) = self.reduction_value(s, nodes)? {
            return Ok(value);
        }
        let mut stack = Vec::<Term>::new();
        let mut indices = Vec::new();
        for (k, (node, at)) in nodes.iter().enumerate() {
            let pos = *at;
            let sequence = result
                .filter(|_| k + 1 == nodes.len())
                .and_then(sequence::result_type);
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
            let mut value = match node {
                Expr::Name(n) if n == "NULL" => Term::Unit,
                Expr::Name(n) if matches!(n.as_str(), "true" | "false") => {
                    Term::Bool(V::boolean(n == "true"))
                }
                Expr::Name(n) if let Some(Value::I64(x)) = crate::check::named_constant(n) => {
                    Term::Int(V::from(x))
                }
                Expr::Name(n)
                    if !s.vars.contains_key(n)
                        && let Some(x) = crate::check::named_constant(n)
                            .as_ref()
                            .and_then(float::literal) =>
                {
                    x
                }
                Expr::Name(n)
                    if let Some(x) = crate::check::named_constant(n)
                        && let Some(k) = x.unsigned() =>
                {
                    Term::Word(x.ty(), V::from(i128::from(k)))
                }
                Expr::TypedNumber(Value::I64(n)) => Term::Int(V::from(*n)),
                Expr::TypedNumber(v) if let Some(x) = float::literal(v) => x,
                Expr::TypedNumber(v) if let Some(n) = v.unsigned() => {
                    Term::Word(v.ty(), V::from(i128::from(n)))
                }
                Expr::Usize(digits) => Term::Word(
                    Ty::Usize,
                    V::from(digits.parse::<usize>().map_err(|_| bad())?),
                ),
                Expr::Name(n)
                    if !s.vars.contains_key(n) && matches!(n.as_str(), "None" | "Option::None") =>
                {
                    self.variant(n, None, pos)?
                }
                // Contracts are checked before the eager constant pass. Resolve
                // the initializer in its declaring module, after local bindings.
                Expr::Name(n)
                    if !s.vars.contains_key(n)
                        && let Some(Item::Constant(owner, index)) =
                            self.project.resolve_item(self.owner, n, pos, None)? =>
                {
                    let value = crate::check::constants::named(self.project, owner, index)?;
                    match value {
                        Value::I64(x) => Term::Int(V::from(x)),
                        Value::Bool(x) => Term::Bool(V::boolean(x)),
                        v if let Some(x) = float::literal(&v) => x,
                        v if let Some(x) = v.unsigned() => {
                            Term::Word(v.ty(), V::from(i128::from(x)))
                        }
                        _ => return Err(error(pos, "expected a scalar contract constant")),
                    }
                }
                Expr::Name(n) | Expr::Specialize { name: n, .. }
                    if !s.vars.contains_key(n)
                        && let Some(item @ Item::Variant(m, _, _)) =
                            self.project.resolve_item(self.owner, n, pos, None)?
                        && !self.project.is_standard(m) =>
                {
                    let types = match node {
                        Expr::Specialize { types, .. } => types.as_slice(),
                        _ => &[],
                    };
                    self.construct_data(s, item, types, &[], vec![], result, pos)?
                }
                Expr::Name(n) => s.get(n, pos)?,
                Expr::DottedName { projection, .. } => self.eval(s, projection, logic)?,
                Expr::Array {
                    count,
                    repeat: None,
                } if let Some((element, Some(len))) = sequence
                    && *count as i128 == len =>
                {
                    let start = stack.len().checked_sub(*count).ok_or_else(bad)?;
                    self.sequence_literal(&stack.split_off(start), element, pos)?
                }
                Expr::Expand { name, input }
                    if let Some((element, None)) = sequence
                        && !input.repeat =>
                {
                    let (owner, template) = self
                        .project
                        .expression_template(self.owner, name, pos, None, false)?;
                    if !self.project.is_standard(owner)
                        || template.name != "vec"
                        || template.callee != "c"
                        || template.splices != [0]
                    {
                        return Err(bad());
                    }
                    let items = input
                        .expressions
                        .iter()
                        .map(|expr| self.eval(s, expr, false))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.sequence_literal(&items, element, pos)?
                }
                Expr::Tuple(count) => {
                    let start = stack.len().checked_sub(*count).ok_or_else(bad)?;
                    Term::tuple(stack.split_off(start), pos)?
                }
                Expr::Field(field) if matches!(stack.last(), Some(Term::Tuple(_))) => {
                    let Term::Tuple(fields) = pop(&mut stack)? else {
                        unreachable!()
                    };
                    field
                        .parse::<usize>()
                        .ok()
                        .and_then(|i| fields.get(i))
                        .cloned()
                        .ok_or_else(|| error(pos, format!("invalid tuple field .{field}")))?
                }
                Expr::Field(field) if matches!(stack.last(), Some(Term::Record(_))) => {
                    let Term::Record(record) = pop(&mut stack)? else {
                        unreachable!()
                    };
                    self.record_field(&record, field, pos)?
                }
                Expr::Field(field) if self.projection.as_deref() == Some(field) => {
                    // Inside a checked comparison the only observable part
                    // of either record is this one integer projection.
                    let Term::Element(_, key) = pop(&mut stack)? else {
                        return Err(bad());
                    };
                    Term::Int(key)
                }
                Expr::Field(field) if matches!(stack.last(), Some(Term::Element(..))) => {
                    let Term::Element(ty, id) = pop(&mut stack)? else {
                        unreachable!()
                    };
                    self.element_field(&ty, &id, field, pos)?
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
                Expr::Number { digits, negative } if digits.contains(['.', 'e', 'E']) => {
                    float::decimal(s, &stack, nodes, k, digits, *negative, pos)?
                }
                Expr::Number { digits, negative } => {
                    let out_of_range = || {
                        error(
                            pos,
                            "integer literal outside i64 and u64 ranges in verified code",
                        )
                    };
                    let n = digits
                        .replace('_', "")
                        .parse::<i128>()
                        .map_err(|_| out_of_range())?;
                    let n = if *negative { -n } else { n };
                    if i64::try_from(n).is_err() && u64::try_from(n).is_err() {
                        return Err(out_of_range());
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
                    if let Term::Real(_) = x {
                        self.real_binary(s, &Operator::Sub, Term::Int(V::from(0)), x, pos)?
                    } else if let Term::Float(fmt, rank, bits) = x {
                        Term::Float(fmt, fmt.neg(&rank), fmt.flip_sign(&bits))
                    } else {
                        self.arithmetic(s, V::from(0).minus(x.int(pos)?), logic, pos)
                    }
                }
                Expr::Unary(Operator::ScalarCast(t)) => {
                    if t.integer_bits().is_none() {
                        return Err(error(pos, "unsupported cast target in verified code"));
                    }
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
                    let mut b = pop(&mut stack)?;
                    let mut a = pop(&mut stack)?;
                    if matches!(a, Term::Real(_)) || matches!(b, Term::Real(_)) {
                        stack.push(self.real_binary(s, op, a, b, pos)?);
                        continue;
                    }
                    if matches!(a, Term::Float(..)) || matches!(b, Term::Float(..)) {
                        let result = self.float_binary(s, op, &a, &b, pos)?;
                        #[cfg(feature = "compiler")]
                        if !logic
                            && self.project.cfg.rewrite_mode == crate::cfg::RewriteMode::Search
                            && matches!(
                                nodes[..k].last(),
                                Some((Expr::Number { .. } | Expr::TypedNumber(_), _))
                            )
                        {
                            self.note_float_identity(s, op, &a, &b, &result, pos);
                        }
                        stack.push(result);
                        continue;
                    }
                    if logic && matches!(op, Operator::Eq | Operator::Ne) {
                        a.resolve_constructor(Some(&b), &self.output, pos)?;
                        b.resolve_constructor(Some(&a), &self.output, pos)?;
                        match (&a, &b) {
                            (Term::Tuple(_) | Term::Unit | Term::Enum(_), _)
                            | (Term::Record(_), Term::Record(_)) => {
                                let eq = self.field_equality(s, &a, &b, pos)?;
                                stack.push(Term::Bool(if *op == Operator::Eq {
                                    eq
                                } else {
                                    eq.not()
                                }));
                                continue;
                            }
                            (Term::Element(t, _), Term::Bool(x)) if t == "bool" => {
                                b = Term::bool_element(x);
                            }
                            (Term::Bool(x), Term::Element(t, _)) if t == "bool" => {
                                a = Term::bool_element(x);
                            }
                            (Term::Element(..), Term::Record(r)) => {
                                b = r.element().ok_or_else(bad)?;
                            }
                            (Term::Record(r), Term::Element(..)) => {
                                a = r.element().ok_or_else(bad)?;
                            }
                            _ => (),
                        }
                    }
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
                                _ if logic && let Some(equal) = a.choice_equality(&b) => equal,
                                (Term::Seq(_), Term::Seq(_)) if logic => {
                                    self.field_equality(s, &a, &b, pos)?
                                }
                                (Term::Record(_), _) if !logic => {
                                    return Err(error(
                                        pos,
                                        "compare the fields of the record explicitly",
                                    ));
                                }
                                (Term::Element(t, _), _)
                                    if !logic && self.equality_types.contains(t) =>
                                {
                                    return Err(error(
                                        pos,
                                        "use beq for executable equality with a LawfulEq bound",
                                    ));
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
                Expr::Exists { var, domain, goal } if logic => {
                    Term::Bool(self.quantify(s, var, domain, goal, pos, true)?)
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
                        #[cfg(feature = "compiler")]
                        if let Some(value) = self
                            .sample_cells
                            .as_ref()
                            .and_then(|cells| cells.read(seq, i))
                        {
                            stack.push(value);
                            continue;
                        }
                        seq.at(i)
                    }
                }
                Expr::Range if logic => {
                    let b = pop(&mut stack)?;
                    let a = pop(&mut stack)?;
                    Term::Domain(a.index(pos)?.clone(), b.index(pos)?.clone())
                }
                Expr::If { yes, no } if logic => {
                    // Like implication, each branch can rely on its guard for
                    // partial operations. No bindings escape into either arm.
                    let test = pop(&mut stack)?.bool(pos)?.clone();
                    let mut branch = |guard: V, arm: &[crate::parser::Statement<'_>]| {
                        if let [stmt] = arm
                            && stmt.binding.is_none()
                            && stmt.pattern.is_none()
                            && stmt.destination.is_empty()
                            && !stmt.reference
                        {
                            let mut edge = s.clone();
                            edge.facts.push(guard.clone());
                            return crate::with_stack(|| self.eval(&edge, &stmt.expression, true));
                        }
                        Err(error(
                            pos,
                            "expected if c { P } else { Q } with one pure expression per branch",
                        ))
                    };
                    let yes = branch(test.clone(), yes)?;
                    let no = branch(test.not(), no.as_deref().unwrap_or_default())?;
                    match (&yes, &no) {
                        (Term::Int(_), Term::Int(_)) | (Term::Word(..), Term::Word(..)) => {
                            body::join(&test, &yes, &no, pos)?
                        }
                        _ => Term::Bool(
                            test.implies(yes.bool(pos)?)
                                .and(test.not().implies(no.bool(pos)?)),
                        ),
                    }
                }
                Expr::If { yes, no } if !logic && s.in_match_arm => {
                    // Inside a larger expression (e.g. a constructor argument),
                    // only the conditional's value can leave its scope.
                    let test = pop(&mut stack)?;
                    self.arm_if(
                        &mut s.clone(),
                        (test.bool(pos)?, pos),
                        (yes, no.as_deref()),
                        &[],
                        None,
                        None,
                    )?
                }
                Expr::Match(arms) => match pop(&mut stack)? {
                    Term::Enum(value) => {
                        self.enum_match(s, arms, &value, logic, target, result, pos)?
                    }
                    ref input if let Some((some, value)) = input.option_parts() => self
                        .checked_match(s, arms, (some, value, None), logic, target, result, pos)?,
                    Term::BoundedResult { ok, value } if logic => {
                        self.result_match(s, arms, &ok, &value, pos)?
                    }
                    Term::Outcome {
                        ty,
                        err_ty,
                        ok,
                        value,
                        error,
                    } => self.checked_match(
                        s,
                        arms,
                        (
                            &ok,
                            machine::result(&ty, value),
                            Some(machine::result(&err_ty, error)),
                        ),
                        logic,
                        target,
                        result,
                        pos,
                    )?,
                    _ => return Err(bad()),
                },
                Expr::Method {
                    name,
                    arguments,
                    types,
                    field_first: false,
                    ..
                } if types.is_empty()
                    && arguments
                        .iter()
                        .all(|a| a.label.is_none() && a.access == crate::parser::Access::Read)
                    && let Some(base) = stack.len().checked_sub(arguments.len() + 1)
                    && let Term::Abstract(receiver) = &stack[base] =>
                {
                    let result =
                        self.bound_read(s, receiver, name, &stack[base + 1..], pos, logic)?;
                    stack.truncate(base);
                    result
                }
                Expr::Method {
                    name,
                    arguments,
                    types,
                    field_first: false,
                    ..
                } if types.is_empty()
                    && arguments
                        .iter()
                        .all(|a| a.label.is_none() && a.access == crate::parser::Access::Read)
                    && let Some(base) = stack.len().checked_sub(arguments.len() + 1)
                    && matches!(stack[base], Term::Record(_)) =>
                {
                    let result = self.read_method(
                        s,
                        (&stack[base], None),
                        name,
                        &stack[base + 1..],
                        pos,
                        logic,
                    )?;
                    stack.truncate(base);
                    result
                }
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
                    name: name @ ("le" | "beq"),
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
                    if *name == "beq" {
                        self.equal_elements(&a, &b, pos, logic)?
                    } else {
                        self.compare(&a, &b, pos, logic)?
                    }
                }
                Expr::Method {
                    name: "sqrt",
                    arguments,
                    types,
                    ..
                } if arguments.is_empty() && types.is_empty() => {
                    self.float_root(s, &pop(&mut stack)?, pos)?
                }
                Expr::Method {
                    name: "to_bits",
                    arguments,
                    types,
                    ..
                } if logic && arguments.is_empty() && types.is_empty() => {
                    self.float_bits(&pop(&mut stack)?, pos)?
                }
                Expr::Method {
                    name: "is_empty",
                    arguments,
                    types,
                    ..
                } if arguments.is_empty() && types.is_empty() => {
                    Term::Bool(pop(&mut stack)?.seq(pos)?.len.eqv(0))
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
                        .any(|a| a.access != crate::parser::Access::Read)
                    {
                        return Err(bad());
                    }
                    let mut args =
                        stack.split_off(stack.len().checked_sub(arguments.len()).ok_or_else(bad)?);
                    // A qualified receiver such as f32::NAN is parsed as
                    // part of the call path, without a separate method node.
                    if logic
                        && types.is_empty()
                        && args.is_empty()
                        && let Some(receiver) = name.strip_suffix("::to_bits")
                        && !s.vars.contains_key(receiver)
                        && let Some(x) = crate::check::named_constant(receiver)
                            .as_ref()
                            .and_then(float::literal)
                    {
                        self.solver.note_float_literal(pos, &x);
                        stack.push(self.float_bits(&x, pos)?);
                        continue;
                    }
                    // The specification namespace exists only in contracts.
                    // A user module or import called fp keeps its meaning.
                    if logic
                        && !*dotted
                        && types.is_empty()
                        && matches!(
                            name.as_ref(),
                            "fp::same"
                                | "fp::add_rne"
                                | "fp::sub_rne"
                                | "fp::mul_rne"
                                | "fp::div_rne"
                                | "fp::sqrt_rne"
                                | "fp::fma_rne"
                                | "fp::ftz"
                                | "fp::all_between"
                                | "fp::sum"
                                | "fp::mean"
                                | "fp::dot"
                                | "fp::relative_eq"
                                | "fp::ulps_eq"
                                | "fp::abs_diff_eq"
                        )
                        && !s.vars.contains_key("fp")
                        && self
                            .project
                            .resolve_item(self.owner, "fp", pos, None)?
                            .is_none()
                    {
                        if arguments.iter().any(|a| a.label.is_some()) {
                            return Err(bad());
                        }
                        stack.push(self.float_call(s, name, &args, pos)?);
                        continue;
                    }
                    if !*dotted
                        && !name.starts_with("Self::")
                        && !s.vars.contains_key(name.as_ref())
                        && let Some(item @ (Item::Struct(m, _) | Item::Variant(m, _, _))) =
                            self.project.resolve_item(self.owner, name, pos, None)?
                        && !self.project.is_standard(m)
                        // Bounded Nat constructors need the finite index proof below.
                        && !matches!(item, Item::Struct(_, i)
                            if self.project.modules[m].file.structs[i].nat_bound().is_some())
                    {
                        let term =
                            self.construct_data(s, item, types, arguments, args, result, pos)?;
                        if !logic && let Item::Struct(m, i) = item {
                            self.checked.record_writes.insert((pos, m, i));
                        }
                        stack.push(term);
                        continue;
                    }
                    if arguments.iter().any(|a| a.label.is_some()) {
                        return Err(bad());
                    }
                    let mut fun = name.as_ref();
                    let mut receiver_name = None;
                    if *dotted {
                        let (receiver, method) = fun.rsplit_once("::").ok_or_else(bad)?;
                        receiver_name = Some(receiver);
                        fun = method;
                        let value = if let Some((base, field)) = receiver.split_once("::") {
                            match s.get(base, pos)? {
                                Term::Record(record) => self.record_field(&record, field, pos)?,
                                Term::Element(ty, id) => {
                                    self.element_field(&ty, &id, field, pos)?
                                }
                                _ => return Err(bad()),
                            }
                        } else {
                            s.get(receiver, pos)?
                        };
                        args.insert(0, value);
                    }
                    // Self::get(v, i) denotes the same observation as
                    // v.get(i). Self is a proof binder, not a module.
                    if logic
                        && types.is_empty()
                        && (*dotted || fun.starts_with("Self::"))
                        && let [Term::Observations { receiver, fields }, rest @ ..] =
                            args.as_slice()
                    {
                        let method = fun.strip_prefix("Self::").unwrap_or(fun);
                        stack.push(self.law_read(s, receiver, fields, method, rest, pos)?);
                        continue;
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
                    if logic
                        && !*dotted
                        && fun == "Seq"
                        && let [x] = &args[..]
                    {
                        let xs = self.sequence_model(s, x, pos)?;
                        if !types.is_empty()
                            && !matches!(&types[..], [t] if s.matches_element(t, &xs.element))
                        {
                            return Err(error(pos, "incompatible logical type argument"));
                        }
                        stack.push(Term::Seq(xs));
                        continue;
                    }
                    if !types.is_empty() {
                        return Err(error(pos, "incompatible logical type argument"));
                    }
                    match (fun, args.as_slice()) {
                        ("to_real", [x])
                            if logic
                                && !*dotted
                                && !s.vars.contains_key(fun)
                                && self
                                    .project
                                    .resolve_item(self.owner, fun, pos, None)?
                                    .is_none() =>
                        {
                            self.to_real(x, pos)?
                        }
                        ("abs", [Term::Real(x)])
                            if logic
                                && !*dotted
                                && !s.vars.contains_key(fun)
                                && match self.project.resolve_item(self.owner, fun, pos, None)? {
                                    None => true,
                                    Some(Item::TraitMethod(id, _)) => {
                                        self.project.is_standard(id.owner)
                                            && self.project.trait_decl(id).name == "Abs"
                                    }
                                    _ => false,
                                } =>
                        {
                            Term::Real(Box::new(airr_proof_ir::vc::float::real::Real::Abs(
                                x.clone(),
                            )))
                        }
                        ("sqrt", [x]) if *dotted => self.float_root(s, x, pos)?,
                        (_, [x])
                            if !*dotted
                                && !s.vars.contains_key(fun)
                                && let Some(Item::TraitMethod(id, slot)) =
                                    self.project.resolve_item(self.owner, fun, pos, None)?
                                && self.project.is_standard(id.owner)
                                && self.project.trait_decl(id).name == "Sqrt"
                                && self.project.trait_decl(id).methods[slot].function.name
                                    == "sqrt" =>
                        {
                            self.float_root(s, x, pos)?
                        }
                        ("to_bits", [x]) if logic && *dotted => self.float_bits(x, pos)?,
                        ("is_nan" | "is_finite", _)
                            if !*dotted
                                && !s.vars.contains_key(fun)
                                && self
                                    .project
                                    .resolve_item(self.owner, fun, pos, None)?
                                    .is_none() =>
                        {
                            self.float_call(s, fun, &args, pos)?
                        }
                        ("c", items)
                            if !*dotted
                                && let Some((element, None)) = sequence
                                && !s.vars.contains_key(fun)
                                && self
                                    .project
                                    .resolve_item(self.owner, fun, pos, None)?
                                    .is_none() =>
                        {
                            self.sequence_literal(items, element, pos)?
                        }
                        (name, [Term::Abstract(receiver), rest @ ..]) if *dotted => {
                            self.bound_read(s, receiver, name, rest, pos, logic)?
                        }
                        (name, [receiver @ Term::Record(_), rest @ ..]) if *dotted => {
                            self.read_method(s, (receiver, receiver_name), name, rest, pos, logic)?
                        }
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
                        ("beq", [a, b]) if *dotted => self.equal_elements(a, b, pos, logic)?,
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
                        ("is_empty", [Term::Seq(xs)]) if *dotted => Term::Bool(xs.len.eqv(0)),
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
            if let Term::Float(_, rank, bits) = &value {
                if matches!(node, Expr::Number { .. } | Expr::TypedNumber(_))
                    || matches!(node, Expr::Name(n) if !s.vars.contains_key(n))
                {
                    self.solver.note_float_literal(pos, &value);
                }
                for x in [rank, bits] {
                    self.solver
                        .conditions
                        .check_expression(x, Sort::Int, &mut self.formula_fuel)
                        .map_err(|why| error(pos, why.to_string()))?;
                }
            }
            // A field constructor can supply a missing Option/Result type
            // even when the enclosing function returns a different model.
            if matches!(
                nodes.get(k + 1),
                Some((Expr::Method { .. } | Expr::Match(_), _))
            ) || self.output.is_some()
                && matches!(nodes.get(k + 1), Some((Expr::ArgumentValue(_), _)))
            {
                value.resolve_constructor(None, &self.output, pos)?;
            }
            stack.push(value);
        }
        if stack.len() != 1 {
            return Err(error(
                nodes.first().map_or(Position::START, |n| n.1),
                "expected one logical value",
            ));
        }
        let mut value = stack.pop().unwrap();
        let pos = nodes.last().unwrap().1;
        // A call argument can supply its own concrete choice type. Generic
        // method results still need the shape instantiated on the receiver.
        if matches!(value, Term::Constructor(_))
            && let Some(ty) = result
            && let Some(shape) = self.choice_type(self.owner, ty, pos)?
        {
            value.resolve_constructor(target, &Some(shape), pos)?;
        } else {
            value.resolve_constructor(target, &self.output, pos)?;
        }
        Ok(value)
    }

    pub(super) fn match_arm(
        &mut self,
        mut edge: State,
        arm: &MatchArm<'_>,
        guard: &V,
        logic: bool,
        target: Option<&Term>,
        result: Option<&TypeName>,
    ) -> Result<Term, Diagnostic> {
        if logic {
            if let [stmt] = arm.body.as_slice()
                && stmt.binding.is_none()
                && stmt.pattern.is_none()
                && stmt.destination.is_empty()
                && !stmt.reference
            {
                edge.facts.push(guard.clone());
                return self.eval_as(&edge, &stmt.expression, true, target, result);
            }
            return Err(error(
                arm.pos,
                "expected one pure expression per contract match arm",
            ));
        }
        edge.in_match_arm = true;
        self.on_branch(&mut edge, guard.clone(), |v, state| {
            v.arm_block(state, &arm.body, &[], target, result)
        })
    }

    fn checked_match(
        &mut self,
        s: &State,
        arms: &[MatchArm<'_>],
        (some, success, failure): (&V, Term, Option<Term>),
        logic: bool,
        target: Option<&Term>,
        result: Option<&TypeName>,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let is_result = failure.is_some();
        let bad = || {
            error(
                pos,
                if is_result {
                    "expected one arm for each standard Result variant"
                } else {
                    "expected one arm for each standard Option variant"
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
            if expected != Item::Enum(m, i)
                || arm.implicit_fallback
                || !arm.references.is_empty()
                || !arm.null_fields.is_empty()
            {
                return Err(bad());
            }
            let hit = matches!(
                self.project.modules[m].file.enums[i].variants[tag].0,
                "Some" | "Ok"
            );
            let value = if hit {
                Some(&success)
            } else {
                failure.as_ref()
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
            *slot = Some(self.match_arm(edge, arm, &guard, logic, target, result)?);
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
