//! Scalar floats have their own logical sort. Their integer encodings must
//! never reach ordinary integer arithmetic or generic equality.
use super::*;
mod real;
mod reduction;
use crate::value::RustNumber;
use airr_proof_ir::vc::{
    Node,
    float::{DECIDE, Op},
};
pub(super) use reduction::Summary;

pub(super) fn format(name: &str) -> Option<Format> {
    match name {
        "f32" => Some(Format::F32),
        "f64" => Some(Format::F64),
        _ => None,
    }
}

pub(super) fn width(ty: &Ty) -> Option<Format> {
    match ty {
        Ty::RustNumber(RustNumber::F32) => Some(Format::F32),
        Ty::F64 => Some(Format::F64),
        _ => None,
    }
}

pub(super) fn literal(value: &Value) -> Option<Term> {
    let (fmt, bits) = match value {
        Value::F32(bits) => (Format::F32, u64::from(*bits)),
        Value::F64(bits) => (Format::F64, *bits),
        _ => return None,
    };
    Some(Term::Float(
        fmt,
        V::from(fmt.rank(bits)),
        V::from(i128::from(bits)),
    ))
}

// Match literal inference in the executable expression checker. In
// particular, parse f32 directly, even next to an unsuffixed decimal.
pub(super) fn decimal(
    s: &State,
    stack: &[Term],
    nodes: &Nodes<'_>,
    k: usize,
    digits: &str,
    negative: bool,
    pos: Position,
) -> Result<Term, Diagnostic> {
    let narrow_operand = |node: &Expr<'_>| match node {
        Expr::Name(n) => match s.vars.get(n) {
            Some(t) => matches!(t, Term::Float(Format::F32, ..)),
            None => matches!(crate::check::named_constant(n), Some(Value::F32(_))),
        },
        Expr::TypedNumber(Value::F32(_)) => true,
        _ => false,
    };
    // At most two earlier argument boundaries precede a model operand.
    // The FMA addend shares the operands' width. Tolerances do not.
    let narrow_call = || {
        let mut start = k;
        for index in 0..3 {
            match nodes[..start].last()? {
                (
                    Expr::Callee {
                        name,
                        dotted: false,
                    },
                    _,
                ) if name.starts_with("fp::") => {
                    let width = if matches!(name.as_ref(), "fp::fma_rne" | "fp::all_between") {
                        3
                    } else {
                        2
                    };
                    if index >= width {
                        return None;
                    }
                    if name.as_ref() == "fp::all_between" && index > 0 {
                        return Some(
                            matches!(stack.get(stack.len().checked_sub(index)?), Some(Term::Seq(xs)) if xs.element == "f32"),
                        );
                    }
                    if index > 0 && matches!(stack.last(), Some(Term::Float(Format::F32, ..))) {
                        return Some(true);
                    }
                    let call = crate::parser::DirectCall::prefix(&nodes[start - 1..])?;
                    return Some(
                        call.args
                            .iter()
                            .take(width)
                            .any(|(_, arg)| matches!(arg,[(node,_)] if narrow_operand(node))),
                    );
                }
                (Expr::ArgumentValue(len), _) => start = start.checked_sub(len + 1)?,
                _ => return None,
            }
        }
        None
    };
    let narrow = match &nodes[k + 1..] {
        [(Expr::Binary(_), _), ..] => matches!(stack.last(), Some(Term::Float(Format::F32, ..))),
        [(next, _), (Expr::Binary(_), _), ..] => narrow_operand(next),
        // The lower endpoint in `lo <= x[i]` precedes the whole indexed
        // operand. Use the same width as the upper endpoint in `x[i] <= hi`.
        [
            (Expr::Name(x), _),
            (Expr::IndexBase(_), _),
            (Expr::Name(_), _),
            (Expr::Index { range: false }, _),
            (Expr::Binary(_), _),
            ..,
        ] => matches!(s.vars.get(x), Some(Term::Seq(xs)) if xs.element == "f32"),
        [(Expr::ArgumentValue(1), _), ..] => narrow_call().unwrap_or(false),
        _ => false,
    };
    let ty = if narrow {
        Ty::RustNumber(RustNumber::F32)
    } else {
        Ty::F64
    };
    Value::typed_number(&ty, digits, negative)
        .and_then(|x| literal(&x))
        .ok_or_else(|| error(pos, "invalid floating-point literal"))
}

impl Solver {
    pub(super) fn note_float_literal(&mut self, pos: Position, term: &Term) {
        if let Term::Float(fmt, _, bits) = term
            && let Node::Int(n) = bits.node()
        {
            self.floats
                .literals
                .push((pos.line, pos.column, *fmt, *n as u64));
        }
    }

    pub(super) fn fresh_float(&mut self, fmt: Format, facts: &mut Vec<V>) -> Term {
        let rank = self.fresh(Sort::Int);
        facts.push(fmt.range(&rank));
        self.floats.inputs.push((fmt, rank.clone()));
        Term::Float(fmt, rank, self.fresh(Sort::Int))
    }

    // A numerical equality can identify two operands without identifying
    // their NaN payloads. IEEE equality with a variable cannot identify the
    // zero signs. Only use a rank substitution after proving it at this site.
    fn float_operands(&mut self, s: &State, pos: Position, f: Format, x: &V, y: &V) -> (V, V) {
        let candidate = |a: &V| match a.node() {
            Node::Int(_) => Some(a.clone()),
            Node::Var(_, Sort::Int) => {
                let inf = f.infinity();
                let (lo, hi) = machine::literal_bounds(a, &s.facts, -inf - 1, inf + 1);
                (lo == hi).then(|| V::from(lo))
            }
            _ => None,
        };
        let alias = |v: &V| {
            let mut first = v;
            if matches!(v.node(), Node::Var(_, Sort::Int)) {
                for fact in &s.facts {
                    if let Node::Eq(a, b) = fact.node()
                        && matches!(
                            (a.node(), b.node()),
                            (Node::Var(_, Sort::Int), Node::Var(_, Sort::Int))
                        )
                    {
                        if a == v && b < first {
                            first = b;
                        } else if b == v && a < first {
                            first = a;
                        }
                    }
                }
            }
            first.clone()
        };
        let (a, b) = match (candidate(x), candidate(y)) {
            (Some(a), Some(b)) => (a, b),
            _ => (alias(x), alias(y)),
        };
        if &a != x || &b != y {
            self.prove(s, pos, "floating-point operands", &x.eqv(&a).and(y.eqv(&b)));
        }
        (a, b)
    }
}

impl Verifier<'_, '_> {
    #[cfg(feature = "compiler")]
    pub(super) fn note_float_identity(
        &mut self,
        s: &State,
        op: &Operator,
        a: &Term,
        b: &Term,
        result: &Term,
        pos: Position,
    ) {
        let rule = (|| {
            let (Term::Float(f, x, _), Term::Float(g, y, _), Term::Float(_, z, _)) = (a, b, result)
            else {
                return None;
            };
            let Node::Int(rhs) = y.node() else {
                return None;
            };
            if f != g || self.solver.indexed {
                return None;
            }
            let operation = match op {
                Operator::Add => Op::Add,
                Operator::Sub => Op::Sub,
                Operator::Mul => Op::Mul,
                Operator::Div => Op::Div,
                _ => return None,
            };
            let guard = f.identity_guard(operation, *rhs, x)?;
            // Only request a proof for a promising candidate. An unbounded
            // operand keeps the original operation, including its NaN choice.
            let inf = f.infinity();
            let (lo, hi) = match x.node() {
                Node::Int(r) => (*r, *r),
                _ => machine::literal_bounds(x, &s.facts, -inf - 1, inf + 1),
            };
            if lo < -inf
                || hi >= inf
                || lo > hi
                || (lo..=hi).contains(&-1) && f.evaluate(operation, -1, *rhs) != -1
            {
                return None;
            }
            self.solver
                .prove(s, pos, "strict float identity", &guard.and(z.eqv(x)));
            Some((*f, op.clone(), *rhs))
        })();
        self.checked
            .float_identities
            .entry(pos)
            .and_modify(|prior| {
                if *prior != rule {
                    *prior = None;
                }
            })
            .or_insert(rule);
    }

    /// Evaluate only closed terms. Keep local bindings (including shadowing),
    /// but never specialize an operand from a precondition or branch fact.
    pub(super) fn float_claim(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
    ) -> Result<(V, usize), Diagnostic> {
        if clause.tactic != ContractTactic::FloatDecide {
            return self.interval_claim(s, clause);
        }
        let open = || {
            error(
                clause.pos,
                "float_decide() requires a closed floating-point goal",
            )
        };
        if clause.quantifier.is_some() || !clause.steps.is_empty() {
            return Err(open());
        }
        // Inspect operands before lowering. For example, x != NaN can
        // simplify to true even if x is a free parameter.
        let mut local_float = false;
        for (expr, _) in &clause.goal {
            let local = match expr {
                Expr::Name(name) => s.vars.get(name),
                // x.to_bits() can store x in the call path.
                Expr::Call {
                    dotted: true, name, ..
                } => name
                    .rsplit_once("::")
                    .and_then(|(receiver, _)| s.vars.get(receiver)),
                _ => None,
            };
            match local {
                None => continue,
                Some(Term::Float(_, rank, _)) if matches!(rank.node(), Node::Int(_)) => {
                    local_float = true
                }
                Some(Term::Bool(x) | Term::Int(x) | Term::Word(_, x))
                    if matches!(
                        self.solver.conditions.unfold_alias(x).node(),
                        Node::Bool(_) | Node::Int(_)
                    ) =>
                {
                    continue;
                }
                _ => return Err(open()),
            }
        }
        let closed = State {
            vars: s.vars.clone(),
            ..State::default()
        };
        let start = self.solver.mark();
        let literals = self.solver.floats.literals.len();
        let goal = self.clause(&closed, clause)?;
        if self.solver.mark() != start
            || (!local_float && self.solver.floats.literals.len() == literals)
        {
            return Err(open());
        }
        let id = self.solver.prove(&closed, clause.pos, DECIDE, &goal);
        Ok((goal, id))
    }

    pub(super) fn float_binary(
        &mut self,
        s: &State,
        op: &Operator,
        a: &Term,
        b: &Term,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let (Term::Float(fmt, x, _), Term::Float(other, y, _)) = (a, b) else {
            return Err(error(
                pos,
                "expected floating-point operands of the same width",
            ));
        };
        if fmt != other {
            return Err(error(pos, "cannot mix f32 and f64 in verified expressions"));
        }
        let op = match op {
            Operator::Eq => return Ok(Term::Bool(fmt.equal(x, y))),
            Operator::Ne => return Ok(Term::Bool(fmt.equal(x, y).not())),
            Operator::Lt | Operator::Le => {
                return Ok(Term::Bool(fmt.less(x, y, *op == Operator::Le)));
            }
            Operator::Gt | Operator::Ge => {
                return Ok(Term::Bool(fmt.less(y, x, *op == Operator::Ge)));
            }
            Operator::Add => Op::Add,
            Operator::Sub => Op::Sub,
            Operator::Mul => Op::Mul,
            Operator::Div => Op::Div,
            _ => {
                return Err(error(
                    pos,
                    "unsupported floating-point operator in verified code",
                ));
            }
        };
        if self.solver.indexed {
            return Err(error(
                pos,
                "floating-point arithmetic under a binder is unsupported",
            ));
        }
        let (x, y) = self.solver.float_operands(s, pos, *fmt, x, y);
        let value = self.solver.floats.binary(
            &mut self.solver.conditions,
            (pos.line, pos.column),
            *fmt,
            op,
            x,
            y,
        );
        // Even when two evaluations have the same model result, a NaN
        // produced by one evaluation need not have the other's payload.
        Ok(Term::Float(*fmt, value, self.solver.fresh(Sort::Int)))
    }

    pub(super) fn float_root(
        &mut self,
        s: &State,
        x: &Term,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let Term::Float(Format::F64, rank, _) = x else {
            return Err(error(pos, "verified sqrt expects f64"));
        };
        if self.solver.indexed {
            return Err(error(
                pos,
                "floating-point arithmetic under a binder is unsupported",
            ));
        }
        let (rank, _) = self.solver.float_operands(s, pos, Format::F64, rank, rank);
        let value =
            self.solver
                .floats
                .sqrt64(&mut self.solver.conditions, (pos.line, pos.column), rank);
        Ok(Term::Float(
            Format::F64,
            value,
            self.solver.fresh(Sort::Int),
        ))
    }

    pub(super) fn float_bits(&mut self, x: &Term, pos: Position) -> Result<Term, Diagnostic> {
        let Term::Float(fmt, rank, nan_bits) = x else {
            return Err(error(pos, "to_bits expects a floating-point value"));
        };
        let ty = match fmt {
            Format::F32 => RustNumber::U32,
            Format::F64 => RustNumber::U64,
        };
        if !self.solver.indexed && !matches!(nan_bits.node(), Node::Int(_)) {
            self.solver.floats.observe_bits(*fmt, rank, nan_bits);
        }
        Ok(Term::Word(Ty::RustNumber(ty), fmt.bits(rank, nan_bits)))
    }

    pub(super) fn float_call(
        &mut self,
        s: &State,
        fun: &str,
        args: &[Term],
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        match (fun, args) {
            ("fp::all_between" | "fp::sum" | "fp::mean" | "fp::dot", _) => {
                self.reduction_spec(fun, args, pos)
            }
            ("fp::relative_eq" | "fp::ulps_eq" | "fp::abs_diff_eq", _) => {
                self.tolerance(s, fun, args, pos)
            }
            ("is_nan", [Term::Float(fmt, x, _)]) => Ok(Term::Bool(fmt.nan(x))),
            ("is_finite", [Term::Float(fmt, x, _)]) => Ok(Term::Bool(fmt.finite(x))),
            ("fp::same", [Term::Float(f, x, _), Term::Float(t, y, _)]) if f == t => {
                Ok(Term::Bool(x.eqv(y)))
            }
            ("fp::ftz", [Term::Float(f, x, payload)]) if !self.solver.indexed => {
                let value = self
                    .solver
                    .floats
                    .ftz((pos.line, pos.column), *f, x.clone());
                Ok(Term::Float(*f, value, payload.clone()))
            }
            (
                "fp::fma_rne",
                [
                    Term::Float(f, x, _),
                    Term::Float(g, y, _),
                    Term::Float(h, z, _),
                ],
            ) if f == g && g == h && !self.solver.indexed => {
                let (x, y) = self.solver.float_operands(s, pos, *f, x, y);
                let (z, _) = self.solver.float_operands(s, pos, *f, z, z);
                let value = self.solver.floats.fma(
                    &mut self.solver.conditions,
                    (pos.line, pos.column),
                    *f,
                    [x, y, z],
                );
                Ok(Term::Float(*f, value, self.solver.fresh(Sort::Int)))
            }
            ("fp::ftz" | "fp::fma_rne", _) => Err(error(
                pos,
                "expected same-width floating-point operands outside a binder",
            )),
            ("fp::sqrt_rne", [a, Term::Float(Format::F64, z, _)]) => {
                let Term::Float(_, expected, _) = self.float_root(s, a, pos)? else {
                    unreachable!()
                };
                Ok(Term::Bool(z.eqv(expected)))
            }
            ("fp::sqrt_rne", _) => Err(error(pos, "fp::sqrt_rne expects two f64 values")),
            (name, [a, b]) if name.ends_with("_rne") => {
                let op = match name {
                    "fp::add_rne" => Operator::Add,
                    "fp::sub_rne" => Operator::Sub,
                    "fp::mul_rne" => Operator::Mul,
                    "fp::div_rne" => Operator::Div,
                    _ => return Err(error(pos, "unknown floating-point model operation")),
                };
                self.float_binary(s, &op, a, b, pos)
            }
            _ => Err(error(
                pos,
                format!("invalid floating-point arguments to {fun}"),
            )),
        }
    }
}
