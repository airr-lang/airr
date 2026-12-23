//! Exact projections are specification-only. The ordinary solver has to
//! prove each suggested input interval before a comparison can be used.
use super::*;
use airr_proof_ir::vc::float::real::{Bound, Comparison, DOMAIN, Method, Real, Relation};

impl Verifier<'_, '_> {
    pub(in crate::check::contracts) fn to_real(
        &self,
        x: &Term,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let Term::Float(f, rank, _) = x else {
            return Err(error(pos, "to_real expects a floating-point operand"));
        };
        if let Node::Int(r) = rank.node()
            && !(-f.infinity()..f.infinity()).contains(r)
        {
            return Err(error(pos, "to_real requires a finite value"));
        }
        Ok(Term::Real(Box::new(Real::Float(*f, rank.clone()))))
    }

    pub(super) fn interval_claim(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
    ) -> Result<(V, usize), Diagnostic> {
        let (method, name) = match clause.tactic {
            ContractTactic::Interval => (Method::Interval, "interval"),
            ContractTactic::Roundoff => (Method::Roundoff, "roundoff"),
            _ => unreachable!(),
        };
        let start = self.solver.mark();
        let before = self.solver.floats.comparisons.len();
        let old = self.solver.real_method.replace(method);
        let goal = self.clause(s, clause);
        self.solver.real_method = old;
        let goal = goal?;
        if self.solver.floats.comparisons.len() == before {
            return Err(error(
                clause.pos,
                format!("{name}() expects a real comparison"),
            ));
        }
        let id = self.solver.prove(s, clause.pos, name, &goal);
        self.solver.native_steps.extend(start..=id);
        Ok((goal, id))
    }

    fn real_compare(
        &mut self,
        s: &State,
        a: Real,
        relation: Relation,
        b: Real,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        if self.solver.indexed {
            return Err(error(pos, "real projection under a binder is unsupported"));
        }
        let method = self.solver.real_method.unwrap_or(Method::Roundoff);
        let mut next = self.solver.mark();
        let check = Comparison::with_reductions(
            &self.solver.floats.steps,
            &self.solver.floats.reductions,
            method,
            a,
            relation,
            b,
            |format, rank| {
                let inf = format.infinity();
                let (lo, hi) = machine::literal_bounds(rank, &s.facts, -inf, inf - 1);
                let goal = next;
                next += 1;
                Ok(Bound {
                    format,
                    rank: rank.clone(),
                    lo,
                    hi,
                    goal,
                })
            },
        )
        .map_err(|why| error(pos, why.to_string()))?;
        for input in &check.inputs {
            let goal = self
                .solver
                .prove(s, pos, DOMAIN, &input.rank.between(input.lo, input.hi));
            debug_assert_eq!(input.goal, goal);
        }
        let result = check.value;
        self.solver.floats.comparisons.push(check);
        Ok(Term::Bool(V::boolean(result)))
    }

    pub(in crate::check::contracts) fn real_binary(
        &mut self,
        s: &State,
        op: &Operator,
        a: Term,
        b: Term,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let operand = |v| match v {
            Term::Real(x) => Ok(x),
            Term::Float(f, x, _) if matches!(x.node(), Node::Int(_)) => {
                Ok(Box::new(Real::Float(f, x)))
            }
            Term::Int(ref x) | Term::Word(_, ref x) if let Node::Int(i) = x.node() => {
                Ok(Box::new(Real::Integer(*i)))
            }
            _ => Err(error(
                pos,
                "expected an exact value, use to_real for a float variable",
            )),
        };
        let (a, b) = (operand(a)?, operand(b)?);
        let operation = match op {
            Operator::Add => Op::Add,
            Operator::Sub => Op::Sub,
            Operator::Mul => Op::Mul,
            Operator::Div => Op::Div,
            Operator::Le => return self.real_compare(s, *a, Relation::Le, *b, pos),
            Operator::Ge => return self.real_compare(s, *b, Relation::Le, *a, pos),
            Operator::Lt => return self.real_compare(s, *a, Relation::Lt, *b, pos),
            Operator::Gt => return self.real_compare(s, *b, Relation::Lt, *a, pos),
            Operator::Eq | Operator::Ne => {
                let result = self.real_compare(s, *a, Relation::Eq, *b, pos)?;
                return if *op == Operator::Ne {
                    Ok(Term::Bool(result.bool(pos)?.not()))
                } else {
                    Ok(result)
                };
            }
            _ => return Err(error(pos, "unsupported exact real operator")),
        };
        Ok(Term::Real(Box::new(Real::Binary(operation, a, b))))
    }

    pub(super) fn tolerance(
        &mut self,
        s: &State,
        name: &str,
        args: &[Term],
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let invalid = || error(pos, format!("invalid tolerance or operands for {name}"));
        let [Term::Float(f, x, _), Term::Float(g, y, _), limit, rest @ ..] = args else {
            return Err(invalid());
        };
        if f != g {
            return Err(invalid());
        }
        let equal = f.equal(x, y);
        if name == "fp::ulps_eq" {
            let (Term::Int(n) | Term::Word(_, n)) = limit else {
                return Err(invalid());
            };
            let Node::Int(k) = n.node() else {
                return Err(invalid());
            };
            if *k < 0 || !rest.is_empty() {
                return Err(invalid());
            }
            // IEEE equality identifies the two zeros. Negative magnitudes
            // therefore start at -1 for the least negative subnormal.
            let index = |a: &V| a.lt(0).choose(&a.plus(1), a);
            if let (Node::Int(a), Node::Int(b)) = (x.node(), y.node()) {
                if !(-f.infinity()..f.infinity()).contains(a)
                    || !(-f.infinity()..f.infinity()).contains(b)
                {
                    return Ok(Term::Bool(equal));
                }
                let key = |v: i128| v + i128::from(v < 0);
                let delta = Real::Binary(
                    Op::Sub,
                    Box::new(Real::Integer(key(*a))),
                    Box::new(Real::Integer(key(*b))),
                );
                return self.real_compare(
                    s,
                    Real::Abs(Box::new(delta)),
                    Relation::Le,
                    Real::Integer(*k),
                    pos,
                );
            }
            let diff = index(x).minus(index(y));
            let close = diff.between(-k, *k);
            return Ok(Term::Bool(
                equal.or(f.finite(x).and(f.finite(y)).and(close)),
            ));
        }
        let tol = |t: &Term| match t {
            Term::Float(h, r, _)
                if let Node::Int(i) = r.node()
                    && (-1..h.infinity()).contains(i) =>
            {
                Ok(Real::Float(*h, r.clone()))
            }
            Term::Int(n) | Term::Word(_, n)
                if let Node::Int(i) = n.node()
                    && *i >= 0 =>
            {
                Ok(Real::Integer(*i))
            }
            _ => Err(invalid()),
        };
        let abs = |v| Real::Abs(Box::new(v));
        let max = |a, b| Real::Max(Box::new(a), Box::new(b));
        let a = Real::Float(*f, x.clone());
        let b = Real::Float(*f, y.clone());
        let bound = match (name, rest) {
            ("fp::abs_diff_eq", []) => tol(limit)?,
            ("fp::relative_eq", [] | [_]) => {
                let scale = max(abs(a.clone()), abs(b.clone()));
                let relative = Real::Binary(Op::Mul, Box::new(tol(limit)?), Box::new(scale));
                if let [floor] = rest {
                    max(tol(floor)?, relative)
                } else {
                    relative
                }
            }
            _ => return Err(invalid()),
        };
        let special =
            |r: &V| matches!(r.node(),Node::Int(i) if !(-f.infinity()..f.infinity()).contains(i));
        if special(x) || special(y) {
            return Ok(Term::Bool(equal));
        }
        let delta = abs(Real::Binary(Op::Sub, Box::new(a), Box::new(b)));
        self.real_compare(s, delta, Relation::Le, bound, pos)
    }
}
