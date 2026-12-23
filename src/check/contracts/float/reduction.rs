//! Recognize a closed set of executable folds. All element bounds and
//! lengths are proved again in the state at the reduction site.
use super::*;
use crate::modules::{FunctionId, Item};
use airr_proof_ir::vc::float::{
    real::Real,
    reduction::{DOMAIN, Domain, Fold, Kind, Order, Reduction, Reference, Vector},
};

/// A checked body with a single return can be instantiated on new snapshots.
/// Only parameter slots cross the call boundary. Re-prove all numeric bounds.
#[derive(Clone, Copy)]
pub(in crate::check::contracts) struct Summary {
    kind: Kind,
    order: Order,
    left: usize,
    right: Option<usize>,
}

fn vector(value: &Term, pos: Position) -> Result<Vector, Diagnostic> {
    let seq = value.seq(pos)?;
    let format =
        format(&seq.element).ok_or_else(|| error(pos, "expected a vector of f32 or f64"))?;
    Ok(Vector {
        format,
        data: seq.data.clone(),
        len: seq.len.clone(),
    })
}

fn receiver<'a>(nodes: &'a Nodes<'_>, suffix: &str) -> Option<&'a str> {
    match nodes {
        [
            (Expr::Callee { .. }, _),
            (
                Expr::Call {
                    name,
                    dotted: true,
                    arguments,
                    types,
                    ..
                },
                _,
            ),
        ] if arguments.is_empty() && types.is_empty() => name.strip_suffix(suffix),
        _ => None,
    }
}

fn update<'a>(stmt: &'a Statement<'_>) -> Option<(&'a str, &'a Nodes<'a>)> {
    if stmt.binding_kind != BindingKind::Update
        || !stmt.destination.is_empty()
        || stmt.reference
        || stmt.pattern.is_some()
        || stmt.annotation.is_some()
    {
        return None;
    }
    Some((stmt.binding?.0, &stmt.expression))
}

fn read<'a>(nodes: &'a Nodes<'_>, i: &str) -> Option<(&'a str, Position)> {
    match nodes {
        [
            (Expr::Name(x), _),
            (Expr::IndexBase(_), _),
            (Expr::Name(j), _),
            (Expr::Index { range: false }, pos),
        ] if j == i => Some((x, *pos)),
        _ => None,
    }
}

fn zero(node: &Expr<'_>, fmt: Format) -> bool {
    let value = match node {
        Expr::Number { digits, negative } if digits.contains(['.', 'e', 'E']) => {
            let ty = if fmt == Format::F32 {
                Ty::RustNumber(RustNumber::F32)
            } else {
                Ty::F64
            };
            Value::typed_number(&ty, digits, *negative)
                .as_ref()
                .and_then(literal)
        }
        Expr::TypedNumber(v) => literal(v),
        _ => None,
    };
    matches!(value, Some(Term::Float(f, r, _)) if fmt == f && matches!(r.node(), Node::Int(0 | -1)))
}

impl Verifier<'_, '_> {
    pub(in crate::check::contracts) fn reduction_summary(
        &self,
        f: &Function<'_>,
        value: &Term,
    ) -> Option<Summary> {
        let Term::Float(_, rank, _) = value else {
            return None;
        };
        let r = self
            .solver
            .floats
            .reductions
            .iter()
            .find(|r| &r.result == rank)?;
        let slot = |d: &Domain| {
            f.parameters.iter().position(|p| {
                p.reference
                    && !p.mutable
                    && self
                        .old
                        .get(p.name)
                        .and_then(|v| vector(v, f.pos).ok())
                        .as_ref()
                        == Some(&d.vector)
            })
        };
        let right = match &r.fold.right {
            Some(b) => Some(slot(b)?),
            None => None,
        };
        Some(Summary {
            kind: r.fold.kind,
            order: r.fold.order,
            left: slot(&r.fold.left)?,
            right,
        })
    }

    pub(in crate::check::contracts) fn reduction_call(
        &mut self,
        s: &State,
        f: &Function<'_>,
        summary: Summary,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let arg = |i: usize| vector(&s.get(f.parameters[i].name, pos)?, pos);
        self.fold(
            s,
            summary.order,
            summary.kind,
            arg(summary.left)?,
            summary.right.map(arg).transpose()?,
            pos,
        )
    }

    // Normalize only the entire quantified two-sided comparison. Do not
    // drop extra conjuncts or use an interval from a partial iteration.
    pub(in crate::check::contracts) fn vector_interval(
        &mut self,
        s: &State,
        lo: &V,
        hi: &V,
        i: &V,
        body: &V,
    ) -> Option<V> {
        if !matches!(lo.node(), Node::Int(0)) {
            return None;
        }
        for value in s.vars.values() {
            let Term::Seq(seq) = value else { continue };
            if &seq.len != hi {
                continue;
            }
            let Some(f) = format(&seq.element) else {
                continue;
            };
            let x = f.rank_expression(&seq.data.read(i));
            let inf = f.infinity();
            let (l, h) = machine::literal_bounds(&x, std::slice::from_ref(body), -inf - 1, inf + 1);
            if l < -inf || h >= inf || l > h {
                continue;
            }
            let exact = f
                .less(&V::from(l), &x, true)
                .and(f.less(&x, &V::from(h), true));
            if *body == exact {
                let d = Domain {
                    vector: Vector {
                        data: seq.data.clone(),
                        len: hi.clone(),
                        format: f,
                    },
                    index: i.clone(),
                    lo: l,
                    hi: h,
                };
                let p = d.predicate();
                self.solver.float_domains.push(d);
                return Some(p);
            }
        }
        None
    }

    pub(super) fn reduction_spec(
        &mut self,
        fun: &str,
        args: &[Term],
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        if self.solver.indexed {
            return Err(error(
                pos,
                "nested floating-point reductions are unsupported",
            ));
        }
        let bad = || error(pos, format!("invalid {fun} operands"));
        let Some(first) = args.first() else {
            return Err(bad());
        };
        let left = vector(first, pos)?;
        let (kind, right) = match (fun, args) {
            ("fp::all_between", [_, Term::Float(f, l, _), Term::Float(g, h, _)])
                if *f == left.format && f == g =>
            {
                let (Node::Int(lo), Node::Int(hi)) = (l.node(), h.node()) else {
                    return Err(error(pos, "expected constant element bounds"));
                };
                let (lo, hi) = (
                    if *lo == 0 { -1 } else { *lo },
                    if *hi == -1 { 0 } else { *hi },
                );
                if lo < -f.infinity() || hi >= f.infinity() || lo > hi {
                    return Err(error(pos, "expected ordered finite element bounds"));
                }
                let d = Domain {
                    vector: left,
                    index: self.solver.fresh(Sort::Int),
                    lo,
                    hi,
                };
                let goal = d.predicate();
                self.solver.float_domains.push(d);
                return Ok(Term::Bool(goal));
            }
            ("fp::sum", [_]) => (Kind::Sum, None),
            ("fp::mean", [_]) => (Kind::Mean, None),
            ("fp::dot", [_, b]) => {
                let v = vector(b, pos)?;
                if v.format != left.format {
                    return Err(error(pos, "mixed precision in dot product"));
                }
                (Kind::Dot, Some(v))
            }
            _ => return Err(bad()),
        };
        Ok(Term::Real(Box::new(Real::Reduction(Box::new(Reference {
            kind,
            left,
            right,
        })))))
    }

    fn bounded(&self, s: &State, x: &Vector, pos: Position) -> Result<Domain, Diagnostic> {
        fn contains(fact: &V, expected: &V) -> bool {
            fact == expected
                || matches!(fact.node(), Node::And(a, b)
                    if contains(a, expected) || contains(b, expected))
        }
        self.solver
            .float_domains
            .iter()
            .rev()
            .find(|d| &d.vector == x && s.facts.iter().any(|f| contains(f, &d.predicate())))
            .cloned()
            .ok_or_else(|| error(pos, "reduction requires fp::all_between for each input"))
    }

    fn fold(
        &mut self,
        s: &State,
        order: Order,
        kind: Kind,
        left: Vector,
        right: Option<Vector>,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let fmt = left.format;
        let (lo, hi) = machine::literal_bounds(&left.len, &s.facts, 0, i64::MAX.into());
        let fold = Fold {
            kind,
            order,
            length: [lo, hi],
            left: self.bounded(s, &left, pos)?,
            right: right
                .as_ref()
                .map(|b| self.bounded(s, b, pos))
                .transpose()?,
        };
        let rank = self.solver.fresh(Sort::Int);
        let reduction = Reduction::build(
            (pos.line, pos.column),
            fold,
            rank.clone(),
            self.solver.mark(),
        )
        .map_err(|why| error(pos, why.to_string()))?;
        for goal in reduction.fold.obligations() {
            self.solver.prove(s, pos, DOMAIN, &goal);
        }
        let [l, h] = reduction.ranks();
        self.solver.floats.facts.push(rank.between(l, h));
        self.solver.floats.reductions.push(reduction);
        Ok(Term::Float(fmt, rank, self.solver.fresh(Sort::Int)))
    }

    pub(in crate::check::contracts) fn reduction_loop(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        nodes: &Nodes<'_>,
    ) -> Result<bool, Diagnostic> {
        let (order, src, i, stmt, pos, increment) = match nodes {
            [(Expr::Name(x), _), (Expr::For { element, body }, at)] if body.len() == 1 => {
                (Order::ForEach, x.as_str(), *element, &body[0], *at, None)
            }
            [
                (
                    Expr::Number {
                        digits: "0",
                        negative: false,
                    },
                    _,
                ),
                len @ ..,
                (Expr::Range, _),
                (Expr::For { element, body }, at),
            ] if body.len() == 1 => {
                let Some(x) = receiver(len, "::len") else {
                    return Ok(false);
                };
                (Order::Indexed, x, *element, &body[0], *at, None)
            }
            [(Expr::While { condition, body }, at)] if !f.contract.loops.contains_key(at) => {
                let [
                    (Expr::Name(i), _),
                    len @ ..,
                    (Expr::Binary(Operator::Lt), _),
                ] = condition.as_slice()
                else {
                    return Ok(false);
                };
                let Some(x) = receiver(len, "::len") else {
                    return Ok(false);
                };
                let [stmt, next] = body.as_slice() else {
                    return Ok(false);
                };
                let Some((
                    name,
                    [
                        (Expr::Name(j), _),
                        (
                            Expr::Number {
                                digits: "1",
                                negative: false,
                            },
                            _,
                        ),
                        (Expr::Binary(Operator::Add), add),
                    ],
                )) = update(next)
                else {
                    return Ok(false);
                };
                if name != i || i != j {
                    return Ok(false);
                }
                (Order::While, x, i.as_str(), stmt, *at, Some(*add))
            }
            _ => return Ok(false),
        };
        let Some(Term::Seq(seq)) = s.vars.get(src) else {
            return Ok(false);
        };
        let Some(fmt) = format(&seq.element) else {
            return Ok(false);
        };
        let Some((
            name,
            [
                (Expr::Name(acc), _),
                terms @ ..,
                (Expr::Binary(Operator::Add), _),
            ],
        )) = update(stmt)
        else {
            return Ok(false);
        };
        if name != acc
            || i == name
            || i == src
            || f.parameters.iter().any(|p| p.name == name || p.name == i)
            || (order != Order::While && s.vars.contains_key(i))
        {
            return Ok(false);
        }
        let Some(Term::Float(width, init, _)) = s.vars.get(name) else {
            return Ok(false);
        };
        if *width != fmt || !matches!(init.node(), Node::Int(0 | -1)) {
            return Err(error(
                pos,
                "expected a zero accumulator of the element type",
            ));
        }
        let left = vector(&s.get(src, pos)?, pos)?;
        let mut sites = vec![];
        let right = if order == Order::ForEach {
            if !matches!(terms, [(Expr::Name(v), _)] if v == i) {
                return Ok(false);
            }
            None
        } else {
            let (a, b) = match terms {
                [a @ .., (Expr::Binary(Operator::Mul), _)] if a.len() == 8 => {
                    (&a[..4], Some(&a[4..]))
                }
                _ => (terms, None),
            };
            let Some((x, at)) = read(a, i) else {
                return Ok(false);
            };
            if x != src {
                return Ok(false);
            }
            sites.push(at);
            if let Some(b) = b {
                let Some((y, at)) = read(b, i) else {
                    return Ok(false);
                };
                sites.push(at);
                Some(vector(&s.get(y, pos)?, pos)?)
            } else {
                None
            }
        };
        if let Some(add) = increment {
            let init = s.get(i, pos)?;
            self.solver
                .prove(s, pos, "reduction starts at zero", &init.int(pos)?.eqv(0));
            self.checked.sites.insert((add, Operator::Add));
        }
        let n = left.len.clone();
        let kind = if right.is_some() {
            Kind::Dot
        } else {
            Kind::Sum
        };
        let out = self.fold(s, order, kind, left, right, pos)?;
        for site in sites {
            self.checked.sites.insert((site, Operator::Index));
        }
        if increment.is_some() {
            s.vars.insert(i.into(), Term::Int(n));
        }
        s.vars.insert(name.into(), out);
        Ok(true)
    }

    pub(in crate::check::contracts) fn reduction_value(
        &mut self,
        s: &State,
        nodes: &Nodes<'_>,
    ) -> Result<Option<Term>, Diagnostic> {
        if let [
            numerator @ ..,
            (Expr::Callee { .. }, _),
            (
                Expr::Call {
                    name,
                    dotted: true,
                    arguments,
                    types,
                    ..
                },
                _,
            ),
            (Expr::Unary(Operator::ScalarCast(ty)), _),
            (Expr::Binary(Operator::Div), pos),
        ] = nodes
            && let Some(src) = name.strip_suffix("::len")
            && arguments.is_empty()
            && types.is_empty()
            && width(ty).is_some()
        {
            let total = match numerator {
                [(Expr::Name(sum), _)] => s.get(sum, *pos)?,
                _ => match self.parallel_sum(s, numerator)? {
                    Some(sum) => sum,
                    None => return Ok(None),
                },
            };
            let Term::Float(fmt, rank, _) = total else {
                return Ok(None);
            };
            let Some(r) = self
                .solver
                .floats
                .reductions
                .iter()
                .find(|r| r.result == rank)
            else {
                return Ok(None);
            };
            let left = vector(&s.get(src, *pos)?, *pos)?;
            if r.fold.kind != Kind::Sum || r.fold.left.vector != left || width(ty) != Some(fmt) {
                return Err(error(
                    *pos,
                    "mean must divide by its own length in the same precision",
                ));
            }
            return self
                .fold(s, r.fold.order, Kind::Mean, left, None, *pos)
                .map(Some);
        }
        self.parallel_sum(s, nodes)
    }

    fn parallel_sum(&mut self, s: &State, nodes: &Nodes<'_>) -> Result<Option<Term>, Diagnostic> {
        let [
            (Expr::Callee { .. }, _),
            (Expr::Call { .. }, iter),
            rest @ ..,
            (
                Expr::Method {
                    name: "reduce",
                    arguments,
                    types,
                    field_first: false,
                    ..
                },
                pos,
            ),
        ] = nodes
        else {
            return Ok(None);
        };
        let Some(name) = receiver(&nodes[..2], "::par_iter") else {
            return Ok(None);
        };
        if !types.is_empty()
            || arguments.len() != 2
            || arguments
                .iter()
                .any(|a| a.access != crate::parser::Access::Read || a.label.is_some())
        {
            return Ok(None);
        }
        let [
            (Expr::ArgumentValue(2), _),
            (Expr::Closure(init), _),
            (Expr::ArgumentValue(1), _),
            (Expr::Closure(op), _),
            (Expr::ArgumentValue(1), _),
        ] = rest
        else {
            return Ok(None);
        };
        let left = vector(&s.get(name, *iter)?, *iter)?;
        let ([id], [body], [a, b]) = (
            init.body.as_slice(),
            op.body.as_slice(),
            op.parameters.as_slice(),
        ) else {
            return Ok(None);
        };
        if !init.parameters.is_empty()
            || op.writable_captures != 0
            || a.mutable
            || b.mutable
            || [id, body].iter().any(|stmt| {
                stmt.binding.is_some()
                    || !stmt.destination.is_empty()
                    || stmt.pattern.is_some()
                    || stmt.reference
            })
            || !matches!(id.expression.as_slice(), [(node, _)] if zero(node, left.format))
            || !matches!(body.expression.as_slice(),
                [(Expr::Name(x), _), (Expr::Name(y), _), (Expr::Binary(Operator::Add), _)]
                if x == a.name && y == b.name && x != y)
        {
            return Err(error(
                *pos,
                "expected a zero identity and a binary addition for parallel sum",
            ));
        }
        // Dispatch must recheck these exact trait slots, not just the names.
        for (site, tr, m) in [
            (*iter, "IntoParallelIterator", "par_iter"),
            (*pos, "ParallelIterator", "reduce"),
        ] {
            let Item::TraitMethod(id, slot) = self.project.std_item(&["rayon", tr, m], site)?
            else {
                return Ok(None);
            };
            self.checked
                .calls
                .insert(site, FunctionId::Default(id, slot));
        }
        self.checked.parallel_reduction = true;
        self.fold(s, Order::Rayon, Kind::Sum, left, None, *pos)
            .map(Some)
    }
}
