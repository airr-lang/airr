//! Encode fixed-width operations with ordinary integer VC nodes. Every bit
//! extraction is Euclidean division by a positive constant, including for
//! negative two's-complement inputs. No solver-only axioms are added.
use super::*;
use crate::value::{IntOp, NativeType, RustNumber};
use airr_proof_ir::vc::Node;

pub(super) fn unsigned(name: &str) -> Option<Ty> {
    let NativeType::Scalar(t) = NativeType::named(name)? else {
        return None;
    };
    t.unsigned_bits()?;
    Some(t.clone())
}

pub(super) fn max(t: &Ty) -> i128 {
    if *t == Ty::I64 {
        i64::MAX.into()
    } else {
        (1i128 << t.unsigned_bits().unwrap()) - 1
    }
}

pub(super) fn min(t: &Ty) -> i128 {
    if *t == Ty::I64 { i64::MIN.into() } else { 0 }
}

pub(super) fn range(t: &Ty, v: &V) -> V {
    v.between(min(t), max(t))
}

pub(super) fn integer(t: &Term, pos: Position) -> Result<(&Ty, &V), Diagnostic> {
    match t {
        Term::Int(x) => Ok((&Ty::I64, x)),
        Term::Word(ty, x) => Ok((ty, x)),
        _ => Err(error(pos, "expected machine integer")),
    }
}

pub(super) fn result(t: &Ty, v: V) -> Term {
    if *t == Ty::I64 {
        Term::Int(v)
    } else {
        Term::Word(t.clone(), v)
    }
}

fn right(x: &V, mut n: u32) -> V {
    let mut q = x.clone();
    // DivPos takes a nonzero u32. Successive floors divide by the product.
    while n > 0 {
        let k = n.min(31);
        q = q.div_rem_positive((1u32 << k).try_into().unwrap()).0;
        n -= k;
    }
    q
}

fn low(x: &V, k: u32) -> V {
    if k == 0 {
        return V::from(0);
    }
    let q = right(x, k);
    x.minus(if k == 64 {
        q.times(1i128 << 63).times(2)
    } else {
        q.times(1i128 << k)
    })
}

fn signed(bits: V, t: &Ty) -> V {
    if *t == Ty::I64 {
        bits.le(i64::MAX)
            .choose(&bits, &bits.minus(1i128 << 63).minus(1i128 << 63))
    } else {
        bits
    }
}

fn shift(x: &V, count: u32, width: u32, left: bool, t: &Ty) -> V {
    if count == 0 {
        return x.clone();
    }
    // A variable shift selects one of these constant-count expressions.
    // Fold literal masks here so each case has an exact integer coefficient.
    // The operand and shift-count VCs are still checked at the call site.
    if *t != Ty::I64
        && let Node::Int(n) = x.node()
        && (0..=max(t)).contains(n)
    {
        return V::from(if left {
            (n << count) & max(t)
        } else {
            n >> count
        });
    }
    if left {
        signed(low(x, width - count).times(1i128 << count), t)
    } else {
        right(x, count)
    }
}

// A literal mask usually needs only one contiguous run (e.g. hash & 127).
fn masked(x: &V, y: &V, width: u32, unsigned: bool) -> V {
    if let Node::Int(mask) = y.node() {
        let mut mask = (*mask as u64) & (u64::MAX >> (64 - width));
        let mut v = V::from(0);
        while mask != 0 {
            let start = mask.trailing_zeros();
            let len = (mask >> start).trailing_ones();
            let shifted = right(x, start);
            let run = if unsigned && start + len == width {
                shifted
            } else {
                low(&shifted, len)
            };
            let part = run.times(1i128 << start);
            v = v.plus(part);
            mask &= !((u64::MAX >> (64 - len)) << start);
        }
        return v;
    }
    if matches!(x.node(), Node::Int(_)) {
        return masked(y, x, width, unsigned);
    }
    // A bit is 0 or 1, so its product is the conjunction. Sum in a
    // balanced tree to keep large masks within the expression depth bound.
    fn bits(x: &V, y: &V, lo: u32, hi: u32) -> V {
        if hi - lo == 1 {
            return low(&right(x, lo), 1)
                .times(low(&right(y, lo), 1))
                .times(1i128 << lo);
        }
        let m = (lo + hi) / 2;
        bits(x, y, lo, m).plus(bits(x, y, m, hi))
    }
    bits(x, y, 0, width)
}

// Largest k for which the high/low k bits are all zero. The inclusive
// endpoint gives the full width for the zero input.
fn zeros(x: &V, width: u32, leading: bool, lo: u32, hi: u32) -> V {
    if lo == hi {
        return V::from(i128::from(lo));
    }
    let k = (lo + hi).div_ceil(2);
    let at_least = if k == width {
        x.eqv(0)
    } else if leading {
        x.lt(1i128 << (width - k))
    } else {
        low(x, k).eqv(0)
    };
    at_least.choose(
        &zeros(x, width, leading, k, hi),
        &zeros(x, width, leading, lo, k - 1),
    )
}

// Use conjunctive literal bounds to propose values. Diagnostics re-evaluate
// the whole path and verification generates an equality goal for each guess.
pub(super) fn literal_bounds(x: &V, facts: &[V], mut lo: i128, mut hi: i128) -> (i128, i128) {
    fn narrow(x: &V, fact: &V, lo: &mut i128, hi: &mut i128) {
        use Node::{And, Eq, Int, Le, Lt};
        match fact.node() {
            And(a, b) => {
                narrow(x, a, lo, hi);
                narrow(x, b, lo, hi);
            }
            Lt(a, b) | Le(a, b) | Eq(a, b) => {
                let strict = i128::from(matches!(fact.node(), Lt(..)));
                if a == x
                    && let Int(n) = b.node()
                {
                    *hi = (*hi).min(n.saturating_sub(strict));
                    if matches!(fact.node(), Eq(..)) {
                        *lo = (*lo).max(*n);
                    }
                }
                if b == x
                    && let Int(n) = a.node()
                {
                    *lo = (*lo).max(n.saturating_add(strict));
                    if matches!(fact.node(), Eq(..)) {
                        *hi = (*hi).min(*n);
                    }
                }
            }
            _ => (),
        }
    }
    for fact in facts {
        narrow(x, fact, &mut lo, &mut hi);
    }
    (lo, hi)
}

fn fixed_word(x: &V, facts: &[V]) -> Option<u64> {
    match x.node() {
        Node::Int(n) => u64::try_from(*n).ok(),
        Node::Var(_, Sort::Int) => {
            let (lo, hi) = literal_bounds(x, facts, 0, u64::MAX.into());
            (lo == hi).then_some(lo as u64)
        }
        _ => None,
    }
}

fn option_method(name: &str) -> bool {
    matches!(
        name,
        "is_some" | "is_none" | "unwrap_or" | "is_ok" | "is_err"
    )
}

pub(super) fn method(name: &str) -> bool {
    matches!(
        name,
        "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "leading_zeros" | "trailing_zeros"
    ) || IntOp::checked(name).is_some()
        || IntOp::saturating(name).is_some()
        || option_method(name)
        || matches!(name, "get" | "to_vec")
}

impl Verifier<'_, '_> {
    // A bitwise operation can use the same subterm many times. Limit the
    // expanded tree before serializing any trace, even inside a quantifier.
    pub(super) fn check_machine_term(
        &mut self,
        term: &Term,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let mut check = |expr: &V, sort| {
            self.solver
                .conditions
                .check_expression(expr, sort, &mut self.formula_fuel)
                .map_err(|why| error(pos, why.to_string()))
        };
        match term {
            Term::CheckedInt { some, value, .. } => {
                check(some, Sort::Bool)?;
                check(value, Sort::Int)
            }
            Term::Bool(v) => check(v, Sort::Bool),
            _ => check(term.scalar(pos)?, Sort::Int),
        }
    }

    pub(super) fn machine_cast(
        &mut self,
        s: &State,
        a: &Term,
        t: &Ty,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let (source, x) = integer(a, pos)?;
        self.solver
            .prove(s, pos, "cast operand range", &range(source, x));
        let value = if source == t || min(source) >= min(t) && max(source) <= max(t) {
            x.clone()
        } else if *t == Ty::I64 {
            signed(x.clone(), t)
        } else if *source == Ty::I64 && t.unsigned_bits() == Some(64) {
            x.lt(0).choose(&x.plus(1i128 << 63).plus(1i128 << 63), x)
        } else {
            let width = t.unsigned_bits().unwrap();
            let bits = low(x, width);
            if *source == Ty::I64 {
                // In the first negative period the quotient is exactly -1.
                // Make that fact explicit for the linear certificate checker.
                let period = 1i128 << width;
                let negative = x.between(-period, -1).choose(&x.plus(period), &bits);
                range(t, x).choose(x, &negative)
            } else {
                range(t, x).choose(x, &bits)
            }
        };
        let term = result(t, value);
        self.check_machine_term(&term, pos)?;
        Ok(term)
    }

    pub(super) fn machine_method(
        &mut self,
        s: &State,
        name: &str,
        args: &[Term],
        logic: bool,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let bad = || error(pos, "invalid machine integer method");
        if let ("get", [Term::Seq(xs), at]) = (name, args) {
            let i = at.index(pos)?;
            let cell = xs.at(i);
            let (ty, value) = integer(&cell, pos)?;
            let term = Term::CheckedInt {
                ty: ty.clone(),
                some: i.index(&xs.len),
                value: value.clone(),
            };
            self.check_machine_term(&term, pos)?;
            return Ok(term);
        }
        if let ("to_vec", [Term::Seq(xs)]) = (name, args) {
            if !logic {
                self.checked.sites.insert((pos, Operator::Slice));
            }
            return Ok(Term::Seq(xs.clone()));
        }
        if option_method(name) {
            if let [Term::Outcome { ok, .. }] = args {
                let v = match name {
                    "is_ok" => ok.clone(),
                    "is_err" => ok.not(),
                    _ => return Err(bad()),
                };
                if !logic {
                    self.checked.sites.insert((pos, Operator::Discriminant));
                }
                return Ok(Term::Bool(v));
            }
            let (some, hit) = args.first().and_then(Term::option_parts).ok_or_else(bad)?;
            if !logic {
                self.checked.sites.insert((pos, Operator::Discriminant));
            }
            let term = match (name, args) {
                ("is_some", [_]) => Term::Bool(some.clone()),
                ("is_none", [_]) => Term::Bool(some.not()),
                ("unwrap_or", [_, fallback]) => body::join(some, &hit, fallback, pos)?,
                _ => return Err(bad()),
            };
            self.check_machine_term(&term, pos)?;
            return Ok(term);
        }
        let (t, x) = integer(args.first().ok_or_else(bad)?, pos)?;
        let width = t.integer_bits().unwrap();
        self.solver
            .prove(s, pos, "integer receiver range", &range(t, x));
        let term = match (name, args) {
            ("leading_zeros" | "trailing_zeros", [_]) => {
                let nonzero = if *t == Ty::I64 && name == "leading_zeros" {
                    x.lt(0)
                        .choose(&V::from(0), &zeros(x, width, true, 0, width - 1))
                } else {
                    zeros(x, width, name == "leading_zeros", 0, width - 1)
                };
                let v = x.eqv(0).choose(&V::from(i128::from(width)), &nonzero);
                Term::Word(Ty::RustNumber(RustNumber::U32), v)
            }
            (_, [_, b]) => {
                let (u, y) = integer(b, pos)?;
                if u != t && !(*u == Ty::I64 && matches!(y.node(), Node::Int(_))) {
                    return Err(bad());
                }
                self.solver
                    .prove(s, pos, "integer operand range", &range(t, y));
                let checked = IntOp::checked(name);
                let saturating = IntOp::saturating(name);
                let op = match name {
                    "wrapping_add" => IntOp::Add,
                    "wrapping_sub" => IntOp::Sub,
                    "wrapping_mul" => IntOp::Mul,
                    _ => checked.or(saturating).ok_or_else(bad)?,
                };
                let z = match op {
                    IntOp::Add => x.plus(y),
                    IntOp::Sub => x.minus(y),
                    IntOp::Mul => x.times(y),
                };
                if op == IntOp::Mul
                    && t.unsigned_bits() == Some(64)
                    && let (Some(a), Some(b)) = (fixed_word(x, &s.facts), fixed_word(y, &s.facts))
                    && i128::from(a).checked_mul(i128::from(b)).is_none()
                {
                    // This positive product exceeds i128 and the machine
                    // word. Prove the operands before folding any outcome.
                    for (input, n) in [(x, a), (y, b)] {
                        if !matches!(input.node(), Node::Int(_)) {
                            self.solver.prove(
                                s,
                                pos,
                                "fixed multiplication operand",
                                &input.eqv(i128::from(n)),
                            );
                        }
                    }
                    if checked.is_some() {
                        // None has no observable payload.
                        Term::CheckedInt {
                            ty: t.clone(),
                            some: V::boolean(false),
                            value: 0.into(),
                        }
                    } else if saturating.is_some() {
                        result(t, max(t).into())
                    } else {
                        result(t, i128::from(a.wrapping_mul(b)).into())
                    }
                } else if checked.is_some() {
                    // The payload is only accessible under the Some guard.
                    Term::CheckedInt {
                        ty: t.clone(),
                        some: range(t, &z),
                        value: z,
                    }
                } else if saturating.is_some() {
                    let lo = V::from(min(t));
                    let hi = V::from(max(t));
                    result(t, z.lt(&lo).choose(&lo, &hi.lt(&z).choose(&hi, &z)))
                } else if op == IntOp::Mul {
                    // A product can cross many periods. Keep the exact branch
                    // available to proofs with an explicit no-overflow bound.
                    result(t, range(t, &z).choose(&z, &signed(low(&z, width), t)))
                } else {
                    // Two in-range operands need at most one correction for + or -.
                    let modulus = V::from(1i128 << (width - 1)).times(2);
                    let high = V::from(max(t)).lt(&z).choose(&z.minus(&modulus), &z);
                    result(t, z.lt(min(t)).choose(&z.plus(modulus), &high))
                }
            }
            _ => return Err(bad()),
        };
        self.check_machine_term(&term, pos)?;
        Ok(term)
    }

    // Rust truncates toward zero. Divide magnitudes in mathematical integers
    // so abs(i64::MIN) is representable, then restore each sign separately.
    fn quotient_remainder(
        &mut self,
        s: &State,
        ty: &Ty,
        x: &V,
        y: &V,
        pos: Position,
    ) -> Result<(V, V), Diagnostic> {
        let zero = V::from(0);
        let signed = *ty == Ty::I64;
        let lower = |v: &V| match v.node() {
            Node::Int(n) => *n,
            _ => literal_bounds(v, &s.facts, i128::MIN, i128::MAX).0,
        };
        let positive = !signed || lower(y) > 0;
        if matches!(y.node(), Node::Int(n) if *n == 0 || !signed && *n < 0) {
            return Err(error(
                pos,
                if signed {
                    "unsupported expression in verified code, expected a nonzero divisor"
                } else {
                    "unsupported expression in verified code, expected a positive divisor"
                },
            ));
        }
        if !matches!(y.node(), Node::Int(_)) {
            if positive {
                self.solver.prove(s, pos, "positive divisor", &zero.lt(y));
            } else {
                self.solver
                    .prove(s, pos, "nonzero divisor", &y.eqv(0).not());
            }
        }
        // Keep the compact division rule for a guarded span such as hi-lo.
        // The test only chooses a proof obligation, never discharges it.
        fn ordered(v: &V, a: &V, b: &V) -> bool {
            match v.node() {
                Node::And(p, q) => ordered(p, a, b) || ordered(q, a, b),
                Node::Lt(l, r) | Node::Le(l, r) => l == a && r == b,
                _ => false,
            }
        }
        let nonnegative = !signed
            || lower(x) >= 0
            || matches!(x.node(),Node::Sub(b,a)
            if s.facts.iter().any(|v| ordered(v,a,b)));
        if nonnegative {
            self.solver
                .prove(s, pos, "nonnegative dividend", &zero.le(x));
        } else if !positive && !matches!(y.node(), Node::Int(n) if *n != -1) {
            self.solver.prove(
                s,
                pos,
                "absence of signed division overflow",
                &x.eqv(i64::MIN).and(y.eqv(-1)).not(),
            );
        }
        let magnitude = |v: &V, known: bool| {
            if known {
                v.clone()
            } else if let Node::Int(n) = v.node()
                && let Some(abs) = n.checked_abs()
            {
                V::from(abs)
            } else {
                v.lt(0).choose(&zero.minus(v), v)
            }
        };
        let a = magnitude(x, nonnegative);
        let b = magnitude(y, positive);
        let (q, r) = match b.node() {
            Node::Int(n)
                if let Ok(width) = u32::try_from(*n)
                    && let Some(width) = std::num::NonZeroU32::new(width) =>
            {
                a.div_rem_positive(width)
            }
            _ => a.div_rem(&b),
        };
        let restore = |v: V, source: &V, known: bool| {
            if known {
                v
            } else {
                source.lt(0).choose(&zero.minus(&v), &v)
            }
        };
        Ok((
            restore(restore(q, x, nonnegative), y, positive),
            restore(r, x, nonnegative),
        ))
    }

    pub(super) fn machine_binary(
        &mut self,
        s: &State,
        op: &Operator,
        a: &Term,
        b: &Term,
        logic: bool,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        use Operator::*;
        let (l, x) = integer(a, pos)?;
        let (r, y) = integer(b, pos)?;
        // Logical comparisons can also refer to mathematical indices
        // (e.g. forall binders). Subtraction needs a real sequence length.
        let use_usize = op.usize_length_operand(l, r).is_some_and(|i| {
            logic && matches!(op, Eq | Ne | Lt | Le | Gt | Ge)
                || s.vars
                    .values()
                    .any(|a| matches!(a, Term::Seq(xs) if &xs.len == [x, y][i]))
        });
        let t = if l == r || matches!(op, ShiftLeft | ShiftRight) {
            l
        } else if use_usize {
            &Ty::Usize
        } else if *l == Ty::I64 && matches!(x.node(), Node::Int(_)) {
            r
        } else if *r == Ty::I64 && matches!(y.node(), Node::Int(_)) {
            l
        } else {
            return Err(error(
                pos,
                format!("incompatible integer widths for {op:?} [{l:?}, {r:?}]"),
            ));
        };
        let width = t.integer_bits().unwrap();
        let value = match op {
            Eq => return Ok(Term::Bool(x.eqv(y))),
            Ne => return Ok(Term::Bool(x.eqv(y).not())),
            Lt => return Ok(Term::Bool(x.lt(y))),
            Le => return Ok(Term::Bool(x.le(y))),
            Ge => return Ok(Term::Bool(y.le(x))),
            Gt => return Ok(Term::Bool(y.lt(x))),
            Add | Sub | Mul => {
                let z = match op {
                    Add => x.plus(y),
                    Sub => x.minus(y),
                    _ => x.times(y),
                };
                if !logic {
                    self.solver
                        .prove(s, pos, "absence of integer overflow", &range(t, &z));
                }
                z
            }
            Div | Rem => {
                let (q, r) = self.quotient_remainder(s, t, x, y, pos)?;
                if *op == Div { q } else { r }
            }
            ShiftLeft | ShiftRight => {
                // A literal in range needs no path assumptions. Keep the range VC
                // (and its replay), without copying a large contract into it.
                let literal = State::default();
                let operand = match x.node() {
                    Node::Int(n) if (0..=max(t)).contains(n) => &literal,
                    _ => s,
                };
                self.solver
                    .prove(operand, pos, "shift operand range", &range(t, x));
                self.solver
                    .prove(s, pos, "shift count", &y.index(&V::from(i128::from(width))));
                let left = *op == ShiftLeft;
                if let Node::Int(n) = y.node() {
                    if (0..i128::from(width)).contains(n) {
                        shift(x, *n as u32, width, left, t)
                    } else if self.sample {
                        // The count VC above now requires this exact path to
                        // be unreachable. Avoid expanding all shifts on it.
                        V::from(0)
                    } else {
                        return Err(error(pos, "shift count outside integer width"));
                    }
                } else {
                    fn select(x: &V, y: &V, width: u32, left: bool, t: &Ty, lo: u32, hi: u32) -> V {
                        if hi - lo == 1 {
                            return shift(x, lo, width, left, t);
                        }
                        let m = (lo + hi) / 2;
                        y.lt(i128::from(m)).choose(
                            &select(x, y, width, left, t, lo, m),
                            &select(x, y, width, left, t, m, hi),
                        )
                    }
                    // A symbolic shift can expand to 64 alternatives. Keep one
                    // total definition per operand/count pair across facts and
                    // goals. Both safety obligations above remain per use.
                    if !self.solver.indexed
                        && *t != Ty::I64
                        && let Node::Var(id, Sort::Int) = y.node()
                        && (matches!(x.node(), Node::Var(_, Sort::Int))
                            || matches!(x.node(), Node::Int(n) if (0..=max(t)).contains(n)))
                    {
                        // A named return value can already occur in a callee's
                        // postconditions. Follow simple copies of its count.
                        let count = match self.solver.conditions.unfold_alias(y).node() {
                            Node::Var(source, Sort::Int) => *source,
                            _ => *id,
                        };
                        let key = (x.clone(), count, width, left);
                        self.solver
                            .shifts
                            .entry(key)
                            .or_insert_with(|| {
                                let mut value = select(x, y, width, left, t, 0, width);
                                self.solver.conditions.define(&mut value, Sort::Int);
                                (value, pos)
                            })
                            .0
                            .clone()
                    } else {
                        select(x, y, width, left, t, 0, width)
                    }
                }
            }
            BitAnd | BitOr | BitXor => {
                self.solver.prove(s, pos, "bit operand range", &range(t, x));
                self.solver.prove(s, pos, "bit operand range", &range(t, y));
                let both = masked(x, y, width, *t != Ty::I64);
                let bits = if *op == BitAnd {
                    both
                } else {
                    let unsigned = |v: &V| {
                        if *t == Ty::I64 {
                            low(v, width)
                        } else {
                            v.clone()
                        }
                    };
                    if *op == BitOr
                        && *t != Ty::I64
                        && let Node::Int(mask) = y.node()
                    {
                        // The selected bits are set, all other bits come from x.
                        masked(x, &V::from(max(t) ^ mask), width, true).plus(y)
                    } else {
                        unsigned(x).plus(unsigned(y)).minus(if *op == BitOr {
                            both
                        } else {
                            both.times(2)
                        })
                    }
                };
                signed(bits, t)
            }
            _ => return Err(error(pos, "unsupported integer operation")),
        };
        // Fold closed sample arithmetic after generating its safety goals.
        // Expanding a known shift into all branches can overflow linear
        // coefficients even if the actual mathematical product fits i128.
        if self.sample
            && logic
            && *t != Ty::I64
            && let (Node::Int(a), Node::Int(b)) = (x.node(), y.node())
            && let Some(n) = match op {
                Add => a.checked_add(*b),
                Sub => a.checked_sub(*b),
                Mul => a.checked_mul(*b),
                Div if *a >= 0 && *b > 0 => a.checked_div(*b),
                Rem if *a >= 0 && *b > 0 => a.checked_rem(*b),
                _ => None,
            }
        {
            return Ok(result(t, V::from(n)));
        }
        Ok(result(t, value))
    }
}
