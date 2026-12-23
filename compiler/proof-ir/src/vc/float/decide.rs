//! Reconstruct closed RNE checks from the operands and the proposed rank.
//! The proposal supplies no theorem, interval or intermediate arithmetic.
//! The kernel reduces closed Nat expressions and checks Eq.refl.
use super::{DECIDE, Format, Model, Node, Op, Step, V};
use crate::vc::{Conditions, Goal};
use crate::{
    AxiomReport, Expr, ExprId, Level, LevelId, Pending,
    primitive::{Terms, level, term},
};
use anyhow::{Context, Result, bail, ensure};

mod rational;
pub(super) use rational::check_real;

struct Arithmetic {
    terms: Terms,
    field_checks: Vec<ExprId>,
}

// The hint only proposes bit fields. Every split is checked in the kernel.
struct Decoded {
    negative: ExprId,
    magnitude: ExprId,
    hint: u64,
    zero: ExprId,
    infinity: ExprId,
    nan: ExprId,
}

impl Arithmetic {
    fn new() -> Result<Self> {
        Ok(Self {
            terms: Terms(Pending::natural_library()?),
            field_checks: vec![],
        })
    }

    fn n(&mut self, n: u128) -> ExprId {
        self.terms.node(Expr::Nat(n.to_string().into()))
    }

    fn binary(&mut self, op: &str, a: ExprId, b: ExprId) -> ExprId {
        let t = &mut self.terms;
        term!(t, (op [] a b))
    }

    fn add(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.binary("Nat.add", a, b)
    }

    fn sub(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.binary("Nat.sub", a, b)
    }

    fn mul(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.binary("Nat.mul", a, b)
    }

    fn power(&mut self, shift: ExprId) -> ExprId {
        let two = self.n(2);
        self.binary("Nat.pow", two, shift)
    }

    // Nat.sub truncates at zero. These predicates return exactly 0 or 1.
    fn le(&mut self, a: ExprId, b: ExprId) -> ExprId {
        let one = self.n(1);
        let excess = self.sub(a, b);
        self.sub(one, excess)
    }

    fn eq(&mut self, a: ExprId, b: ExprId) -> ExprId {
        let left = self.le(a, b);
        let right = self.le(b, a);
        self.mul(left, right)
    }

    fn not(&mut self, p: ExprId) -> ExprId {
        let one = self.n(1);
        self.sub(one, p)
    }

    fn or(&mut self, p: ExprId, q: ExprId) -> ExprId {
        let no = self.not(p);
        self.le(no, q)
    }

    fn select(&mut self, p: ExprId, yes: ExprId, no: ExprId) -> ExprId {
        let neg = self.not(p);
        let a = self.mul(p, yes);
        let b = self.mul(neg, no);
        self.add(a, b)
    }

    fn theorem(&mut self, name: &str, mut predicate: ExprId) {
        while let Some(check) = self.field_checks.pop() {
            predicate = self.mul(check, predicate);
        }
        let one = self.n(1);
        let t = &mut self.terms;
        let ty = term!(t, ("Eq" [1] "Nat" predicate one));
        let proof = term!(t, ("Eq.refl" [1] "Nat" one));
        t.declare(name, &[], &[], ty, proof, true);
    }

    // Order-preserving embedding of every i128 literal in Nat. Only compare
    // these codes. Arithmetic on the codes would change the program.
    fn closed(&mut self, vc: &Conditions, x: &V, fuel: &mut usize, depth: u8) -> Result<ExprId> {
        *fuel = fuel
            .checked_sub(1)
            .context("float_decide expression limit")?;
        let depth = depth.checked_sub(1).context("float_decide nesting limit")?;
        let mut lower = |x| self.closed(vc, x, fuel, depth);
        Ok(match vc.unfold_alias(x).node() {
            Node::Bool(b) => self.n(*b as u128),
            Node::Int(n) => self.n((*n as u128) ^ (1 << 127)),
            Node::Not(a) => {
                let p = lower(a)?;
                self.not(p)
            }
            node @ (Node::Eq(a, b)
            | Node::Le(a, b)
            | Node::Lt(a, b)
            | Node::And(a, b)
            | Node::Or(a, b)
            | Node::Implies(a, b)) => {
                let (p, q) = (lower(a)?, lower(b)?);
                match node {
                    Node::Eq(..) => self.eq(p, q),
                    Node::Le(..) | Node::Implies(..) => self.le(p, q),
                    Node::Lt(..) => {
                        let rev = self.le(q, p);
                        self.not(rev)
                    }
                    Node::And(..) => self.mul(p, q),
                    Node::Or(..) => self.or(p, q),
                    _ => unreachable!(),
                }
            }
            Node::If(c, a, b) => {
                let (c, a, b) = (lower(c)?, lower(a)?, lower(b)?);
                self.select(c, a, b)
            }
            Node::Var(..) => bail!("float_decide() requires a closed goal"),
            _ => bail!("unsupported operation in float_decide()"),
        })
    }

    // Shift the rank interval [-inf-1, inf+1] into Nat. The two zeros
    // are adjacent at inf and inf+1. NaN has the largest shifted rank.
    fn decode(&mut self, f: Format, rank: i128) -> Result<Decoded> {
        let offset = f.infinity() + 1;
        ensure!((-offset..=offset).contains(&rank), "invalid float rank");
        let code = self.n((rank + offset) as u128);
        let minus_zero = self.n(f.infinity() as u128);
        let plus_zero = self.n(offset as u128);
        let negative = self.le(code, minus_zero);
        let left = self.sub(minus_zero, code);
        let right = self.sub(code, plus_zero);
        let magnitude = self.add(left, right);
        let zero = self.n(0);
        Ok(Decoded {
            negative,
            magnitude,
            hint: if rank < 0 { -1 - rank } else { rank } as u64,
            zero: self.eq(magnitude, zero),
            infinity: self.eq(magnitude, minus_zero),
            nan: self.eq(magnitude, plus_zero),
        })
    }

    // Prove the unique quotient and remainder by repacking and checking
    // the low field's width. This keeps Nat.div and Nat.mod out of the
    // dependency closure, even for the 52-bit binary64 field.
    fn split(&mut self, value: ExprId, hint: u64, width: u32) -> (ExprId, ExprId, ExprId) {
        let high = self.n((hint >> width).into());
        let low = self.n((hint & ((1 << width) - 1)).into());
        let width = self.n(width.into());
        let base = self.power(width);
        let shifted = self.mul(high, base);
        let packed = self.add(shifted, low);
        let same = self.eq(packed, value);
        let too_wide = self.le(base, low);
        let fits = self.not(too_wide);
        let valid = self.mul(same, fits);
        self.field_checks.push(valid);
        (high, low, base)
    }

    // In least-subnormal units this is the fraction for E = 0 and
    // (2^t + fraction) * 2^(E-1) otherwise. Nat.sub saturates at zero.
    // Infinity serves as the next power of two for the overflow midpoint.
    fn units(&mut self, f: Format, mag: ExprId, hint: u64) -> ExprId {
        let width = match f {
            Format::F32 => 23,
            Format::F64 => 52,
        };
        let (exp, fraction, implicit) = self.split(mag, hint, width);
        let one = self.n(1);
        let normal = self.le(one, exp);
        let high = self.mul(normal, implicit);
        let mantissa = self.add(high, fraction);
        let shift = self.sub(exp, one);
        let scale = self.power(shift);
        self.mul(mantissa, scale)
    }

    // Compare 2*n with (neighbor + center)*d. Adding the low bit
    // makes the inequality strict precisely when the candidate is odd.
    fn interval(&mut self, f: Format, z: &Decoded, n: ExprId, d: ExprId) -> ExprId {
        let k = z.magnitude;
        let one = self.n(1);
        let (_, odd, _) = self.split(k, z.hint, 1);
        let twice = self.add(n, n);
        let center = self.units(f, k, z.hint);
        let prev = self.sub(k, one); // zero has no lower bound
        let next = self.add(k, one);
        let mut midpoint = |neighbor, hint| {
            let neighbor = self.units(f, neighbor, hint);
            let sum = self.add(neighbor, center);
            self.mul(sum, d)
        };
        let lo = midpoint(prev, z.hint.saturating_sub(1));
        let hi = midpoint(next, z.hint + 1);
        let lo = self.add(lo, odd);
        let lower_ok = self.le(lo, twice);
        let strict_twice = self.add(twice, odd);
        let upper_ok = self.le(strict_twice, hi);
        let upper_ok = self.or(z.infinity, upper_ok);
        self.mul(lower_ok, upper_ok)
    }

    // Instantiate the field relation in sqrtPositiveFiniteSpec. No integer
    // root or remainder from the candidate generator enters this check.
    fn sqrt64(&mut self, a: i128, z: i128) -> Result<ExprId> {
        let a = self.decode(Format::F64, a)?;
        let z = self.decode(Format::F64, z)?;
        let (exp, frac, hidden) = self.split(a.magnitude, a.hint, 52);
        let (encoded, low, _) = self.split(z.magnitude, z.hint, 52);
        let one = self.n(1);
        let two = self.n(2);
        let four = self.n(4);
        let normal = self.le(one, exp);
        let top = self.mul(normal, hidden);
        let m = self.add(top, frac);
        let scale = self.sub(exp, one);
        let offset = self.n(1076);
        let total = self.add(scale, offset);
        let twice_e = self.mul(two, encoded);
        let shift = self.sub(total, twice_e);
        let y = self.add(hidden, low);
        let positive = self.not(z.negative);
        let mut valid = positive;
        for (value, l, h) in [(encoded, 486, 1534), (shift, 52, 105)] {
            let l = self.n(l);
            let h = self.n(h);
            let lower = self.le(l, value);
            let upper = self.le(value, h);
            valid = self.mul(valid, lower);
            valid = self.mul(valid, upper);
        }
        let factor = self.power(shift);
        let n = self.mul(m, factor);
        let four_n = self.mul(four, n);
        let twice_y = self.mul(two, y);
        let lo = self.sub(twice_y, one);
        let hi = self.add(twice_y, one);
        let lo = self.mul(lo, lo);
        let hi = self.mul(hi, hi);
        let below = self.le(four_n, lo);
        let above = self.le(hi, four_n);
        let outside = self.or(below, above);
        let inside = self.not(outside);
        valid = self.mul(valid, inside);
        // At the start of a binade, the predecessor is only half a step away.
        let four_y = self.mul(four, y);
        let prev = self.sub(four_y, one);
        let prev = self.mul(prev, prev);
        let sixteen_n = self.mul(four, four_n);
        let low_side = self.le(sixteen_n, prev);
        let boundary = self.eq(y, hidden);
        let wrong = self.mul(boundary, low_side);
        let ok = self.not(wrong);
        valid = self.mul(valid, ok);
        let pos_inf = self.mul(positive, z.infinity);
        let numeric = self.select(a.infinity, pos_inf, valid);
        let invalid = self.or(a.nan, a.negative);
        let nonzero = self.select(invalid, z.nan, numeric);
        let same_sign = self.eq(a.negative, z.negative);
        let signed_zero = self.mul(same_sign, z.zero);
        Ok(self.select(a.zero, signed_zero, nonzero))
    }

    fn flush(&mut self, f: Format, a: i128, z: i128) -> Result<ExprId> {
        let a = self.decode(f, a)?;
        let z = self.decode(f, z)?;
        let hidden = self.n(1 << f.fraction_bits());
        let keep = self.le(hidden, a.magnitude);
        let expected = self.mul(keep, a.magnitude);
        let sign = self.eq(a.negative, z.negative);
        let ok = self.eq(expected, z.magnitude);
        Ok(self.mul(sign, ok))
    }

    fn fused(&mut self, f: Format, a: i128, b: i128, c: i128, z: i128) -> Result<ExprId> {
        let a = self.decode(f, a)?;
        let b = self.decode(f, b)?;
        let c = self.decode(f, c)?;
        let z = self.decode(f, z)?;
        let x = self.units(f, a.magnitude, a.hint);
        let y = self.units(f, b.magnitude, b.hint);
        let t = self.units(f, c.magnitude, c.hint);
        let k = self.n(f.unit_shift().into());
        let d = self.power(k);
        // Check a single rounding cell, without ever materializing a
        // floating-point product. Both terms have the same denominator.
        let xy = self.mul(x, y);
        let td = self.mul(t, d);
        let positive_product = self.eq(a.negative, b.negative);
        let negative_product = self.not(positive_product);
        let same = self.eq(negative_product, c.negative);
        let sum = self.add(xy, td);
        let left = self.sub(xy, td);
        let right = self.sub(td, xy);
        let diff = self.add(left, right);
        let n = self.select(same, sum, diff);
        let rounded = self.interval(f, &z, n, d);
        let le = self.le(xy, td);
        let ge = self.le(td, xy);
        let nonnegative = self.select(negative_product, le, ge);
        let difference_sign = self.not(nonnegative);
        let finite_sign = self.select(same, negative_product, difference_sign);
        let prod_inf = self.or(a.infinity, b.infinity);
        let infinite = self.or(prod_inf, c.infinity);
        let infinite_sign = self.select(prod_inf, negative_product, c.negative);
        let sign = self.select(infinite, infinite_sign, finite_sign);
        let sign_ok = self.eq(sign, z.negative);
        let magnitude = self.select(infinite, z.infinity, rounded);
        let numeric = self.mul(sign_ok, magnitude);
        let defined = self.not(z.nan);
        let numeric = self.mul(numeric, defined);
        let zero = self.or(a.zero, b.zero);
        let invalid_mul = self.mul(prod_inf, zero);
        let both_inf = self.mul(prod_inf, c.infinity);
        let opposite = self.not(same);
        let invalid_add = self.mul(both_inf, opposite);
        let invalid = self.or(invalid_mul, invalid_add);
        let nan = self.or(a.nan, b.nan);
        let nan = self.or(nan, c.nan);
        let nan = self.or(nan, invalid);
        Ok(self.select(nan, z.nan, numeric))
    }

    fn rounded(&mut self, f: Format, op: Op, a: i128, b: i128, z: i128) -> Result<ExprId> {
        let a = self.decode(f, a)?;
        let b = self.decode(f, b)?;
        let z = self.decode(f, z)?;
        let x = self.units(f, a.magnitude, a.hint);
        let y = self.units(f, b.magnitude, b.hint);
        let sx = a.negative;
        let sy = if op == Op::Sub {
            self.not(b.negative)
        } else {
            b.negative
        };
        let same_sign = self.eq(sx, sy);
        let opposite = self.not(same_sign);
        let infinite = self.or(a.infinity, b.infinity);
        let both_inf = self.mul(a.infinity, b.infinity);

        // The ordinary result magnitude is n/d in least-subnormal units.
        // Each exceptional case is selected by a kernel predicate as well.
        let (invalid, negative, magnitude_ok) = match op {
            Op::Sqrt | Op::Ftz | Op::Fma => bail!("expected a binary operation"),
            Op::Add | Op::Sub => {
                let invalid = self.mul(both_inf, opposite);
                let sum = self.add(x, y);
                let xy = self.sub(x, y);
                let yx = self.sub(y, x);
                let difference = self.add(xy, yx);
                let n = self.select(same_sign, sum, difference);
                // Opposite signs cancel to +0. Two negative zeros give -0.
                let x_le_y = self.le(x, y);
                let x_ge_y = self.le(y, x);
                let nonnegative = self.select(sx, x_le_y, x_ge_y);
                let negative_diff = self.not(nonnegative);
                let negative = self.select(same_sign, sx, negative_diff);
                let one = self.n(1);
                let rounded = self.interval(f, &z, n, one);
                (
                    invalid,
                    negative,
                    self.select(infinite, z.infinity, rounded),
                )
            }
            Op::Mul | Op::Div => {
                let shift = self.n(match f {
                    Format::F32 => 149,
                    Format::F64 => 1074,
                });
                let scale = self.power(shift);
                if op == Op::Mul {
                    let any_zero = self.or(a.zero, b.zero);
                    let invalid = self.mul(infinite, any_zero);
                    let n = self.mul(x, y);
                    let rounded = self.interval(f, &z, n, scale);
                    (
                        invalid,
                        opposite,
                        self.select(infinite, z.infinity, rounded),
                    )
                } else {
                    let both_zero = self.mul(a.zero, b.zero);
                    let invalid = self.or(both_zero, both_inf);
                    let unbounded = self.or(a.infinity, b.zero);
                    let n = self.mul(x, scale);
                    let rounded = self.interval(f, &z, n, y);
                    let finite = self.select(b.infinity, z.zero, rounded);
                    (
                        invalid,
                        opposite,
                        self.select(unbounded, z.infinity, finite),
                    )
                }
            }
        };
        let input_nan = self.or(a.nan, b.nan);
        let nan = self.or(input_nan, invalid);
        let sign_ok = self.eq(negative, z.negative);
        let numeric = self.mul(sign_ok, magnitude_ok);
        let defined = self.not(z.nan);
        let numeric = self.mul(defined, numeric);
        Ok(self.select(nan, z.nan, numeric))
    }
}

impl Model {
    /// Validate every proposed fold before its rank can justify a contract.
    /// Rebuild the same theorems on replay, independent of the stored proofs.
    pub fn check_closed(&self, mut checked: impl FnMut(usize, AxiomReport)) -> Result<usize> {
        let mut count = 0;
        let literal = |v: &V| matches!(v.node(), Node::Int(_));
        let mut it = self
            .steps
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                literal(&s.result)
                    || (literal(&s.left)
                        && s.right.as_ref().is_none_or(literal)
                        && s.addend.as_ref().is_none_or(literal))
            })
            .peekable();
        while it.peek().is_some() {
            let mut arith = Arithmetic::new()?;
            let mut roots = vec![];
            for (i, step) in it.by_ref().take(64) {
                let Step {
                    format,
                    op,
                    left,
                    right,
                    addend,
                    result,
                    ..
                } = step;
                let (Node::Int(a), Node::Int(z)) = (left.node(), result.node()) else {
                    bail!(
                        "inconsistent closed float operation at {}:{}",
                        step.line,
                        step.column
                    )
                };
                let predicate = match (
                    op,
                    right.as_ref().map(V::node),
                    addend.as_ref().map(V::node),
                ) {
                    (Op::Sqrt, None, None) if *format == Format::F64 => arith.sqrt64(*a, *z)?,
                    (Op::Ftz, None, None) => arith.flush(*format, *a, *z)?,
                    (Op::Fma, Some(Node::Int(b)), Some(Node::Int(c))) => {
                        arith.fused(*format, *a, *b, *c, *z)?
                    }
                    (_, Some(Node::Int(b)), None) => arith.rounded(*format, *op, *a, *b, *z)?,
                    _ => bail!("invalid float operation at {}:{}", step.line, step.column),
                };
                let name = format!("float_rne_{i}");
                arith.theorem(&name, predicate);
                roots.push((i, name));
            }
            let mut lib = arith.terms.0.library(Default::default());
            for (i, name) in roots {
                let step = &self.steps[i];
                let proof = lib.check_named(&name, true).with_context(|| {
                    format!(
                        "invalid {:?} RNE result at {}:{}",
                        step.op, step.line, step.column
                    )
                })?;
                checked(i, proof.axiom_report());
                count += 1;
            }
        }
        Ok(count)
    }
}

pub(in crate::vc) fn check_goal(vc: &Conditions, goal: &Goal) -> Result<AxiomReport> {
    ensure!(
        goal.kind == DECIDE && goal.facts.is_empty() && goal.introduced.is_empty(),
        "expected a closed float_decide goal"
    );
    let mut arith = Arithmetic::new()?;
    let proposition = arith.closed(vc, &goal.conclusion, &mut 16384, 128)?;
    arith.theorem(DECIDE, proposition);
    let mut lib = arith.terms.0.library(Default::default());
    let proof = lib
        .check_named(DECIDE, true)
        .context("float_decide() could not prove the closed proposition")?;
    Ok(proof.axiom_report())
}
