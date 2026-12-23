//! Scalar floating-point VCs. An integer *rank* is an encoding, never the
//! real value of a float. From -infinity to +infinity the ranks increase,
//! with distinct adjacent ranks for -0 and +0. All NaNs project to one
//! extra rank. Raw NaN bits must never be recovered from this projection.
//!
//! The program-to-VC translation is trusted. Integer arithmetic proposes
//! closed results. Model::check_closed checks each in the kernel.
//! Open operations are over-approximated by fresh ranks and universal
//! class constraints. Native proofs only use the resulting integer VCs.
use super::{Conditions, Node, Sort, V};
use serde::Serialize;
mod decide;
pub mod real;
pub mod reduction;
mod software;
pub(super) use decide::check_goal;
pub const DECIDE: &str = "float_decide";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum Format {
    F32,
    F64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    Fma,
    Ftz,
}

impl Format {
    /// Sufficient raw-bit guard for removing a single literal RHS. Multiplying
    /// or dividing by one preserves the exact significand and its sign. A
    /// zero addend can only change a zero sign. Never copy a NaN payload
    /// in place of arithmetic, even if the contract only observes the model.
    pub fn identity_guard(self, op: Op, rhs: i128, lhs: &V) -> Option<V> {
        let one = match self {
            Self::F32 => 0x3f80_0000,
            Self::F64 => 0x3ff0_0000_0000_0000,
        };
        let finite = self.finite(lhs);
        match (op, rhs) {
            (Op::Mul | Op::Div, k) if k == one => Some(finite),
            (Op::Add, -1) | (Op::Sub, 0) => Some(finite),
            (Op::Add, 0) | (Op::Sub, -1) => Some(finite.and(lhs.eqv(-1).not())),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }

    pub fn sign(self) -> i128 {
        match self {
            Self::F32 => 1 << 31,
            Self::F64 => 1 << 63,
        }
    }

    pub fn infinity(self) -> i128 {
        match self {
            Self::F32 => 0x7f80_0000,
            Self::F64 => 0x7ff0_0000_0000_0000,
        }
    }

    pub fn rank(self, bits: u64) -> i128 {
        let bits = i128::from(bits);
        let magnitude = bits & (self.sign() - 1);
        if magnitude > self.infinity() {
            self.infinity() + 1
        } else if bits & self.sign() != 0 {
            -magnitude - 1
        } else {
            magnitude
        }
    }

    // Pick a quiet NaN for diagnostics and differential testing only.
    pub(in crate::vc) fn representative(self, rank: i128) -> u128 {
        let bits = if rank > self.infinity() {
            self.infinity() + (self.sign() - self.infinity()) / 2
        } else if rank < 0 {
            self.sign() - 1 - rank
        } else {
            rank
        };
        bits as u128
    }

    /// Only for diagnostics. Never expose the chosen NaN payload to logic.
    pub fn display(self, rank: i128) -> String {
        let bits = self.representative(rank);
        match self {
            Self::F32 => format!("{:?} (f32)", f32::from_bits(bits as u32)),
            Self::F64 => format!("{:?} (f64)", f64::from_bits(bits as u64)),
        }
    }

    pub fn range(self, rank: &V) -> V {
        rank.between(-self.infinity() - 1, self.infinity() + 1)
    }

    /// Vector cells store the original bits, including the NaN payload.
    pub fn rank_expression(self, bits: &V) -> V {
        let sign = self.sign();
        let inf = self.infinity();
        let signed = bits.lt(sign).choose(bits, &V::from(sign - 1).minus(bits));
        signed
            .between(-inf - 1, inf)
            .choose(&signed, &V::from(inf + 1))
    }

    pub fn nan(self, rank: &V) -> V {
        rank.eqv(self.infinity() + 1)
    }

    pub fn finite(self, rank: &V) -> V {
        rank.between(-self.infinity(), self.infinity() - 1)
    }

    pub fn neg(self, rank: &V) -> V {
        if let Node::Int(n) = rank.node() {
            return V::from(if *n > self.infinity() { *n } else { -1 - n });
        }
        self.nan(rank).choose(rank, &V::from(-1).minus(rank))
    }

    /// The second component is an independent witness for the raw bits
    /// on the NaN path. It is shared by copies, never by repeated arithmetic.
    pub fn bits(self, rank: &V, nan_bits: &V) -> V {
        if let Node::Int(n) = rank.node() {
            if *n > self.infinity() {
                return nan_bits.clone();
            }
            return V::from(self.representative(*n) as i128);
        }
        let negative = V::from(self.sign() - 1).minus(rank);
        self.nan(rank)
            .choose(nan_bits, &rank.lt(0).choose(&negative, rank))
    }

    pub fn flip_sign(self, bits: &V) -> V {
        let sign = self.sign();
        if let Node::Int(n) = bits.node() {
            return V::from(n ^ sign);
        }
        bits.lt(sign).choose(&bits.plus(sign), &bits.minus(sign))
    }

    pub fn equal(self, a: &V, b: &V) -> V {
        if a == b {
            return self.nan(a).not();
        }
        // A nonzero, non-NaN literal fixes a single numerical rank.
        // Comparing with a zero literal still permits both signs.
        for (constant, other) in [(a, b), (b, a)] {
            if let Node::Int(n) = constant.node() {
                return match *n {
                    -1 | 0 => zero(other),
                    n if n > self.infinity() => V::boolean(false),
                    n => other.eqv(n),
                };
            }
        }
        self.nan(a).not().and(a.eqv(b).or(zero(a).and(zero(b))))
    }

    pub fn less(self, a: &V, b: &V, inclusive: bool) -> V {
        // NaN sorts last in the encoding, but is unordered under IEEE.
        if let Node::Int(n) = b.node() {
            if *n > self.infinity() {
                return V::boolean(false);
            }
            if matches!(n, -1 | 0) {
                return if inclusive { a.le(0) } else { a.lt(-1) };
            }
            return if inclusive { a.le(b) } else { a.lt(b) };
        }
        let ordered = self.nan(b).not();
        if let Node::Int(n) = a.node() {
            if *n > self.infinity() {
                return V::boolean(false);
            }
            // Only a zero needs a sign adjustment. Keep a nonzero literal
            // bound visible to interval inference, including for division.
            let bound = if matches!(n, -1 | 0) {
                V::from(if inclusive { -1 } else { 0 })
            } else {
                a.clone()
            };
            return ordered.and(if inclusive { bound.le(b) } else { bound.lt(b) });
        }
        if inclusive {
            ordered.and(a.le(b).or(a.eqv(0).and(b.eqv(-1))))
        } else {
            ordered.and(a.lt(b).and(a.eqv(-1).and(b.eqv(0)).not()))
        }
    }
}

fn zero(x: &V) -> V {
    x.between(-1, 0)
}

/// Ordered operations are part of the archive even when constant folding
/// or congruence would otherwise erase the distinction between two programs.
#[derive(Clone, Debug, Serialize)]
pub struct Step {
    pub line: usize,
    pub column: usize,
    pub format: Format,
    pub op: Op,
    pub left: V,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub right: Option<V>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub addend: Option<V>,
    pub result: V,
}

type OperationKey = (Format, Op, V, Option<V>, Option<V>);

#[derive(Default)]
pub struct Model {
    pub inputs: Vec<(Format, V)>,
    pub literals: Vec<(usize, usize, Format, u64)>,
    pub steps: Vec<Step>,
    pub reductions: Vec<reduction::Reduction>,
    pub comparisons: Vec<real::Comparison>,
    known: std::collections::HashMap<OperationKey, V>,
    pub facts: Vec<V>,
}

impl Model {
    pub const VERSION: &'static str = "binary-rne-4";

    pub fn is_empty(&self) -> bool {
        self.inputs.is_empty()
            && self.reductions.is_empty()
            && self.literals.is_empty()
            && self.steps.is_empty()
            && self.comparisons.is_empty()
    }

    // Only expand the payload constraints when there is a raw observation.
    // Both signs are possible and the trailing significand is nonzero.
    pub fn observe_bits(&mut self, f: Format, x: &V, bits: &V) {
        let (sign, inf) = (f.sign(), f.infinity());
        let nan_bits = bits
            .between(inf + 1, sign - 1)
            .or(bits.between(sign + inf + 1, 2 * sign - 1));
        self.facts.push(f.nan(x).implies(nan_bits));
    }

    pub fn binary(
        &mut self,
        vc: &mut Conditions,
        site: (usize, usize),
        format: Format,
        op: Op,
        left: V,
        right: V,
    ) -> V {
        let key = (format, op, left.clone(), Some(right.clone()), None);
        let result = if let (Node::Int(x), Node::Int(y)) = (left.node(), right.node()) {
            V::from(format.evaluate(op, *x, *y))
        } else if let Some(value) = self.known.get(&key) {
            value.clone()
        } else {
            let out = vc.fresh(Sort::Int);
            self.constrain(format, op, &left, &right, &out);
            self.known.insert(key, out.clone());
            out
        };
        self.steps.push(Step {
            line: site.0,
            column: site.1,
            format,
            op,
            left,
            right: Some(right),
            addend: None,
            result: result.clone(),
        });
        result
    }

    pub fn sqrt64(&mut self, vc: &mut Conditions, site: (usize, usize), x: V) -> V {
        let f = Format::F64;
        let key = (f, Op::Sqrt, x.clone(), None, None);
        let result = if let Node::Int(rank) = x.node() {
            V::from(software::sqrt64(*rank))
        } else if let Some(value) = self.known.get(&key) {
            value.clone()
        } else {
            let z = vc.fresh(Sort::Int);
            let inf = f.infinity();
            // Both zeros preserve sign. Negative nonzero inputs, including
            // -infinity, are invalid. Positive finite roots are normal.
            self.facts.extend([
                f.range(&z),
                f.nan(&z).eqv(f.nan(&x).or(x.lt(-1))),
                zero(&x).or(x.eqv(inf)).implies(z.eqv(&x)),
                x.between(1, inf - 1)
                    .implies(z.between(486i128 << 52, (1535i128 << 52) - 1)),
            ]);
            self.known.insert(key, z.clone());
            z
        };
        self.steps.push(Step {
            line: site.0,
            column: site.1,
            format: f,
            op: Op::Sqrt,
            left: x,
            right: None,
            addend: None,
            result: result.clone(),
        });
        result
    }

    /// Explicit output flushing. Flushing an input requires a separate
    /// operation at its use site. A negative subnormal becomes negative zero.
    pub fn ftz(&mut self, site: (usize, usize), format: Format, x: V) -> V {
        let unit = 1i128 << format.fraction_bits();
        let result = if let Node::Int(r) = x.node() {
            V::from(format.flush(*r))
        } else {
            x.between(-unit, -2).choose(
                &V::from(-1),
                &x.between(1, unit - 1).choose(&V::from(0), &x),
            )
        };
        self.steps.push(Step {
            line: site.0,
            column: site.1,
            format,
            op: Op::Ftz,
            left: x,
            right: None,
            addend: None,
            result: result.clone(),
        });
        result
    }

    pub fn fma(
        &mut self,
        vc: &mut Conditions,
        site: (usize, usize),
        format: Format,
        [x, y, c]: [V; 3],
    ) -> V {
        let key = (format, Op::Fma, x.clone(), Some(y.clone()), Some(c.clone()));
        let result =
            if let (Node::Int(a), Node::Int(b), Node::Int(t)) = (x.node(), y.node(), c.node()) {
                V::from(format.fused(*a, *b, *t))
            } else if let Some(value) = self.known.get(&key) {
                value.clone()
            } else {
                let z = vc.fresh(Sort::Int);
                let inf = format.infinity();
                let infinite = |r: &V| r.eqv(inf).or(r.eqv(-inf - 1));
                let sign = x.lt(0).eqv(y.lt(0)).not();
                let opposite = sign.eqv(c.lt(0)).not();
                let invalid = infinite(&x)
                    .and(zero(&y))
                    .or(infinite(&y).and(zero(&x)))
                    .or(infinite(&x)
                        .or(infinite(&y))
                        .and(infinite(&c))
                        .and(opposite));
                let nan = format
                    .nan(&x)
                    .or(format.nan(&y))
                    .or(format.nan(&c))
                    .or(invalid);
                self.facts
                    .extend([format.range(&z), format.nan(&z).eqv(nan)]);
                self.known.insert(key, z.clone());
                z
            };
        self.steps.push(Step {
            line: site.0,
            column: site.1,
            format,
            op: Op::Fma,
            left: x,
            right: Some(y),
            addend: Some(c),
            result: result.clone(),
        });
        result
    }

    // Only unconditional facts about these operands may be shared across
    // branches. In particular, never infer finiteness just from finite inputs.
    fn constrain(&mut self, f: Format, op: Op, a: &V, b: &V, result: &V) {
        let inf = f.infinity();
        let pos = |x: &V| x.eqv(inf);
        let neg = |x: &V| x.eqv(-inf - 1);
        let infinite = |x: &V| pos(x).or(neg(x));
        let invalid = match op {
            Op::Add => pos(a).and(neg(b)).or(neg(a).and(pos(b))),
            Op::Sub => pos(a).and(pos(b)).or(neg(a).and(neg(b))),
            Op::Mul => zero(a).and(infinite(b)).or(infinite(a).and(zero(b))),
            Op::Div => zero(a).and(zero(b)).or(infinite(a).and(infinite(b))),
            Op::Sqrt | Op::Fma | Op::Ftz => unreachable!("expected a binary operation"),
        };
        self.facts.push(f.range(result));
        self.facts
            .push(f.nan(result).eqv(f.nan(a).or(f.nan(b)).or(invalid)));
        if let Node::Int(rhs) = b.node()
            && let Some(guard) = f.identity_guard(op, *rhs, a)
        {
            self.facts.push(guard.implies(result.eqv(a)));
        }

        // MAX/2 is exactly representable. Bounding both operands by it
        // excludes overflow in either direction, including for subtraction.
        if matches!(op, Op::Add | Op::Sub) {
            let half = inf - (f.sign() - inf) - 1;
            let small = |x: &V| x.between(-half - 1, half);
            self.facts
                .push(small(a).and(small(b)).implies(f.finite(result)));
        }
    }
}
