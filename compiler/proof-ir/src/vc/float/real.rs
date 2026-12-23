//! Exact arithmetic and interval certificates for finite float expressions.
//! Only leaves are machine values. Interior nodes never round.
use super::reduction::{Reduction, Reference};
use super::{Format, Model, Node, Op, Step, V};
use crate::vc::Conditions;
use anyhow::{Context, Result, bail, ensure};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use serde::Serialize;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum Real {
    Float(Format, V),
    Reduction(Box<Reference>),
    Integer(i128),
    Binary(Op, Box<Real>, Box<Real>),
    Abs(Box<Real>),
    Max(Box<Real>, Box<Real>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Relation {
    Eq,
    Lt,
    Le,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Method {
    Interval,
    Roundoff,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Bound {
    pub format: Format,
    pub rank: V,
    pub lo: i128,
    pub hi: i128,
    pub goal: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Enclosure {
    operation: usize,
    lo: i128,
    hi: i128,
    // Absolute roundoff for this operation is at most 2^exponent.
    // None means no local error is used.
    exponent: Option<i32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Comparison {
    pub left: Real,
    pub relation: Relation,
    pub right: Real,
    pub value: bool,
    pub method: Method,
    pub inputs: Vec<Bound>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub uses_reduction: bool,
    steps: usize,
    enclosures: Vec<Enclosure>,
}

pub(super) fn integer(n: i128) -> Q {
    Q::from_integer(n.into())
}
pub(in crate::vc) fn abs(q: &Q) -> Q {
    if q.numer().sign() == Sign::Minus {
        -q
    } else {
        q.clone()
    }
}
pub(super) fn power(k: i32) -> Q {
    if k < 0 {
        Q::new(1.into(), BigInt::from(1) << -k)
    } else {
        Q::from_integer(BigInt::from(1) << k)
    }
}

pub(in crate::vc) fn exact(format: Format, rank: i128) -> Result<Q> {
    ensure!(
        (-format.infinity()..format.infinity()).contains(&rank),
        "to_real requires a finite value"
    );
    let mag = if rank < 0 { -1 - rank } else { rank };
    let n = BigInt::from(format.units(mag as u64));
    Ok(Q::new(
        if rank < 0 { -n } else { n },
        BigInt::from(1) << format.unit_shift(),
    ))
}

#[derive(Clone)]
struct Range {
    lo: Q,
    hi: Q,
}

impl Range {
    fn point(x: Q) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }
    fn magnitude(&self) -> Q {
        abs(&self.lo).max(abs(&self.hi))
    }
    fn minimum_abs(&self) -> Q {
        if self.lo <= integer(0) && self.hi >= integer(0) {
            integer(0)
        } else {
            abs(&self.lo).min(abs(&self.hi))
        }
    }
    fn binary(&self, op: Op, other: &Self) -> Result<Self> {
        let (a, b, c, d) = (&self.lo, &self.hi, &other.lo, &other.hi);
        let corners = match op {
            Op::Add => {
                return Ok(Self {
                    lo: a + c,
                    hi: b + d,
                });
            }
            Op::Sub => {
                return Ok(Self {
                    lo: a - d,
                    hi: b - c,
                });
            }
            Op::Mul => [a * c, a * d, b * c, b * d],
            Op::Div => {
                ensure!(
                    other.minimum_abs() > integer(0),
                    "interval divisor may be zero"
                );
                [a / c, a / d, b / c, b / d]
            }
            Op::Sqrt | Op::Ftz | Op::Fma => bail!("expected a binary real operation"),
        };
        Ok(Self {
            lo: corners.iter().min().unwrap().clone(),
            hi: corners.into_iter().max().unwrap(),
        })
    }
}

// Bounds on actual machine values, and a bound on the difference from
// evaluating the same operation tree with all intermediate roundings removed.
struct Machine {
    ranks: [i128; 2],
    range: Range,
    ideal: Real,
    error: Q,
}

pub(super) fn half_ulp(f: Format, max: &Q) -> i32 {
    // At an exact power of two only the spacing on its lower side is
    // relevant. Clamp to half a subnormal step for gradual underflow.
    let min = -(f.unit_shift() as i32) - 1;
    if max == &integer(0) {
        return min;
    }
    let k = max.numer().bits() as i32 - max.denom().bits() as i32;
    let ceil = k + i32::from(max > &power(k));
    min.max(ceil - f.fraction_bits() as i32 - 2)
}

struct Evaluation<'a, F> {
    steps: &'a [Step],
    reductions: &'a [Reduction],
    uses_reduction: bool,
    method: Method,
    locate: F,
    inputs: Vec<Bound>,
    enclosures: Vec<Enclosure>,
    corners: Model,
    fuel: usize,
}

impl<F: FnMut(Format, &V) -> Result<Bound>> Evaluation<'_, F> {
    fn visit(&mut self, depth: u8) -> Result<u8> {
        self.fuel = self
            .fuel
            .checked_sub(1)
            .context("real expression work limit")?;
        depth.checked_sub(1).context("real expression depth limit")
    }

    fn machine(&mut self, f: Format, rank: &V, depth: u8) -> Result<Machine> {
        let depth = self.visit(depth)?;
        let leaf = |lo, hi| -> Result<_> {
            Ok(Machine {
                ranks: [lo, hi],
                range: Range {
                    lo: exact(f, lo)?,
                    hi: exact(f, hi)?,
                },
                ideal: Real::Float(f, rank.clone()),
                error: integer(0),
            })
        };
        if let Node::Int(r) = rank.node() {
            return leaf(*r, *r);
        }
        if let Some(r) = self
            .reductions
            .iter()
            .find(|r| r.format() == f && &r.result == rank)
        {
            self.uses_reduction = true;
            let [lo, hi] = r.ranks();
            let mut out = leaf(lo, hi)?;
            out.ideal = Real::Reduction(Box::new(r.reference()));
            out.error = r.error();
            return Ok(out);
        }
        let Some((i, step)) = self
            .steps
            .iter()
            .enumerate()
            .find(|(_, s)| s.format == f && s.result == *rank)
        else {
            if let Some(b) = self
                .inputs
                .iter()
                .find(|b| b.format == f && &b.rank == rank)
            {
                return leaf(b.lo, b.hi);
            }
            let b = (self.locate)(f, rank)?;
            ensure!(
                b.format == f && b.rank == *rank && b.lo <= b.hi,
                "invalid float interval"
            );
            let out = leaf(b.lo, b.hi)?;
            self.inputs.push(b);
            return Ok(out);
        };
        let x = self.machine(f, &step.left, depth)?;
        let y = step
            .right
            .as_ref()
            .map(|rank| self.machine(f, rank, depth))
            .transpose()?;
        let c = step
            .addend
            .as_ref()
            .map(|rank| self.machine(f, rank, depth))
            .transpose()?;
        // A shared SSA value can occur in both the error expression and
        // its reference. Its endpoints need exactly one set of checks.
        let record = !self.enclosures.iter().any(|e| e.operation == i);
        let mut lo = f.infinity() + 1;
        let mut hi = -lo;
        let mut push = |a: i128, b: Option<i128>, c: Option<i128>| {
            let z = match c {
                Some(t) => f.fused(a, b.expect("fma multiplier"), t),
                None => f.evaluate(step.op, a, b.unwrap_or(0)),
            };
            lo = lo.min(z);
            hi = hi.max(z);
            if record {
                self.corners.steps.push(Step {
                    left: a.into(),
                    right: b.map(V::from),
                    addend: c.map(V::from),
                    result: z.into(),
                    ..step.clone()
                });
            }
        };
        let product_error = |y: &Machine| {
            x.range.magnitude() * &y.error + y.range.magnitude() * &x.error + &x.error * &y.error
        };
        let (ideal, error, exponent) = if step.op == Op::Fma {
            let y = y.context("missing multiplier")?;
            let c = c.context("missing addend")?;
            let sum = x
                .range
                .binary(Op::Mul, &y.range)?
                .binary(Op::Add, &c.range)?;
            for a in x.ranks {
                for b in y.ranks {
                    for t in c.ranks {
                        push(a, Some(b), Some(t));
                    }
                }
            }
            let k = half_ulp(f, &sum.magnitude());
            let error = product_error(&y) + c.error + power(k);
            let product = Real::Binary(Op::Mul, Box::new(x.ideal), Box::new(y.ideal));
            (
                Real::Binary(Op::Add, Box::new(product), Box::new(c.ideal)),
                error,
                Some(k),
            )
        } else if let Some(y) = y {
            let exact_op = x.range.binary(step.op, &y.range)?;
            for a in x.ranks {
                for b in y.ranks {
                    push(a, Some(b), None);
                }
            }
            let k = half_ulp(f, &exact_op.magnitude());
            let prior = match step.op {
                Op::Add | Op::Sub => &x.error + &y.error,
                Op::Mul => product_error(&y),
                Op::Div => {
                    let denominator = y.range.minimum_abs() - &y.error;
                    ensure!(denominator > integer(0), "ideal divisor may be zero");
                    (&x.error + exact_op.magnitude() * &y.error) / denominator
                }
                Op::Sqrt | Op::Fma | Op::Ftz => bail!("invalid operation arity"),
            };
            (
                Real::Binary(step.op, Box::new(x.ideal), Box::new(y.ideal)),
                prior + power(k),
                Some(k),
            )
        } else if step.op == Op::Ftz {
            for a in x.ranks {
                push(a, None, None);
            }
            // Flushing is monotone. Only subnormals can change and the
            // displacement is strictly below the smallest normal.
            let h = 1i128 << f.fraction_bits();
            let [l, r] = x.ranks;
            let changed = (l <= -2 && r >= -h) || (l < h && r >= 1);
            let gap = if changed {
                exact(f, h - 1)?
            } else {
                integer(0)
            };
            (
                x.ideal,
                x.error + gap,
                changed.then_some(f.fraction_bits() as i32 - f.unit_shift() as i32),
            )
        } else {
            ensure!(
                step.op == Op::Sqrt && f == Format::F64 && x.ranks[0] >= -1,
                "sqrt interval may contain negative values"
            );
            for a in x.ranks {
                push(a, None, None);
            }
            // No real square-root expression is inferred from a machine root.
            (Real::Float(f, rank.clone()), integer(0), None)
        };
        let range = Range {
            lo: exact(f, lo)?,
            hi: exact(f, hi)?,
        };
        if record {
            self.enclosures.push(Enclosure {
                operation: i,
                lo,
                hi,
                exponent,
            });
        }
        Ok(Machine {
            ranks: [lo, hi],
            range,
            ideal,
            error,
        })
    }

    fn range(&mut self, expr: &Real, depth: u8) -> Result<Range> {
        let depth = self.visit(depth)?;
        match expr {
            Real::Integer(v) => Ok(Range::point(integer(*v))),
            Real::Float(f, x) => Ok(self.machine(*f, x, depth)?.range),
            Real::Reduction(_) => bail!("expected a matching reduction error comparison"),
            Real::Abs(x) => {
                let v = self.range(x, depth)?;
                Ok(Range {
                    lo: v.minimum_abs(),
                    hi: v.magnitude(),
                })
            }
            Real::Max(x, y) => {
                let (a, b) = (self.range(x, depth)?, self.range(y, depth)?);
                Ok(Range {
                    lo: a.lo.max(b.lo),
                    hi: a.hi.max(b.hi),
                })
            }
            Real::Binary(op, x, y) => {
                // A reference identifies a particular pair of input snapshots.
                // Do not infer a range for it from another path's assumptions.
                if *op == Op::Sub && self.method == Method::Roundoff {
                    for (actual, ideal) in [(x, y), (y, x)] {
                        if let (Real::Float(f, v), Real::Reduction(_)) = (&**actual, &**ideal) {
                            let m = self.machine(*f, v, depth)?;
                            ensure!(m.ideal == **ideal, "reduction does not match the reference");
                            return Ok(Range {
                                lo: -&m.error,
                                hi: m.error,
                            });
                        }
                    }
                }
                let a = self.range(x, depth)?;
                let b = self.range(y, depth)?;
                let mut out = a.binary(*op, &b)?;
                if *op == Op::Sub && self.method == Method::Roundoff {
                    for (actual, ideal) in [(x, y), (y, x)] {
                        if let Real::Float(f, v) = &**actual
                            && !matches!(v.node(), Node::Int(_))
                        {
                            let m = self.machine(*f, v, depth)?;
                            if m.ideal == **ideal {
                                out.lo = out.lo.max(-&m.error);
                                out.hi = out.hi.min(m.error);
                            }
                        }
                    }
                }
                ensure!(out.lo <= out.hi, "inconsistent real enclosure");
                Ok(out)
            }
        }
    }
}

impl Comparison {
    pub fn build(
        steps: &[Step],
        method: Method,
        left: Real,
        relation: Relation,
        right: Real,
        locate: impl FnMut(Format, &V) -> Result<Bound>,
    ) -> Result<Self> {
        Self::with_reductions(steps, &[], method, left, relation, right, locate)
    }

    pub fn with_reductions(
        steps: &[Step],
        reductions: &[Reduction],
        method: Method,
        left: Real,
        relation: Relation,
        right: Real,
        locate: impl FnMut(Format, &V) -> Result<Bound>,
    ) -> Result<Self> {
        Self::compute(steps, reductions, method, left, relation, right, locate)
            .map(|(check, _)| check)
    }

    fn compute(
        steps: &[Step],
        reductions: &[Reduction],
        method: Method,
        left: Real,
        relation: Relation,
        right: Real,
        locate: impl FnMut(Format, &V) -> Result<Bound>,
    ) -> Result<(Self, Model)> {
        let mut ev = Evaluation {
            steps,
            reductions,
            uses_reduction: false,
            method,
            locate,
            inputs: vec![],
            enclosures: vec![],
            corners: Model::default(),
            fuel: 2048,
        };
        let (a, b) = (ev.range(&left, 96)?, ev.range(&right, 96)?);
        let value = match relation {
            Relation::Eq if left == right || (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo) => true,
            Relation::Eq if a.hi < b.lo || b.hi < a.lo => false,
            Relation::Lt if a.hi < b.lo => true,
            Relation::Lt if a.lo >= b.hi => false,
            Relation::Le if a.hi <= b.lo => true,
            Relation::Le if a.lo > b.hi => false,
            _ => bail!("cannot establish real comparison from the verified interval"),
        };
        Ok((
            Self {
                left,
                relation,
                right,
                value,
                method,
                inputs: ev.inputs,
                uses_reduction: ev.uses_reduction,
                steps: steps.len(),
                enclosures: ev.enclosures,
            },
            ev.corners,
        ))
    }
}

impl Model {
    /// Bounds must be separate, ordinary VC obligations. Recompute the
    /// enclosure from those operands and check each rounded endpoint.
    pub fn check_reals(
        &self,
        vc: &Conditions,
        mut report: impl FnMut(usize, crate::AxiomReport),
    ) -> Result<usize> {
        for reduction in &self.reductions {
            reduction.check(vc)?;
        }
        let mut count = 0;
        for (i, c) in self.comparisons.iter().enumerate() {
            let steps = self
                .steps
                .get(..c.steps)
                .context("invalid real operation prefix")?;
            if c.inputs.is_empty() && !c.uses_reduction {
                ensure!(c.enclosures.is_empty(), "unexpected symbolic enclosure");
                report(i, super::decide::check_real(c)?);
                continue;
            }
            let mut bounds = c.inputs.iter();
            let (reconstructed, corners) = Comparison::compute(
                steps,
                &self.reductions,
                c.method,
                c.left.clone(),
                c.relation,
                c.right.clone(),
                |_, _| {
                    let b = bounds.next().context("missing real operand interval")?;
                    let g = vc.goals.get(b.goal).context("missing float domain proof")?;
                    ensure!(
                        g.kind == DOMAIN && g.conclusion == b.rank.between(b.lo, b.hi),
                        "invalid float domain proof"
                    );
                    Ok(b.clone())
                },
            )?;
            ensure!(&reconstructed == c, "real comparison certificate mismatch");
            count += corners.check_closed(|_, p| report(i, p))?;
        }
        Ok(count)
    }
}

pub const DOMAIN: &str = "to_real finite interval";
