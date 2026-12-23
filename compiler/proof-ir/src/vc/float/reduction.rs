//! Absolute error for a finite sum, mean, or dot. The invariant is by
//! number of real leaves, so it covers both a left fold and every split
//! of a Rayon reduction. Adding an empty partial sum costs no real error.
use super::{
    Format, Node, V,
    real::{abs, exact, half_ulp, integer, power},
};
use crate::vc::{Conditions, Sort};
use anyhow::{Context, Result, ensure};
use num_rational::BigRational as Q;
use serde::{Serialize, Serializer};

pub const DOMAIN: &str = "float reduction domain";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Kind {
    Sum,
    Mean,
    Dot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Order {
    ForEach,
    Indexed,
    While,
    Rayon,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Vector {
    pub format: Format,
    pub data: V,
    pub len: V,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Reference {
    pub kind: Kind,
    pub left: Vector,
    pub right: Option<Vector>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Domain {
    pub vector: Vector,
    pub index: V,
    pub lo: i128,
    pub hi: i128,
}

impl Domain {
    pub fn predicate(&self) -> V {
        let v = &self.vector;
        let bits = v.data.read(&self.index);
        // Negative words run backwards. Keep the two contiguous unsigned
        // intervals so the exported all() guard only needs integer compares.
        let mask = v.format.sign() - 1;
        let inside = if self.hi < 0 {
            bits.between(mask - self.hi, mask - self.lo)
        } else if self.lo >= 0 {
            bits.between(self.lo, self.hi)
        } else {
            bits.between(0, self.hi)
                .or(bits.between(mask + 1, mask - self.lo))
        };
        self.index.forall(self.index.index(&v.len).implies(inside))
    }

    fn magnitude(&self) -> Result<Q> {
        let f = self.vector.format;
        ensure!(
            matches!(self.index.node(), Node::Var(_, Sort::Int)),
            "expected reduction index"
        );
        ensure!(self.lo <= self.hi, "empty reduction element interval");
        Ok(abs(&exact(f, self.lo)?).max(abs(&exact(f, self.hi)?)))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Fold {
    pub kind: Kind,
    pub order: Order,
    pub length: [i128; 2],
    pub left: Domain,
    pub right: Option<Domain>,
}

fn rational<S: Serializer>(q: &Q, s: S) -> Result<S::Ok, S::Error> {
    s.collect_str(q)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Bound {
    // Per-operation absolute errors, and the bound in final output units.
    #[serde(serialize_with = "rational")]
    product: Q,
    #[serde(serialize_with = "rational")]
    addition: Q,
    #[serde(serialize_with = "rational")]
    division: Q,
    #[serde(serialize_with = "rational")]
    absolute: Q,
    leaf_rank: i128,
    max_rank: i128,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Reduction {
    pub site: (usize, usize),
    pub fold: Fold,
    pub result: V,
    pub first_goal: usize,
    bound: Bound,
}

// Round a nonnegative rational magnitude outwards without host floats.
fn ceiling(f: Format, x: &Q) -> Result<i128> {
    let (mut l, mut r) = (0, f.infinity() - 1);
    ensure!(*x <= exact(f, r)?, "reduction may overflow");
    while l < r {
        let m = (l + r) / 2;
        if exact(f, m)? < *x {
            l = m + 1;
        } else {
            r = m;
        }
    }
    Ok(l)
}

impl Fold {
    pub fn obligations(&self) -> Vec<V> {
        let [lo, hi] = self.length;
        let n = &self.left.vector.len;
        let mut goals = vec![n.between(lo, hi), self.left.predicate()];
        if let Some(b) = &self.right {
            goals.push(n.eqv(&b.vector.len));
            goals.push(b.predicate());
        }
        goals
    }

    fn validate(&self) -> Result<()> {
        let [lo, n] = self.length;
        let f = self.left.vector.format;
        ensure!(
            0 <= lo && lo <= n && n <= i128::from(i64::MAX),
            "invalid reduction length interval"
        );
        ensure!(
            (self.kind == Kind::Dot) == self.right.is_some(),
            "invalid reduction operands"
        );
        if self.kind == Kind::Mean {
            ensure!(lo > 0, "mean requires a nonempty vector");
            ensure!(
                n <= 1i128 << (f.fraction_bits() + 1),
                "mean length must be exactly representable"
            );
        }
        if let Some(b) = &self.right {
            ensure!(b.vector.format == f, "mixed precision in dot product");
        }
        Ok(())
    }

    fn compute(&self) -> Result<Bound> {
        self.validate()?;
        let n = self.length[1];
        let f = self.left.vector.format;
        let max = exact(f, f.infinity() - 1)?;
        let local = |v: &Q| {
            if *v == integer(0) {
                integer(0)
            } else {
                power(half_ulp(f, v))
            }
        };
        let mut peak = self.left.magnitude()?;
        let mut product = integer(0);
        if let Some(b) = &self.right {
            peak *= b.magnitude()?;
            if n > 0 {
                product = local(&peak);
            }
        }
        let leaf_rank = if n == 0 { 0 } else { ceiling(f, &peak)? };
        let leaf = exact(f, leaf_rank)?;
        let count = integer(n);
        let merges = integer((n - 1).max(0));
        let base = &count * &leaf;
        let mut addition = integer(0);
        if n > 1 {
            // Before the last addition the two children contain at most
            // n-2 rounded merges. Raise the spacing until it bounds itself.
            // Each strict increase moves up at least one binary exponent.
            let prior = integer(n - 2);
            loop {
                let peak = &base + &prior * &addition;
                ensure!(peak <= max, "reduction may overflow during accumulation");
                let required = local(&peak);
                if required <= addition {
                    break;
                }
                addition = required;
            }
        }
        let mut absolute = &count * &product + &merges * &addition;
        let mut magnitude = (&base + &merges * &addition).min(max.clone());
        let mut division = integer(0);
        if self.kind == Kind::Mean && n > 1 {
            // (k-1)/k is increasing. Dividing by the *maximum* length
            // here is valid for this ratio, not for an arbitrary numerator.
            let prior = &absolute / &count;
            let peak = &leaf + &prior;
            division = local(&peak);
            absolute = prior + &division;
            magnitude = (peak + &division).min(max);
        }
        Ok(Bound {
            product,
            addition,
            division,
            absolute,
            leaf_rank,
            max_rank: ceiling(f, &magnitude)?,
        })
    }
}

impl Reduction {
    pub fn build(site: (usize, usize), fold: Fold, result: V, first_goal: usize) -> Result<Self> {
        let bound = fold.compute()?;
        Ok(Self {
            site,
            fold,
            result,
            first_goal,
            bound,
        })
    }

    pub fn format(&self) -> Format {
        self.fold.left.vector.format
    }

    pub fn reference(&self) -> Reference {
        Reference {
            kind: self.fold.kind,
            left: self.fold.left.vector.clone(),
            right: self.fold.right.as_ref().map(|d| d.vector.clone()),
        }
    }

    pub fn ranks(&self) -> [i128; 2] {
        [-1 - self.bound.max_rank, self.bound.max_rank]
    }

    pub fn error(&self) -> Q {
        self.bound.absolute.clone()
    }

    pub(super) fn check(&self, vc: &Conditions) -> Result<()> {
        self.fold.validate()?;
        self.check_bound()?;
        for (i, expected) in self.fold.obligations().into_iter().enumerate() {
            let at = self
                .first_goal
                .checked_add(i)
                .context("invalid reduction proof index")?;
            let g = vc.goals.get(at).context("missing reduction proof")?;
            ensure!(
                g.kind == DOMAIN && g.conclusion == expected,
                "invalid reduction domain proof"
            );
        }
        Ok(())
    }

    // Validate the proposed invariant directly. This does not run the
    // spacing search or the outward binary search used by the generator.
    fn check_bound(&self) -> Result<()> {
        let n = self.fold.length[1];
        let b = &self.bound;
        let f = self.format();
        let max = exact(f, f.infinity() - 1)?;
        let leaf = exact(f, b.leaf_rank)?;
        let output = exact(f, b.max_rank)?;
        let mut peak = self.fold.left.magnitude()?;
        if let Some(r) = &self.fold.right {
            peak *= r.magnitude()?;
            if n > 0 {
                check_round(f, &peak, &b.product)?;
            }
        } else {
            ensure!(b.product == integer(0), "unexpected product error");
        }
        // The outer endpoint is representable, so monotonicity of RNE
        // bounds the rounded values by that endpoint too.
        ensure!(n == 0 || peak <= leaf, "insufficient reduction leaf bound");
        if n > 1 {
            let before = integer(n) * &leaf + integer(n - 2) * &b.addition;
            check_round(f, &before, &b.addition)?;
        } else {
            ensure!(b.addition == integer(0), "unexpected addition error");
        }
        let k = integer(n);
        let additions = integer((n - 1).max(0)) * &b.addition;
        if self.fold.kind == Kind::Mean && n > 1 {
            // Cross-multiplied form of the mean bound, including the final RNE.
            let numerator = &k * &leaf + &additions;
            check_round(f, &(&numerator / &k), &b.division)?;
            ensure!(
                &k * (&b.absolute - &b.division) == additions,
                "invalid mean error"
            );
            let total = numerator + &k * &b.division;
            ensure!(&k * &output >= total.min(&k * &max), "invalid mean range");
            return Ok(());
        }
        ensure!(b.division == integer(0), "unexpected division error");
        let error = &k * &b.product + &additions;
        let magnitude = &k * &leaf + &additions;
        ensure!(
            error == b.absolute && output >= magnitude.min(max),
            "invalid reduction bound"
        );
        Ok(())
    }
}

// For |x| <= 2^k the greatest half-gap below that endpoint is
// 2^(k-fraction_bits-2), floored at half a least-subnormal step.
fn check_round(f: Format, peak: &Q, error: &Q) -> Result<()> {
    ensure!(
        *peak <= exact(f, f.infinity() - 1)?,
        "nonfinite reduction intermediate"
    );
    if *peak == integer(0) && *error == integer(0) {
        return Ok(());
    }
    let e = error.numer().bits() as i32 - error.denom().bits() as i32;
    ensure!(
        e >= -(f.unit_shift() as i32) - 1
            && power(e) == *error
            && *peak <= power(e + f.fraction_bits() as i32 + 2),
        "insufficient reduction rounding bound"
    );
    Ok(())
}
