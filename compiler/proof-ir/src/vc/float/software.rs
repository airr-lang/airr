//! Candidate generator for the integer model in Arithmetic/Scalar.airr.
//! Magnitudes are integers in units of the least positive subnormal.
//! The kernel independently decodes the operands and checks the result.
use super::{Format, Op};
use num_bigint::BigUint;

// Field convention of NativeBinary64.sqrtPositiveFiniteSpec. Normalize the
// input, choose floor(e/2), then round the shifted integer square root by
// its remainder. The largest shifted radicand fits in 106 bits.
pub(super) fn sqrt64(rank: i128) -> i128 {
    let inf = Format::F64.infinity();
    if rank == -1 || rank == 0 || rank == inf {
        return rank;
    }
    if rank < -1 || rank > inf {
        return inf + 1;
    }
    let bits = rank as u64;
    let hidden = 1u64 << 52;
    let exponent = bits >> 52;
    let fraction = bits & (hidden - 1);
    let (m, scale) = if exponent == 0 {
        (fraction, 0)
    } else {
        (hidden + fraction, exponent - 1)
    };
    let e = m.ilog2() as i32 + scale as i32 - 1074;
    let encoded = (e.div_euclid(2) + 1023) as u64;
    let shift = scale + 1076 - 2 * encoded;
    let n = u128::from(m) << shift;
    let q = n.isqrt();
    let y = q as u64 + u64::from(n - q * q > q);
    i128::from((encoded << 52) + (y - hidden))
}

impl Format {
    pub fn fraction_bits(self) -> u32 {
        match self {
            Self::F32 => 23,
            Self::F64 => 52,
        }
    }

    pub fn unit_shift(self) -> u32 {
        match self {
            Self::F32 => 149,
            Self::F64 => 1074,
        }
    }

    pub fn units(self, magnitude: u64) -> BigUint {
        let t = self.fraction_bits();
        let exp = magnitude >> t;
        if exp == 0 {
            return magnitude.into();
        }
        let hidden = 1u64 << t;
        BigUint::from(hidden + (magnitude & (hidden - 1))) << (exp - 1)
    }

    /// Enclose n by adjacent scaled values L <= n < H. At the top,
    /// infinity stands for the next power of two. At a tie only an odd
    /// lower significand increments. See Scalar.bracket and Scalar.software_rne.
    fn round(self, n: BigUint, d: BigUint) -> i128 {
        debug_assert!(d != BigUint::ZERO);
        let mut hi = self.infinity() as u64;
        let scaled = |k| self.units(k) * &d;
        let mut h = scaled(hi);
        if n >= h {
            return hi.into();
        }
        let (mut lo, mut l) = (0, BigUint::ZERO);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            let value = scaled(mid);
            if value <= n {
                (lo, l) = (mid, value);
            } else {
                (hi, h) = (mid, value);
            }
        }
        i128::from(lo) + i128::from((n << 1u8) + (lo & 1) > l + h)
    }

    pub fn flush(self, rank: i128) -> i128 {
        let hidden = 1i128 << self.fraction_bits();
        if (-hidden..hidden).contains(&rank) {
            -i128::from(rank < 0)
        } else {
            rank
        }
    }

    /// With unit 1/D, form the signed numerator X*Y + C*D over D in
    /// least-subnormal units. In particular a finite product cannot overflow
    /// before cancellation against the addend.
    pub fn fused(self, a: i128, b: i128, c: i128) -> i128 {
        let inf = self.infinity();
        if [a, b, c].iter().any(|r| !(-inf - 1..=inf).contains(r)) {
            return inf + 1;
        }
        let mag = |r: i128| if r < 0 { -1 - r } else { r };
        let (x, y, z) = (mag(a), mag(b), mag(c));
        let negative = (a < 0) ^ (b < 0);
        let same = negative == (c < 0);
        let signed = |s: bool, m: i128| if s { -1 - m } else { m };
        if x == inf || y == inf {
            return if x == 0 || y == 0 || (z == inf && !same) {
                inf + 1
            } else {
                signed(negative, inf)
            };
        }
        if z == inf {
            return c;
        }
        let product = self.units(x as u64) * self.units(y as u64);
        let offset = self.units(z as u64) << self.unit_shift();
        let d = BigUint::from(1u8) << self.unit_shift();
        if same {
            signed(negative, self.round(product + offset, d))
        } else if product == offset {
            0
        } else if product > offset {
            signed(negative, self.round(product - offset, d))
        } else {
            signed(!negative, self.round(offset - product, d))
        }
    }

    pub fn evaluate(self, op: Op, a: i128, b: i128) -> i128 {
        let inf = self.infinity();
        let nan = inf + 1;
        if a > inf || b > inf || a < -nan || b < -nan {
            return nan;
        }
        let mag = |r: i128| if r < 0 { -1 - r } else { r };
        let (x, y) = (mag(a), mag(b));
        let (sx, sy) = (a < 0, (b < 0) ^ (op == Op::Sub));
        let sign = |negative: bool, m: i128| if negative { -1 - m } else { m };
        let product = |m| sign(sx ^ sy, m);
        match op {
            Op::Sqrt => sqrt64(a),
            Op::Ftz => self.flush(a),
            Op::Fma => unreachable!("missing fused addend"),
            Op::Add | Op::Sub if x == inf && y == inf && sx != sy => nan,
            Op::Add | Op::Sub if x == inf => sign(sx, inf),
            Op::Add | Op::Sub if y == inf => sign(sy, inf),
            Op::Mul if (x == 0 && y == inf) || (x == inf && y == 0) => nan,
            Op::Mul if x == inf || y == inf => product(inf),
            Op::Div if (x == 0 && y == 0) || (x == inf && y == inf) => nan,
            Op::Div if x == inf || y == 0 => product(inf),
            Op::Div if y == inf => product(0),
            _ => {
                let (x, y) = (self.units(x as u64), self.units(y as u64));
                let one = BigUint::from(1u8);
                match op {
                    Op::Sqrt | Op::Ftz | Op::Fma => unreachable!(),
                    Op::Add | Op::Sub if sx == sy => sign(sx, self.round(x + y, one)),
                    Op::Add | Op::Sub if x == y => 0,
                    Op::Add | Op::Sub if x > y => sign(sx, self.round(x - y, one)),
                    Op::Add | Op::Sub => sign(sy, self.round(y - x, one)),
                    Op::Mul => product(self.round(x * y, one << self.unit_shift())),
                    Op::Div => product(self.round(x << self.unit_shift(), y)),
                }
            }
        }
    }
}
