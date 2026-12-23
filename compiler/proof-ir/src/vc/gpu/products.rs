//! Exhaust the storage codes, checking both the widened binary32 product
//! and its saturating RNE encoding back into the original format. The
//! reference uses integer multiples of each format's least subnormal.
use airr_host_std::tensor::SmallFloat;
use anyhow::{Result, ensure};

#[derive(Clone, Copy)]
struct Spec {
    sign: u8,
    fraction: u32,
    shift: u32, // One unit is 2^-shift.
    last: u8,
    infinity: Option<u8>,
    nan: u8,
}

const FP4: Spec = Spec {
    sign: 8,
    fraction: 1,
    shift: 1,
    last: 7,
    infinity: None,
    nan: 7,
};
const E4: Spec = Spec {
    sign: 128,
    fraction: 3,
    shift: 9,
    last: 126,
    infinity: None,
    nan: 127,
};
const E5: Spec = Spec {
    sign: 128,
    fraction: 2,
    shift: 16,
    last: 123,
    infinity: Some(124),
    nan: 126,
};

pub(super) fn half_units(bits: u8) -> Result<i32> {
    ensure!(bits < 16, "invalid E2M1FN code");
    let magnitude = FP4.units(bits & 7) as i32;
    Ok(if bits < 8 { magnitude } else { -magnitude })
}

/// Exhaust the one-term premise. Each following linear VC is the induction
/// step for an arbitrary previous partial sum and arbitrary next product.
pub(super) fn dot_bound() -> Result<i32> {
    use crate::vc::{Conditions, Sort};
    let mut bound = 0;
    for x in 0..16 {
        for y in 0..16 {
            bound = bound.max((half_units(x)? * half_units(y)?).abs());
        }
    }
    let mut vc = Conditions::default();
    let previous = vc.fresh(Sort::Int);
    let term = vc.fresh(Sort::Int);
    for lane in 0..16 {
        let prior = i128::from(lane * bound);
        let step = i128::from(bound);
        let facts = [previous.between(-prior, prior), term.between(-step, step)];
        vc.push(
            1,
            lane as usize + 1,
            "FP4 partial sum in quarters",
            &facts,
            &previous.plus(&term).between(-prior - step, prior + step),
        );
    }
    let validated = vc.validated()?;
    for i in 0..16 {
        validated.verify(i, &validated.prove(i)?)?;
    }
    ensure!(16 * bound == 2304, "invalid E2M1FN dot bound");
    Ok(16 * bound)
}

impl Spec {
    fn units(self, m: u8) -> u64 {
        let exponent = m >> self.fraction;
        let hidden = 1u64 << self.fraction;
        let fraction = u64::from(m) & (hidden - 1);
        if exponent == 0 {
            fraction
        } else {
            (hidden + fraction) << (exponent - 1)
        }
    }

    fn check(self, candidate: impl Fn(u8, u8) -> (u32, u8)) -> Result<u32> {
        // Products have at most eight significant bits. Even E5M2's
        // largest integer magnitude fits in u32, and its square in u64.
        let grid: Vec<u64> = (0..=self.last)
            .map(|k| self.units(k) << self.shift)
            .collect();
        let mask = self.sign - 1;
        let codes = self.sign | mask;
        let mut pairs = 0;
        for a in 0..=codes {
            for b in 0..=codes {
                let x = a & mask;
                let y = b & mask;
                let sign = (a ^ b) & self.sign;
                let sign32 = u32::from(sign != 0) << 31;
                let (wide, narrow) = candidate(a, b);
                let is_nan = |m| m > self.last && Some(m) != self.infinity;
                let is_inf = Some(x) == self.infinity || Some(y) == self.infinity;
                let valid = if is_nan(x) || is_nan(y) || (is_inf && (x == 0 || y == 0)) {
                    wide & 0x7fff_ffff > 0x7f80_0000 && narrow == self.nan
                } else if is_inf {
                    wide == sign32 | 0x7f80_0000 && narrow == sign | self.last
                } else {
                    let p = self.units(x) * self.units(y);
                    let exact = if p == 0 {
                        0
                    } else {
                        let top = p.ilog2();
                        let exp = 127 + top - 2 * self.shift;
                        let sig = ((u128::from(p) << 23) >> top) as u32;
                        ensure!(
                            (u128::from(sig) << top) == u128::from(p) << 23,
                            "inexact f32 product"
                        );
                        (exp << 23) | (sig & 0x7f_ffff)
                    };
                    let upper = grid.partition_point(|&v| v <= p);
                    let lower = upper - 1;
                    // The last cell extends through overflow. Avoid adding
                    // two large products when testing for an exact tie.
                    let up = upper < grid.len() && {
                        let l = p - grid[lower];
                        let h = grid[upper] - p;
                        l > h || (l == h && lower % 2 == 1)
                    };
                    let rounded = (lower + usize::from(up)) as u8;
                    wide == sign32 | exact && narrow == sign | rounded
                };
                ensure!(valid, "bad low-precision product at {a:#x} * {b:#x}");
                pairs += 1;
            }
        }
        Ok(pairs)
    }
}

pub(super) fn check(fmt: SmallFloat) -> Result<u32> {
    let spec = match fmt {
        SmallFloat::E2M1FN => FP4,
        SmallFloat::E4M3FN => E4,
        SmallFloat::E5M2 => E5,
    };
    spec.check(|a, b| {
        let p = fmt.widen(a) * fmt.widen(b);
        (p.to_bits(), fmt.narrow(p))
    })
}
