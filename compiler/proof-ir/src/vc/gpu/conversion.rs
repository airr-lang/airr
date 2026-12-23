//! Check the lowering-independent RNE conversion model. Decode the target
//! formats as exact dyadics in binary64. All finite values, one extra
//! binade for overflow, and adjacent midpoints are exactly representable.
use super::Format;
use airr_host_std::tensor::{Bf16, Float16, Fp16, Narrowing, SmallFloat};
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::sync::OnceLock;

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Coverage {
    fraction_bits: u32,
    widen_patterns: u32,
    narrow_patterns: u64,
    intervals: u32,
    #[serde(default, skip_serializing_if = "no_products")]
    product_pairs: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    dot16_quarters_bound: Option<i32>,
}

fn no_products(n: &u32) -> bool {
    *n == 0
}

struct Spec {
    frac: u32,
    bias: i32,
    infinity: u16,
    plan: fn(u32) -> Narrowing,
    widen: fn(u16) -> f32,
}

impl Spec {
    fn value(&self, mag: u16) -> f64 {
        // At the infinity encoding this yields the hypothetical next
        // finite value, needed for the overflow midpoint.
        let exponent = i32::from(mag >> self.frac);
        let unit = 1 << self.frac;
        let significand = (mag % unit) + if exponent == 0 { 0 } else { unit };
        f64::from(significand) * 2f64.powi(exponent.max(1) - self.bias - self.frac as i32)
    }

    fn accepts(&self, word: u32, result: u16) -> bool {
        let x = f64::from(f32::from_bits(word)).abs();
        if x.is_nan() {
            return result == self.infinity | (1 << (self.frac - 1));
        }
        let y = result & 0x7fff;
        if u32::from(result >> 15) != word >> 31 || y > self.infinity {
            return false;
        }
        let even = y & 1 == 0;
        let midpoint = |i| (self.value(i) + self.value(i + 1)) * 0.5;
        (y == 0 || x > midpoint(y - 1) || even && x == midpoint(y - 1))
            && (y == self.infinity || x < midpoint(y) || even && x == midpoint(y))
    }

    fn check(&self) -> Result<Coverage> {
        for bits in 0..=u16::MAX {
            let mag = bits & 0x7fff;
            let expected = match mag.cmp(&self.infinity) {
                std::cmp::Ordering::Greater => 0x7fc0_0000,
                std::cmp::Ordering::Equal => {
                    (u32::from(bits >> 15) << 31) | f32::INFINITY.to_bits()
                }
                std::cmp::Ordering::Less => {
                    (u32::from(bits >> 15) << 31) | (self.value(mag) as f32).to_bits()
                }
            };
            ensure!(
                (self.widen)(bits).to_bits() == expected,
                "incorrect widening of {bits:#06x}"
            );
        }
        intervals(self.frac, 1 << 16, self.plan, |word, raw| {
            self.accepts(word, raw)
        })
    }
}

fn intervals(
    frac: u32,
    patterns: u32,
    rule: impl Fn(u32) -> Narrowing,
    accepts: impl Fn(u32, u16) -> bool,
) -> Result<Coverage> {
    let mut intervals = 0;
    let mut covered = 0u64;
    const END: u32 = 1 << 23;
    for prefix in 0..512 {
        let plan = rule(prefix);
        let mut first = 0;
        while first < END {
            // In a Round arm q=floor((lead+fraction)/2^shift)
            // is constant until the next unit. Within that unit the
            // biased shift changes exactly at half (+1 for even q).
            // Split at both boundaries. This proves constancy on
            // [first,end), including the exact tie and any carry.
            let end = match plan {
                Narrowing::Constant(_) => END,
                Narrowing::Special { .. } => {
                    if first == 0 {
                        1
                    } else {
                        END
                    }
                }
                Narrowing::Round { base, lead, shift } => {
                    ensure!((1..=24).contains(&shift) && lead <= END, "bad shift");
                    let unit = 1 << shift;
                    let q = (lead + first) >> shift;
                    ensure!(u32::from(base) + q < u32::from(u16::MAX), "narrow overflow");
                    let split = q * unit + unit / 2 + (1 - (q & 1));
                    let next = if lead + first < split {
                        split
                    } else {
                        (q + 1) * unit
                    };
                    (next - lead).min(END)
                }
            };
            ensure!(end > first, "empty narrowing interval");
            let bits = plan.apply(first);
            // One sign/exponent, with NaNs separated. The exact
            // magnitudes increase and each RNE preimage is convex.
            ensure!(
                bits == plan.apply(end - 1)
                    && accepts(prefix * END + first, bits)
                    && accepts(prefix * END + (end - 1), bits),
                "incorrect rounding at prefix {prefix}, fractions {first}..{end}"
            );
            covered += u64::from(end - first);
            intervals += 1;
            first = end;
        }
    }
    ensure!(covered == 1 << 32, "incomplete binary32 coverage");
    Ok(Coverage {
        fraction_bits: frac,
        widen_patterns: patterns,
        narrow_patterns: covered,
        intervals,
        product_pairs: 0,
        dot16_quarters_bound: None,
    })
}

// Decode the storage codes independently as exact dyadics. For FP4
// even the final positive code is finite. The upper rounding cell of
// the largest number extends through infinity for all three formats.
fn small(format: SmallFloat) -> Result<Coverage> {
    let (frac, bias, sign, max, nan): (u32, i32, u8, u8, u8) = match format {
        SmallFloat::E4M3FN => (3, 7, 128, 126, 127),
        SmallFloat::E5M2 => (2, 15, 128, 123, 126),
        SmallFloat::E2M1FN => (1, 1, 8, 7, 7),
    };
    let value = |m: u8| {
        let exp = i32::from(m >> frac);
        let unit = 1u8 << frac;
        let mantissa = m % unit + if exp > 0 { unit } else { 0 };
        f64::from(mantissa) * 2f64.powi(exp.max(1) - bias - frac as i32)
    };
    for code in 0..=sign | (sign - 1) {
        let m = code & (sign - 1);
        let magnitude = if m <= max {
            value(m) as f32
        } else {
            f32::INFINITY
        };
        let expected = if m > max && !(matches!(format, SmallFloat::E5M2) && m == 124) {
            0x7fc0_0000
        } else if code & sign != 0 {
            (-magnitude).to_bits()
        } else {
            magnitude.to_bits()
        };
        ensure!(
            format.widen(code).to_bits() == expected,
            "incorrect {format:?} widening at {code}"
        );
    }
    let mut coverage = intervals(
        frac,
        u32::from(sign) * 2,
        |p| format.magnitude(p),
        |word, raw| {
            let source = f32::from_bits(word);
            let code = format.narrow(source);
            if source.is_nan() {
                return code == nan;
            }
            let m = code & (sign - 1);
            if (code & sign != 0) != source.is_sign_negative()
                || u16::from(m) != raw.min(u16::from(max))
            {
                return false;
            }
            let x = f64::from(source).abs();
            let even = m & 1 == 0;
            let mid = |k| (value(k) + value(k + 1)) * 0.5;
            (m == 0 || x > mid(m - 1) || even && x == mid(m - 1))
                && (m == max || x < mid(m) || even && x == mid(m))
        },
    )?;
    coverage.product_pairs = super::products::check(format)?;
    if matches!(format, SmallFloat::E2M1FN) {
        coverage.dot16_quarters_bound = Some(super::products::dot_bound()?);
    }
    Ok(coverage)
}

pub(super) fn check(format: Format) -> Result<Coverage> {
    static BF: OnceLock<Coverage> = OnceLock::new();
    static FP: OnceLock<Coverage> = OnceLock::new();
    static E4: OnceLock<Coverage> = OnceLock::new();
    static E5: OnceLock<Coverage> = OnceLock::new();
    static E2: OnceLock<Coverage> = OnceLock::new();
    let cached = |cell: &OnceLock<Coverage>, fmt| {
        if let Some(known) = cell.get() {
            return Ok(known.clone());
        }
        let coverage = small(fmt)?;
        Ok(cell.get_or_init(|| coverage).clone())
    };
    let (cache, spec) = match format {
        Format::F32 | Format::Mask => anyhow::bail!("expected a storage format"),
        Format::E4M3FN => return cached(&E4, SmallFloat::E4M3FN),
        Format::E5M2 => return cached(&E5, SmallFloat::E5M2),
        Format::E2M1FN => return cached(&E2, SmallFloat::E2M1FN),
        Format::BF16 => (
            &BF,
            Spec {
                frac: 7,
                bias: 127,
                infinity: 0x7f80,
                plan: Narrowing::bf16,
                widen: |x| Bf16::from_bits(x).to_f32(),
            },
        ),
        Format::FP16 => (
            &FP,
            Spec {
                frac: 10,
                bias: 15,
                infinity: 0x7c00,
                plan: Narrowing::fp16,
                widen: |x| Fp16::from_bits(x).to_f32(),
            },
        ),
    };
    if let Some(known) = cache.get() {
        return Ok(known.clone());
    }
    let coverage = spec.check()?;
    Ok(cache.get_or_init(|| coverage).clone())
}
