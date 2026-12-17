//! CPU reference for explicit binary32 conversions. Keep the 16-bit payload
//! on raw copies. Numeric conversions canonicalize NaNs to positive quiet NaN.
use super::{Element, Error, MATMUL, Tensor, sealed};
use std::{cmp::Ordering, fmt};

/// Two-byte storage with round-to-nearest, ties-to-even narrowing.
pub trait Float16: Element {
    fn from_f32_rne(value: f32) -> Self;
    fn to_f32(self) -> f32;
}

pub(super) fn explicit_conversion() -> Error {
    Error::Backend("16-bit storage requires explicit widening or FP32 accumulation".into())
}

macro_rules! storage {
    ($name:ident, $dtype:literal) => {
        #[derive(Clone, Copy, Default)]
        #[repr(transparent)]
        pub struct $name(u16);

        impl $name {
            pub const fn from_bits(bits: u16) -> Self {
                Self(bits)
            }
            pub const fn to_bits(self) -> u16 {
                self.0
            }
        }
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.to_f32().fmt(f)
            }
        }
        impl PartialEq for $name {
            fn eq(&self, other: &Self) -> bool {
                self.to_f32() == other.to_f32()
            }
        }
        impl PartialOrd for $name {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                self.to_f32().partial_cmp(&other.to_f32())
            }
        }
        impl sealed::Scalar for $name {}
        impl Element for $name {
            const DTYPE: &'static str = $dtype;
            const DIFFERENTIABLE: bool = false;
            const STORAGE_ONLY: bool = true;
            fn add(self, _: Self) -> Result<Self, Error> {
                Err(explicit_conversion())
            }
            fn subtract_scalar(self, _: i64) -> Result<Self, Error> {
                Err(explicit_conversion())
            }
            fn product(self, _: Self) -> Result<Self, Error> {
                Err(explicit_conversion())
            }
        }
    };
}
storage!(Bf16, "BF16");
storage!(Fp16, "FP16");

// The sign and exponent select a single rule for the entire 23-bit
// fraction interval. The GPU proof checker inspects these same rules.
#[derive(Clone, Copy)]
pub enum Narrowing {
    Constant(u16),
    Special { infinity: u16, nan: u16 },
    Round { base: u16, lead: u32, shift: u32 },
}

impl Narrowing {
    pub fn bf16(prefix: u32) -> Self {
        let base = (prefix << 7) as u16;
        if prefix & 255 == 255 {
            Self::Special {
                infinity: base,
                nan: 0x7fc0,
            }
        } else {
            Self::Round {
                base,
                lead: 0,
                shift: 16,
            }
        }
    }

    pub fn fp16(prefix: u32) -> Self {
        let sign = (prefix << 7) as u16 & 0x8000;
        match (prefix & 255) as i32 - 112 {
            ..=-11 => Self::Constant(sign),
            exp @ -10..=0 => Self::Round {
                base: sign,
                lead: 0x80_0000,
                shift: (14 - exp) as u32,
            },
            exp @ 1..=30 => Self::Round {
                base: sign | ((exp as u16) << 10),
                lead: 0,
                shift: 13,
            },
            143 => Self::Special {
                infinity: sign | 0x7c00,
                nan: 0x7e00,
            },
            _ => Self::Constant(sign | 0x7c00),
        }
    }

    pub fn apply(self, fraction: u32) -> u16 {
        match self {
            Self::Constant(bits) => bits,
            Self::Special { infinity, nan } => {
                if fraction == 0 {
                    infinity
                } else {
                    nan
                }
            }
            Self::Round { base, lead, shift } => {
                let n = lead + fraction;
                let odd = (n >> shift) & 1;
                base + ((n + ((1 << (shift - 1)) - 1) + odd) >> shift) as u16
            }
        }
    }
}

/// Scalar reference for the finite-saturating CUDA Tile conversion rules.
/// The public tensor storage types remain unchanged.
#[derive(Clone, Copy, Debug)]
pub enum SmallFloat {
    E4M3FN,
    E5M2,
    E2M1FN,
}

impl SmallFloat {
    // Fraction width, exponent bias, sign bit, largest finite magnitude,
    // and the canonical result for NaN (positive maximum for FP4).
    fn layout(self) -> (u32, i32, u16, u16, u16) {
        match self {
            Self::E4M3FN => (3, 7, 128, 126, 127),
            Self::E5M2 => (2, 15, 128, 123, 126),
            Self::E2M1FN => (1, 1, 8, 7, 7),
        }
    }

    /// Round the unsigned significand before saturation. Keeping this
    /// separate makes every interval boundary visible to the proof checker.
    pub fn magnitude(self, prefix: u32) -> Narrowing {
        let (frac, bias, _, limit, nan) = self.layout();
        let exponent = prefix & 255;
        if exponent == 255 {
            return Narrowing::Special {
                infinity: limit,
                nan,
            };
        }
        let exp = exponent as i32 - 127 + bias;
        if exp < -(frac as i32) {
            Narrowing::Constant(0)
        } else if exp <= 0 {
            Narrowing::Round {
                base: 0,
                lead: 1 << 23,
                shift: 24 - frac + (-exp) as u32,
            }
        } else if exp > i32::from(limit >> frac) {
            Narrowing::Constant(limit)
        } else {
            Narrowing::Round {
                base: (exp as u16) << frac,
                lead: 0,
                shift: 23 - frac,
            }
        }
    }

    pub fn narrow(self, value: f32) -> u8 {
        let (_, _, sign, limit, nan) = self.layout();
        let word = value.to_bits();
        if word & 0x7fff_ffff > 0x7f80_0000 {
            return nan as u8;
        }
        let mag = self.magnitude(word >> 23).apply(word & 0x7f_ffff);
        (mag.min(limit) | if word >> 31 == 0 { 0 } else { sign }) as u8
    }

    pub fn widen(self, bits: u8) -> f32 {
        let (frac, bias, sign, limit, _) = self.layout();
        let bits = u16::from(bits);
        let mag = bits & (sign - 1);
        let negative = if bits & sign != 0 { 1 << 31 } else { 0 };
        if mag > limit {
            if matches!(self, Self::E5M2) && mag == 124 {
                return f32::from_bits(negative | 0x7f80_0000);
            }
            return f32::from_bits(0x7fc0_0000);
        }
        let exp = mag >> frac;
        let mantissa = u32::from(mag) & ((1 << frac) - 1);
        let raw = if exp == 0 {
            (mantissa as f32 * 2f32.powi(1 - bias - frac as i32)).to_bits()
        } else {
            (((i32::from(exp) + 127 - bias) as u32) << 23) | (mantissa << (23 - frac))
        };
        f32::from_bits(negative | raw)
    }
}

impl Float16 for Bf16 {
    fn from_f32_rne(value: f32) -> Self {
        let bits = value.to_bits();
        Self(Narrowing::bf16(bits >> 23).apply(bits & 0x7f_ffff))
    }

    fn to_f32(self) -> f32 {
        if self.0 & 0x7fff > 0x7f80 {
            f32::from_bits(0x7fc0_0000)
        } else {
            f32::from_bits(u32::from(self.0) << 16)
        }
    }
}

impl Float16 for Fp16 {
    fn from_f32_rne(value: f32) -> Self {
        let bits = value.to_bits();
        Self(Narrowing::fp16(bits >> 23).apply(bits & 0x7f_ffff))
    }

    fn to_f32(self) -> f32 {
        let sign = u32::from(self.0 & 0x8000) << 16;
        let exp = u32::from(self.0 >> 10) & 31;
        let fraction = u32::from(self.0 & 0x3ff);
        let magnitude = match (exp, fraction) {
            (0, 0) => 0,
            (0, f) => {
                // f * 2^-24, with the highest one implicit in binary32.
                let top = 31 - f.leading_zeros();
                ((103 + top) << 23) | ((f ^ (1 << top)) << (23 - top))
            }
            (31, 0) => 0x7f80_0000,
            (31, _) => return f32::from_bits(0x7fc0_0000),
            _ => ((exp + 112) << 23) | (fraction << 13),
        };
        f32::from_bits(sign | magnitude)
    }
}

impl Tensor<f32> {
    pub fn round_to<T: Float16>(&self) -> Result<Tensor<T>, Error> {
        Tensor::from_slice(self.host_slice()?, self.shape(), |x| Ok(T::from_f32_rne(x)))
    }
}

impl<T: Float16> Tensor<T> {
    pub fn widen(&self) -> Result<Tensor<f32>, Error> {
        Tensor::from_slice(self.host_slice()?, self.shape(), |x| Ok(x.to_f32()))
    }

    /// Strict CPU reference. Multiply and accumulate in f32 in increasing
    /// contraction order. The caller chooses when to narrow the result.
    pub fn matmul_f32(&self, rhs: &Self) -> Result<Tensor<f32>, Error> {
        MATMUL.execute(&[&self.widen()?, &rhs.widen()?])
    }
}
