//! A sample key keeps the bits at its declared precision, including the
//! sign of zero. NaN denotes one class of values, independent of payload.
use super::{Diagnostic, Kind, Samples, Ty, error, spelling};
use crate::value::Value;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Float {
    F32(u32),
    F64(u64),
}

impl Samples<'_, '_> {
    pub(super) fn float(&mut self, ty: &'static Ty) -> Result<Float, Diagnostic> {
        let name = spelling(ty);
        let at = self.tokens.first().map_or(self.at, |t| t.pos);
        let invalid = || error(at, format!("expected a {name} sample literal"));
        let negative = self.eat("-");
        if self.tokens.first().is_some_and(|t| t.kind == Kind::Number) {
            let (text, _) = self.literal_text()?;
            let digits = text.strip_suffix(name).unwrap_or(text).replace('_', "");
            // Parse directly at the requested width to avoid double rounding.
            return match Value::typed_number(ty, &digits, negative) {
                Some(Value::F32(bits)) if f32::from_bits(bits).is_finite() => Ok(Float::F32(bits)),
                Some(Value::F64(bits)) if f64::from_bits(bits).is_finite() => Ok(Float::F64(bits)),
                Some(_) => Err(error(at, format!("{name} sample literal out of range"))),
                None => Err(invalid()),
            };
        }
        let wide = *ty == Ty::F64;
        let value = if self.eat(name) {
            self.need("::")?;
            let max = if wide { f64::MAX } else { f64::from(f32::MAX) };
            if self.eat("NAN") {
                f64::NAN
            } else if self.eat("INFINITY") {
                f64::INFINITY
            } else if self.eat("NEG_INFINITY") {
                f64::NEG_INFINITY
            } else if self.eat("MAX") {
                max
            } else if self.eat("MIN") {
                -max
            } else {
                return Err(invalid());
            }
        } else if self.eat("NaN") {
            f64::NAN
        } else if self.eat("Inf") || self.diagnostic && self.eat("inf") {
            f64::INFINITY
        } else {
            return Err(invalid());
        };
        let value = if negative && !value.is_nan() {
            -value
        } else {
            value
        };
        Ok(if wide {
            Float::F64(value.to_bits())
        } else {
            Float::F32((value as f32).to_bits())
        })
    }
}

#[cfg(feature = "compiler")]
impl Float {
    fn value(self) -> f64 {
        match self {
            Self::F32(bits) => f64::from(f32::from_bits(bits)),
            Self::F64(bits) => f64::from_bits(bits),
        }
    }

    pub(super) fn json(self) -> serde_json::Value {
        // JSON has no non-finite numbers. Keep null reserved for unit.
        match self.value() {
            f64::INFINITY => "Inf".into(),
            f64::NEG_INFINITY => "-Inf".into(),
            n if n.is_nan() => "NaN".into(),
            n => n.into(),
        }
    }

    pub(super) fn code(self) -> String {
        let ty = match self {
            Self::F32(_) => "f32",
            Self::F64(_) => "f64",
        };
        match self.value() {
            f64::INFINITY => format!("{ty}::INFINITY"),
            f64::NEG_INFINITY => format!("{ty}::NEG_INFINITY"),
            n if n.is_nan() => format!("{ty}::NAN"),
            _ => match self {
                Self::F32(bits) => format!("{:?}f32", f32::from_bits(bits)),
                Self::F64(bits) => format!("{:?}f64", f64::from_bits(bits)),
            },
        }
    }

    pub(super) fn needs_pattern(self) -> bool {
        let value = self.value();
        value == 0.0 || value.is_nan()
    }

    pub(super) fn compare(self, place: &str) -> String {
        let value = self.value();
        if value.is_nan() {
            return format!("{place} != {place}");
        }
        if value == 0.0 {
            // Widening f32 preserves the zero sign, which == ignores.
            return format!(
                "std::cmp::FloatOrder::total_cmp({place} as f64, {value:?}) == std::cmp::Ordering::Equal"
            );
        }
        format!("{place} == {}", self.code())
    }
}
