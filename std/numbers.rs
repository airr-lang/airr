//! Scalar operations for std.python.math. Keep AirR's exact i64 to f64 conversion.
pub trait Real: Copy {
    fn float(self) -> f64;
    fn exact(self) -> Result<f64, String>;
    fn rounded(self, round: fn(f64) -> f64) -> Result<i64, String>;
}

impl Real for i64 {
    fn float(self) -> f64 {
        self as f64
    }

    fn exact(self) -> Result<f64, String> {
        crate::exact_f64(self).ok_or_else(|| "inexact conversion to f64".into())
    }

    fn rounded(self, _: fn(f64) -> f64) -> Result<i64, String> {
        Ok(self)
    }
}

impl Real for f64 {
    fn float(self) -> f64 {
        self
    }

    fn exact(self) -> Result<f64, String> {
        Ok(self)
    }

    fn rounded(self, round: fn(f64) -> f64) -> Result<i64, String> {
        let n = round(self);
        if (i64::MIN as f64..-(i64::MIN as f64)).contains(&n) {
            Ok(n as i64)
        } else {
            Err("cannot round to a finite i64".into())
        }
    }
}

pub fn ceil(x: impl Real) -> Result<i64, String> {
    x.rounded(f64::ceil)
}
pub fn floor(x: impl Real) -> Result<i64, String> {
    x.rounded(f64::floor)
}
pub fn isfinite(x: impl Real) -> bool {
    x.float().is_finite()
}
pub fn isinf(x: impl Real) -> bool {
    x.float().is_infinite()
}
pub fn isnan(x: impl Real) -> bool {
    x.float().is_nan()
}

pub fn sqrt(x: impl Real) -> Result<f64, String> {
    let x = x.exact()?;
    if x < 0.0 {
        return Err("sqrt requires x >= 0".into());
    }
    Ok(x.sqrt())
}

pub fn exp(x: impl Real) -> Result<f64, String> {
    let x = x.exact()?;
    let result = x.exp();
    if x.is_finite() && result.is_infinite() {
        return Err("exp overflow".into());
    }
    Ok(result)
}

fn positive(x: impl Real) -> Result<f64, String> {
    let x = x.exact()?;
    if x <= 0.0 {
        return Err("logarithm requires x > 0".into());
    }
    Ok(x)
}

pub fn log(x: impl Real, base: f64) -> Result<f64, String> {
    let x = positive(x)?;
    if base <= 0.0 || base == 1.0 {
        return Err("log requires a positive base other than 1".into());
    }
    Ok(if base == std::f64::consts::E {
        x.ln()
    } else {
        x.log(base)
    })
}
pub fn log2(x: impl Real) -> Result<f64, String> {
    Ok(positive(x)?.log2())
}
pub fn log10(x: impl Real) -> Result<f64, String> {
    Ok(positive(x)?.log10())
}

fn radians(x: impl Real) -> Result<f64, String> {
    let x = x.exact()?;
    if x.is_infinite() {
        return Err("angle cannot be infinite".into());
    }
    Ok(x)
}
pub fn sin(x: impl Real) -> Result<f64, String> {
    Ok(radians(x)?.sin())
}
pub fn cos(x: impl Real) -> Result<f64, String> {
    Ok(radians(x)?.cos())
}
pub fn tan(x: impl Real) -> Result<f64, String> {
    Ok(radians(x)?.tan())
}

pub fn hypot(x: impl Real, y: impl Real) -> Result<f64, String> {
    Ok(x.exact()?.hypot(y.exact()?))
}

pub fn isclose(a: impl Real, b: impl Real, rel_tol: f64, abs_tol: f64) -> Result<bool, String> {
    if rel_tol < 0.0 || abs_tol < 0.0 {
        return Err("tolerances must be non-negative".into());
    }
    let (a, b) = (a.exact()?, b.exact()?);
    if a == b {
        return Ok(true);
    }
    if !a.is_finite() || !b.is_finite() {
        return Ok(false);
    }
    let diff = (a - b).abs();
    Ok(diff <= abs_tol || diff <= rel_tol * a.abs().max(b.abs()))
}
