//! Descriptive statistics for finite, homogeneous AirR vectors.
use crate::numbers::Real;

fn check<T: Real>(data: &[T], sample: bool) -> Result<(), String> {
    if sample && data.len() < 2 {
        return Err("sample requires at least two values".into());
    }
    if data.is_empty() {
        return Err("statistics requires at least one value".into());
    }
    for &x in data {
        if !x.exact()?.is_finite() {
            return Err("statistics requires finite values".into());
        }
    }
    Ok(())
}

// Neumaier summation retains small residuals through cancellation.
fn sum(xs: impl Iterator<Item = f64>) -> f64 {
    let (mut total, mut correction) = (0.0_f64, 0.0);
    for x in xs {
        let t = total + x;
        correction += if total.abs() >= x.abs() {
            (total - t) + x
        } else {
            (x - t) + total
        };
        total = t;
    }
    total + correction
}

pub fn mean<T: Real>(data: &[T]) -> Result<f64, String> {
    check(data, false)?;
    let n = data.len() as f64;
    let total = sum(data.iter().map(|x| x.float()));
    if total.is_finite() {
        return Ok(total / n);
    }
    // A finite mean may still have an overflowing sum.
    let scale = data.iter().map(|x| x.float().abs()).fold(0.0, f64::max);
    Ok((sum(data.iter().map(|x| x.float() / scale)) / n) * scale)
}

pub fn median<T: Real>(data: &[T]) -> Result<f64, String> {
    check(data, false)?;
    let mut xs: Vec<_> = data.iter().map(|x| x.float()).collect();
    let mid = xs.len() / 2;
    let (lower, &mut upper, _) = xs.select_nth_unstable_by(mid, f64::total_cmp);
    Ok(if data.len().is_multiple_of(2) {
        upper.midpoint(lower.iter().copied().fold(f64::NEG_INFINITY, f64::max))
    } else {
        upper
    })
}

fn spread<T: Real>(data: &[T], sample: bool, root: bool) -> Result<f64, String> {
    check(data, sample)?;
    // Center before scaling so nearby values with a large offset stay distinct.
    // Halve first only when even the range would overflow.
    let anchor = data[0].float();
    let factor = if data.iter().any(|x| (x.float() - anchor).is_infinite()) {
        2.0
    } else {
        1.0
    };
    let delta = |x: &T| x.float() / factor - anchor / factor;
    let scale = data.iter().map(|x| delta(x).abs()).fold(0.0, f64::max);
    if scale == 0.0 {
        return Ok(0.0);
    }
    let avg = sum(data.iter().map(|x| delta(x) / scale)) / data.len() as f64;
    let ss = sum(data.iter().map(|x| (delta(x) / scale - avg).powi(2)));
    let variance = ss / (data.len() - usize::from(sample)) as f64;
    let result = if root {
        variance.sqrt() * scale * factor
    } else {
        variance * scale * scale * (factor * factor)
    };
    if result.is_finite() {
        Ok(result)
    } else {
        Err("statistic overflows f64".into())
    }
}

pub fn variance<T: Real>(data: &[T]) -> Result<f64, String> {
    spread(data, true, false)
}
pub fn stdev<T: Real>(data: &[T]) -> Result<f64, String> {
    spread(data, true, true)
}
pub fn pvariance<T: Real>(data: &[T]) -> Result<f64, String> {
    spread(data, false, false)
}
pub fn pstdev<T: Real>(data: &[T]) -> Result<f64, String> {
    spread(data, false, true)
}
