//! Floating-point assertions shared by generated Rust and the interpreter.
use crate::numbers::Real;

fn within(actual: f64, expected: f64, epsilon: f64, relative: f64) -> bool {
    if actual == expected {
        return true;
    }
    if !actual.is_finite() || !expected.is_finite() {
        return false;
    }

    // The exact distance is high + tail. At a rounded tie FastTwoSum
    // recovers the sign of the discarded part, even for 1e308 - (-1).
    let high = actual.abs().max(expected.abs());
    let low = actual.abs().min(expected.abs());
    let tail = if actual.is_sign_negative() == expected.is_sign_negative() {
        -low
    } else {
        low
    };
    let difference = high + tail;
    if difference < epsilon || (difference == epsilon && tail <= difference - high) {
        return true;
    }
    if relative == 0.0 {
        return false;
    }
    if relative >= 2.0 {
        return true;
    }

    // Compare high * relative with high + tail using a single rounding.
    // Scale tiny operands by an exact power of two so a nonzero residual
    // of two nearly equal terms cannot underflow to signed zero.
    let scale = if high < 1.0 {
        f64::from_bits((1023 + 512) << 52)
    } else {
        1.0
    };
    let (high, tail) = (high * scale, tail * scale);
    if relative >= 0.5 {
        // relative - 1 is exact throughout [0.5, 2].
        high.mul_add(relative - 1.0, -tail) >= 0.0
    } else {
        // Only nearby same-sign inputs can pass. Their subtraction is exact.
        -tail >= high * 0.5 && high.mul_add(relative, -(high + tail)) >= 0.0
    }
}

pub fn check_close(
    actual: f64,
    expected: f64,
    epsilon: f64,
    max_relative: f64,
) -> Result<(), String> {
    for (name, value) in [("epsilon", epsilon), ("max_relative", max_relative)] {
        if !value.is_finite() || value < 0.0 {
            return Err(format!(
                "{name} must be finite and nonnegative, received {value:?}"
            ));
        }
    }
    if within(actual, expected, epsilon, max_relative) {
        return Ok(());
    }
    Err(format!(
        "expected {expected:?}, actual {actual:?}, epsilon {epsilon:?}, max_relative {max_relative:?}"
    ))
}

pub fn check_ulps(actual: f64, expected: f64, max_ulps: i64) -> Result<(), String> {
    if max_ulps < 0 {
        return Err(format!("max_ulps must be nonnegative, received {max_ulps}"));
    }
    if actual == expected {
        return Ok(());
    }
    let distance = if actual.is_finite() && expected.is_finite() {
        // Both zeros have rank zero. Adjacent finite numbers have adjacent ranks.
        let rank = |n: f64| {
            let magnitude = n.abs().to_bits() as i64;
            if n.is_sign_negative() {
                -magnitude
            } else {
                magnitude
            }
        };
        let distance = rank(actual).abs_diff(rank(expected));
        if distance <= max_ulps as u64 {
            return Ok(());
        }
        distance.to_string()
    } else {
        "undefined".into()
    };
    Err(format!(
        "expected {expected:?}, actual {actual:?}, ULP distance {distance}, max_ulps {max_ulps}"
    ))
}

// Promote only after Rust has evaluated every argument, including any
// later print or writeback. The ULP limit stays an integer.
fn promote(value: impl Real, site: &str) -> Result<f64, String> {
    value.exact().map_err(|_| {
        format!("PrecisionLossError  {site}  i64 cannot be represented exactly as f64")
    })
}

pub fn assert_close(
    actual: impl Real,
    expected: impl Real,
    max_relative: impl Real,
    epsilon: impl Real,
    site: &str,
) -> Result<(), String> {
    let actual = promote(actual, site)?;
    let expected = promote(expected, site)?;
    let relative = promote(max_relative, site)?;
    let epsilon = promote(epsilon, site)?;
    check_close(actual, expected, epsilon, relative)
        .map_err(|detail| format!("AssertionError  {site}  {detail}"))
}

pub fn assert_ulps(
    actual: impl Real,
    expected: impl Real,
    max_ulps: i64,
    site: &str,
) -> Result<(), String> {
    check_ulps(promote(actual, site)?, promote(expected, site)?, max_ulps)
        .map_err(|detail| format!("AssertionError  {site}  {detail}"))
}
