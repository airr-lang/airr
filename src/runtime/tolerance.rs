use super::Frame;
use crate::value::Value;

fn display(n: f64) -> Value {
    Value::F64(n.to_bits())
}

fn within(actual: f64, expected: f64, epsilon: f64, relative: f64) -> bool {
    if actual == expected {
        return true;
    }
    if !actual.is_finite() || !expected.is_finite() {
        return false;
    }
    let high = f128::from(actual.abs().max(expected.abs()));
    let low = f128::from(actual.abs().min(expected.abs()));
    let tail = if actual.is_sign_negative() == expected.is_sign_negative() {
        -low
    } else {
        low
    };
    // Every product of two finite binary64 values is exact and in range in binary128.
    let bound = f128::from(epsilon).max(high * f128::from(relative));
    let difference = high + tail;
    // At a rounded tie, FastTwoSum recovers the sign of the discarded tail.
    difference < bound || (difference == bound && tail <= difference - high)
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_check_close"))]
pub(super) extern "C" fn check_close(
    frame: &mut Frame<'_>,
    actual: f64,
    expected: f64,
    epsilon: f64,
    relative: f64,
) -> u64 {
    for (name, value) in [("epsilon", epsilon), ("max_relative", relative)] {
        if !value.is_finite() || value < 0.0 {
            frame.detail = Some(format!(
                "{name} must be finite and nonnegative, received {}",
                display(value)
            ));
            return 0;
        }
    }
    if within(actual, expected, epsilon, relative) {
        return 1;
    }
    frame.detail = Some(format!(
        "expected {}, actual {}, epsilon {}, max_relative {}",
        display(expected),
        display(actual),
        display(epsilon),
        display(relative)
    ));
    0
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_check_ulps"))]
pub(super) extern "C" fn check_ulps(
    frame: &mut Frame<'_>,
    actual: f64,
    expected: f64,
    max_ulps: i64,
) -> u64 {
    if max_ulps < 0 {
        frame.detail = Some(format!("max_ulps must be nonnegative, received {max_ulps}"));
        return 0;
    }
    if actual == expected {
        return 1;
    }
    let distance = if actual.is_finite() && expected.is_finite() {
        // Signed magnitudes give both zeros rank zero and adjacent finite values adjacent ranks.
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
            return 1;
        }
        distance.to_string()
    } else {
        "undefined".into()
    };
    frame.detail = Some(format!(
        "expected {}, actual {}, ULP distance {distance}, max_ulps {max_ulps}",
        display(expected),
        display(actual)
    ));
    0
}
