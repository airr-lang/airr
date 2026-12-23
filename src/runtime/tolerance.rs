use super::Frame;
use crate::host_std::tolerance;

fn record(frame: &mut Frame<'_>, result: Result<(), String>) -> u64 {
    match result {
        Ok(()) => 1,
        Err(detail) => {
            frame.detail = Some(detail);
            0
        }
    }
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_check_close"))]
pub(super) extern "C" fn check_close(
    frame: &mut Frame<'_>,
    actual: f64,
    expected: f64,
    epsilon: f64,
    relative: f64,
) -> u64 {
    record(
        frame,
        tolerance::check_close(actual, expected, epsilon, relative),
    )
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_check_ulps"))]
pub(super) extern "C" fn check_ulps(
    frame: &mut Frame<'_>,
    actual: f64,
    expected: f64,
    max_ulps: i64,
) -> u64 {
    record(frame, tolerance::check_ulps(actual, expected, max_ulps))
}
