#[cfg(unix)]
use rustix::time::{ClockId, clock_gettime};
use std::time::Duration;

#[cfg(unix)]
fn nanos(clock: ClockId) -> i64 {
    let now = clock_gettime(clock);
    now.tv_sec * 1_000_000_000 + now.tv_nsec
}

#[cfg(windows)]
pub fn time_ns() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or_else(
            |e| -(e.duration().as_nanos() as i64),
            |d| d.as_nanos() as i64,
        )
}

#[cfg(windows)]
pub fn perf_counter_ns() -> i64 {
    use std::{sync::LazyLock, time::Instant};
    static START: LazyLock<Instant> = LazyLock::new(Instant::now);
    START.elapsed().as_nanos() as i64
}

#[cfg(unix)]
pub fn time_ns() -> i64 {
    nanos(ClockId::Realtime)
}
#[cfg(unix)]
pub fn perf_counter_ns() -> i64 {
    nanos(ClockId::Monotonic)
}

pub fn sleep(seconds: f64) -> Result<(), String> {
    let duration = Duration::try_from_secs_f64(seconds).map_err(|e| e.to_string())?;
    if std::time::Instant::now().checked_add(duration).is_none() {
        return Err("sleep duration out of range".into());
    }
    std::thread::sleep(duration);
    Ok(())
}
