//! Counter-based training randomness. A key and two logical coordinates
//! determine the result. Physical workers and launch order never enter it.
//! These draws are intended for simulation, not for cryptographic use.

/// Philox4x32-10 multipliers and Weyl increments, shared with NVVM lowering.
pub const MULTIPLIERS: [u32; 2] = [0xd2511f53, 0xcd9e8d57];
pub const INCREMENTS: [u32; 2] = [0x9e3779b9, 0xbb67ae85];
pub const ROUNDS: usize = 10;
pub const REPLAY_VERSION: &str = "airr.philox4x32-10.v1";

fn permute(key: i64, left: i64, right: i64) -> [u32; 4] {
    let split = |n: i64| [n as u32, (n as u64 >> 32) as u32];
    let [mut k0, mut k1] = split(key);
    let [x, y] = split(left);
    let [z, w] = split(right);
    let mut counter = [x, y, z, w];
    for _ in 0..ROUNDS {
        let [a, b, c, d] = counter;
        let lo = u64::from(a) * u64::from(MULTIPLIERS[0]);
        let hi = u64::from(c) * u64::from(MULTIPLIERS[1]);
        counter = [
            (hi >> 32) as u32 ^ b ^ k0,
            hi as u32,
            (lo >> 32) as u32 ^ d ^ k1,
            lo as u32,
        ];
        k0 = k0.wrapping_add(INCREMENTS[0]);
        k1 = k1.wrapping_add(INCREMENTS[1]);
    }
    counter
}

fn derive(key: i64, left: i64, right: i64) -> i64 {
    let [lo, hi, ..] = permute(key, left, right);
    (u64::from(lo) | (u64::from(hi) << 32)) as i64
}

/// Derive once on the host. A replay uses the same invocation number, even
/// when only part of the batch is recomputed. The final tag versions this map.
pub fn key(seed: i64, purpose: i64, step: i64, invocation: i64) -> i64 {
    derive(derive(seed, purpose, step), invocation, 1)
}

/// Lane 0 as a nonnegative i64. A keep threshold in 0..=2^32 can be
/// compared exactly, without host/device floating point differences.
pub fn bits(key: i64, sample: i64, element: i64) -> i64 {
    i64::from(permute(key, sample, element)[0])
}
