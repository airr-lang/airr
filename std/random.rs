//! Each generator stores its own fastrand seed. Preserve the bit pattern across
//! the AirR i64 boundary, including the high bit for negative seeds.
use fastrand::Rng;
use std::collections::HashMap;

fn draw<T>(state: &mut i64, f: impl FnOnce(&mut Rng) -> T) -> T {
    let mut rng = Rng::with_seed(*state as u64);
    let result = f(&mut rng);
    *state = rng.get_seed() as i64;
    result
}

pub fn random(state: &mut i64) -> f64 {
    draw(state, Rng::f64)
}

pub fn uniform(state: &mut i64, a: f64, b: f64) -> f64 {
    let t = random(state);
    // Opposite signs can overflow b - a even when both endpoints are finite.
    if a.is_sign_negative() == b.is_sign_negative() {
        a + t * (b - a)
    } else {
        (1.0 - t) * a + t * b
    }
}

pub fn randrange(state: &mut i64, start: i64, stop: i64, step: i64) -> Result<i64, String> {
    if step == 0 {
        return Err("randrange step cannot be zero".into());
    }
    let distance = i128::from(stop) - i128::from(start);
    if distance == 0 || (distance > 0) != (step > 0) {
        return Err("empty range for randrange".into());
    }
    // A half-open i64 range has at most u64::MAX members.
    let count = (distance.abs() as u64).div_ceil(step.unsigned_abs());
    let index = draw(state, |rng| rng.u64(..count));
    Ok((i128::from(start) + i128::from(step) * i128::from(index)) as i64)
}

pub fn randint(state: &mut i64, a: i64, b: i64) -> Result<i64, String> {
    if b < a {
        return Err("empty range for randint".into());
    }
    Ok(draw(state, |rng| rng.i64(a..=b)))
}

pub fn choice<T: Clone>(state: &mut i64, seq: &[T]) -> Result<T, String> {
    if seq.is_empty() {
        return Err("cannot choose from an empty vector".into());
    }
    Ok(seq[draw(state, |rng| rng.usize(..seq.len()))].clone())
}

pub fn sample<T: Clone>(state: &mut i64, population: &[T], k: i64) -> Result<Vec<T>, String> {
    let n = population.len();
    if k < 0 || k as usize > n {
        return Err("sample size must be between 0 and the population size".into());
    }
    let k = k as usize;
    draw(state, |rng| {
        // Partial Fisher-Yates. Store only displaced indices when the sample
        // is small, so taking a few rows does not copy the whole population.
        let mut moved = HashMap::new();
        let mut result = Vec::with_capacity(k);
        for last in (n - k..n).rev() {
            let at = rng.usize(..=last);
            let chosen = moved.remove(&at).unwrap_or(at);
            if at != last {
                let replacement = moved.remove(&last).unwrap_or(last);
                moved.insert(at, replacement);
            }
            result.push(population[chosen].clone());
        }
        Ok(result)
    })
}

pub fn shuffle<T>(state: &mut i64, xs: &mut [T]) {
    draw(state, |rng| rng.shuffle(xs));
}
