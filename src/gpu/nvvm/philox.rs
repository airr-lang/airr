//! Philox4x32-10 over the complete sample and element bit patterns. Use
//! widening products for both halves, with wraparound i32 key increments.
use airr_native::host_std::tensor::rng::{INCREMENTS, MULTIPLIERS, ROUNDS};
use std::fmt::Write;

pub(super) fn bits(text: &mut String, dest: &str, inputs: [String; 3]) {
    let mut serial = 0;
    let mut emit = |op: String| {
        let id = format!("{dest}_rng{serial}");
        serial += 1;
        writeln!(text, "    {id} = llvm.{op}").unwrap();
        id
    };
    let shift = emit("mlir.constant(32 : i64) : i64".into());
    let [m0, m1] = MULTIPLIERS.map(|m| emit(format!("mlir.constant({m} : i64) : i64")));
    let [w0, w1] = INCREMENTS.map(|w| emit(format!("mlir.constant({} : i32) : i32", w as i32)));
    let [[mut k0, mut k1], [mut x, mut y], [mut z, mut w]] = inputs.map(|v| {
        let upper = emit(format!("lshr {v}, {shift} : i64"));
        [
            emit(format!("trunc {v} : i64 to i32")),
            emit(format!("trunc {upper} : i64 to i32")),
        ]
    });
    for round in 0..ROUNDS {
        let mut mix = |word: &str, m: &str, other: &str, key: &str| {
            let wide = emit(format!("zext {word} : i32 to i64"));
            let product = emit(format!("mul {wide}, {m} : i64"));
            let high = emit(format!("lshr {product}, {shift} : i64"));
            let top = emit(format!("trunc {high} : i64 to i32"));
            let partial = emit(format!("xor {top}, {other} : i32"));
            let next = emit(format!("xor {partial}, {key} : i32"));
            (next, emit(format!("trunc {product} : i64 to i32")))
        };
        let left = mix(&z, &m1, &y, &k0);
        let right = mix(&x, &m0, &w, &k1);
        (x, y) = left;
        (z, w) = right;
        if round + 1 < ROUNDS {
            k0 = emit(format!("add {k0}, {w0} : i32"));
            k1 = emit(format!("add {k1}, {w1} : i32"));
        }
    }
    writeln!(text, "    {dest} = llvm.zext {x} : i32 to i64").unwrap();
}
