//! Philox4x32-10 with the same logical (row, column) counter as rng::bits.
//! Unflagged i64 products keep all 64 bits of a u32 by u32 product.
//! Shift right logically, then mask each key addition to 32 bits.
use crate::tensor::rng::{INCREMENTS, MULTIPLIERS, ROUNDS};
use std::fmt::Write;

pub(super) fn keep(ir: &mut String, id: usize, [h, w]: [usize; 2], threshold: usize) {
    let p = format!("draw{id}");
    let int = format!("tile<{h}x{w}xi64>");
    let mask = format!("tile<{h}x{w}xi1>");
    for (name, value) in [
        ("mask", u32::MAX),
        ("shift", 32),
        ("mul0", MULTIPLIERS[0]),
        ("mul1", MULTIPLIERS[1]),
        ("inc0", INCREMENTS[0]),
        ("inc1", INCREMENTS[1]),
    ] {
        writeln!(ir, "    %{p}_{name} = constant <i64: {value}> : {int}").unwrap();
    }
    for (axis, coord, n, shape) in [(0, "x", h, format!("{h}x1")), (1, "y", w, format!("1x{w}"))] {
        let v = format!("{p}_{axis}");
        super::coordinate(ir, &v, coord, n);
        writeln!(
            ir,
            "    %{v}axis = reshape %{v}idx : tile<{n}xi64> -> tile<{shape}xi64>
    %{v} = broadcast %{v}axis : tile<{shape}xi64> -> {int}"
        )
        .unwrap();
    }
    writeln!(
        ir,
        "    %{p}_key1 = reshape %rng_key : tile<i64> -> tile<1x1xi64>
    %{p}_key = broadcast %{p}_key1 : tile<1x1xi64> -> {int}
    %{p}_k0_0 = andi %{p}_key, %{p}_mask : {int}
    %{p}_k1_0 = shri %{p}_key, %{p}_shift unsigned : {int}
    %{p}_a0 = andi %{p}_0, %{p}_mask : {int}
    %{p}_b0 = shri %{p}_0, %{p}_shift unsigned : {int}
    %{p}_c0 = andi %{p}_1, %{p}_mask : {int}
    %{p}_d0 = shri %{p}_1, %{p}_shift unsigned : {int}"
    )
    .unwrap();
    for r in 0..ROUNDS {
        let next = r + 1;
        writeln!(
            ir,
            "    %{p}_x{r} = muli %{p}_a{r}, %{p}_mul0 : {int}
    %{p}_y{r} = muli %{p}_c{r}, %{p}_mul1 : {int}
    %{p}_xh{r} = shri %{p}_x{r}, %{p}_shift unsigned : {int}
    %{p}_yh{r} = shri %{p}_y{r}, %{p}_shift unsigned : {int}
    %{p}_yb{r} = xori %{p}_yh{r}, %{p}_b{r} : {int}
    %{p}_xd{r} = xori %{p}_xh{r}, %{p}_d{r} : {int}
    %{p}_a{next} = xori %{p}_yb{r}, %{p}_k0_{r} : {int}
    %{p}_b{next} = andi %{p}_y{r}, %{p}_mask : {int}
    %{p}_c{next} = xori %{p}_xd{r}, %{p}_k1_{r} : {int}
    %{p}_d{next} = andi %{p}_x{r}, %{p}_mask : {int}"
        )
        .unwrap();
        if next < ROUNDS {
            for k in 0..2 {
                writeln!(
                    ir,
                    "    %{p}_add{k}_{r} = addi %{p}_k{k}_{r}, %{p}_inc{k} : {int}
    %{p}_k{k}_{next} = andi %{p}_add{k}_{r}, %{p}_mask : {int}"
                )
                .unwrap();
            }
        }
    }
    writeln!(
        ir,
        "    %{p}_threshold = constant <i64: {threshold}> : {int}
    %v{id} = cmpi less_than %{p}_a{ROUNDS}, %{p}_threshold, signed : {int} -> {mask}"
    )
    .unwrap();
}
