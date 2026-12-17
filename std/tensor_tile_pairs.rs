//! Emit one reshape and two extracts per tree level, independent of the
//! number of pairs. Split the reduction axis into [width / 2, 2] so adjacent
//! lanes remain adjacent even on axis zero of a row-major matrix.
use super::{Error, TileFold, TileReduction};
use std::fmt::Write;

pub(super) fn emit(
    ir: &mut String,
    plan: TileReduction,
    src: usize,
    prefix: &str,
    dest: &str,
    dynamic: bool,
) -> Result<(), Error> {
    let axis = plan.axis;
    let shape = |n| {
        let mut dims = plan.shape;
        dims[axis] = n;
        format!("{}x{}", dims[0], dims[1])
    };
    let mut current = format!("%v{src}");
    let other = plan.width;
    let mean = plan.op == TileFold::Mean;
    writeln!(
        ir,
        "    %{prefix}zero = constant <i32: 0> : tile<i32>
    %{prefix}one = constant <i32: 1> : tile<i32>"
    )
    .unwrap();
    if dynamic {
        let (dim, base) = [("rows", "rbase"), ("cols", "cbase")][axis];
        writeln!(
            ir,
            "    %{prefix}neg = constant <i64: -1> : tile<i64>
    %{prefix}offset = muli %{base}, %{prefix}neg : tile<i64>
    %{prefix}remaining = addi %{dim}, %{prefix}offset : tile<i64>
    %{prefix}length = reshape %{prefix}remaining : tile<i64> -> tile<1xi64>"
        )
        .unwrap();
    }
    for level in plan.pair_levels()? {
        let half = level.width / 2;
        let p = format!("{prefix}l{half}_");
        let before = shape(level.width);
        let after = shape(half);
        let split = |k| {
            if axis == 0 {
                format!("{half}x{k}x{other}")
            } else {
                format!("{other}x{half}x{k}")
            }
        };
        let pair = split(2);
        let unit = split(1);
        let ty = format!("tile<{after}xf32>");
        writeln!(
            ir,
            "    %{p}pair = reshape {current} : tile<{before}xf32> -> tile<{pair}xf32>"
        )
        .unwrap();
        for (arm, index) in [("left", "zero"), ("right", "one")] {
            let mut ids = ["zero"; 3];
            ids[axis + 1] = index;
            let [a, b, c] = ids;
            writeln!(ir,"    %{p}{arm}3 = extract %{p}pair[%{prefix}{a}, %{prefix}{b}, %{prefix}{c}] : tile<{pair}xf32> -> tile<{unit}xf32>
    %{p}{arm} = reshape %{p}{arm}3 : tile<{unit}xf32> -> {ty}").unwrap();
        }
        current = if half == 1 && !mean {
            dest.to_owned()
        } else {
            format!("%{p}result")
        };
        let sum = if dynamic || level.odd {
            format!("%{p}fold")
        } else {
            current.clone()
        };
        let op = if plan.op == TileFold::Max {
            "maxf"
        } else {
            "addf"
        };
        let mode = if plan.op == TileFold::Max {
            "propagate_nan"
        } else {
            "rounding<nearest_even>"
        };
        writeln!(ir, "    {sum} = {op} %{p}left, %{p}right {mode} : {ty}").unwrap();
        if dynamic || level.odd {
            let pairs = level.pairs;
            let lane = if axis == 0 {
                format!("{half}x1")
            } else {
                format!("1x{half}")
            };
            let int = format!("tile<{half}xi64>");
            writeln!(ir, "    %{p}lane = iota : {int}").unwrap();
            let index = if dynamic {
                // A right subtree participates iff its first element exists.
                let stride = plan.chunk / half;
                let mid = stride / 2;
                writeln!(
                    ir,
                    "    %{p}stride = constant <i64: {stride}> : {int}
    %{p}start = muli %{p}lane, %{p}stride : {int}
    %{p}mid = constant <i64: {mid}> : {int}
    %{p}right_start = addi %{p}start, %{p}mid : {int}
    %{p}count = broadcast %{prefix}length : tile<1xi64> -> {int}"
                )
                .unwrap();
                "right_start"
            } else {
                writeln!(ir, "    %{p}count = constant <i64: {pairs}> : {int}").unwrap();
                "lane"
            };
            writeln!(
                ir,
                "    %{p}both = cmpi less_than %{p}{index}, %{p}count, signed : {int} -> tile<{half}xi1>
    %{p}axis = reshape %{p}both : tile<{half}xi1> -> tile<{lane}xi1>
    %{p}mask = broadcast %{p}axis : tile<{lane}xi1> -> tile<{after}xi1>
    {current} = select %{p}mask, {sum}, %{p}left : tile<{after}xi1>, {ty}"
            )
            .unwrap();
        }
    }
    if mean {
        let count = plan.shape[axis];
        let ty = format!("tile<{}xf32>", shape(1));
        if dynamic {
            writeln!(ir,"    %{prefix}capacity = constant <i64: {count}> : tile<i64>
    %{prefix}partial = cmpi less_than %{prefix}remaining, %{prefix}capacity, signed : tile<i64> -> tile<i1>
    %{prefix}live = select %{prefix}partial, %{prefix}remaining, %{prefix}capacity : tile<i1>, tile<i64>
    %{prefix}float = itof %{prefix}live signed rounding<nearest_even> : tile<i64> -> tile<f32>
    %{prefix}scalar = reshape %{prefix}float : tile<f32> -> tile<1x1xf32>
    %{prefix}count = broadcast %{prefix}scalar : tile<1x1xf32> -> {ty}").unwrap();
        } else {
            writeln!(ir, "    %{prefix}count = constant <f32: {count}.0> : {ty}").unwrap();
        }
        writeln!(
            ir,
            "    {dest} = divf {current}, %{prefix}count rounding<nearest_even> : {ty}"
        )
        .unwrap();
    }
    Ok(())
}
