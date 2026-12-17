//! Row operations. Keep positional checks inside the plan, ahead of any
//! subsequent filtering or projection, even for an empty result.
use super::{Plan, message};
use polars::prelude::*;
use rand::{RngExt, SeedableRng, rngs::SmallRng, seq::index};

pub fn slice(p: &mut Plan, start: i64, end: i64) -> Result<(), String> {
    if start < 0 || start > end || IdxSize::try_from(end).is_err() {
        return Err(format!("invalid row range: {start}..{end}"));
    }
    // A zero-length slice at i still requires at least i input rows.
    let offset = if start == end && start > 0 {
        start - 1
    } else {
        start
    };
    let required = (end - offset) as IdxSize;
    p.data = p.data.clone().slice(offset, required).map(
        move |data| {
            polars_ensure!(data.height() == required as usize, OutOfBounds:
                "row range out of bounds: {start}..{end}");
            Ok(if start == end { data.clear() } else { data })
        },
        AllowedOptimizations::empty(),
        None,
        Some("check row range"),
    );
    Ok(())
}

pub fn take(p: &mut Plan, indices: Vec<i64>) -> Result<(), String> {
    let indices = indices
        .into_iter()
        .map(|i| IdxSize::try_from(i).map_err(|_| format!("row index out of bounds: {i}")))
        .collect::<Result<Vec<_>, _>>()?;
    let indices = IdxCa::from_vec(PlSmallStr::EMPTY, indices);
    p.data = p.data.clone().map(
        move |data| data.take(&indices),
        AllowedOptimizations::empty(),
        None,
        Some("take rows"),
    );
    Ok(())
}

pub fn reverse(p: &mut Plan) {
    p.data = p.data.clone().reverse();
}

pub fn number(p: &mut Plan, name: String) -> Result<(), String> {
    if name.is_empty() || p.data.collect_schema().map_err(message)?.contains(&name) {
        return Err(format!("invalid or duplicate column name: {name}"));
    }
    p.data = p
        .data
        .clone()
        .with_row_index(&name, None)
        .with_column(col(name).cast(DataType::Int64));
    Ok(())
}

fn within_groups(p: &mut Plan, predicate: Expr) -> Result<(), String> {
    let predicate = match &p.group {
        Some(group) => predicate.over(group.expressions()).map_err(message)?,
        None => predicate,
    };
    p.data = p.data.clone().filter(predicate);
    Ok(())
}

pub fn edge(p: &mut Plan, n: i64, tail: bool) -> Result<(), String> {
    let Some(group) = &p.group else {
        return super::rows(p, n, tail);
    };
    let n = IdxSize::try_from(n).map_err(|_| format!("invalid row count: {n}"))?;
    // is_null produces a non-null boolean even in a group with a missing key.
    let position = col(&group.keys[0]).is_null().cum_count(tail);
    within_groups(p, position.lt_eq(lit(n)))
}

pub fn extreme(p: &mut Plan, n: i64, descending: bool, ties: bool) -> Result<(), String> {
    let n = IdxSize::try_from(n).map_err(|_| format!("invalid row count: {n}"))?;
    let key = p.take()?;
    let method = if ties {
        RankMethod::Min
    } else {
        RankMethod::Ordinal
    };
    let rank = key.rank(RankOptions { method, descending }, None);
    within_groups(p, rank.lt_eq(lit(n)))
}

#[derive(Clone, Copy)]
enum Size {
    Count(usize),
    Fraction(f64),
}

fn sample(p: &mut Plan, size: Size, seed: i64, replace: bool) {
    let group = p.group.clone();
    p.data = p.data.clone().map(
        move |data| {
            // One deterministic stream for the whole query. Sampling positions
            // once keeps all columns aligned, also for repeated draws.
            let mut rng = SmallRng::seed_from_u64(seed as u64);
            let mut indices = Vec::new();
            let mut draw = |rows: GroupsIndicator<'_>| -> PolarsResult<()> {
                let len = rows.len();
                let n = match size {
                    Size::Count(n) => n,
                    Size::Fraction(f) => (len as f64 * f).floor() as usize,
                };
                polars_ensure!(n == 0 || len != 0, ShapeMismatch: "cannot sample from an empty table");
                polars_ensure!(replace || n <= len, ShapeMismatch:
                    "cannot sample {n} rows from {len} without replacement");
                polars_ensure!(n <= IdxSize::MAX as usize - indices.len(), ShapeMismatch:
                    "too many sampled rows");
                let position = |i: usize| match &rows {
                    GroupsIndicator::Idx((_, ids)) => ids[i],
                    GroupsIndicator::Slice([start, _]) => start + i as IdxSize,
                };
                if replace {
                    indices.extend((0..n).map(|_| position(rng.random_range(0..len))));
                } else {
                    indices.extend(index::sample(&mut rng, len, n).into_iter().map(position));
                }
                Ok(())
            };
            if let Some(group) = &group {
                let grouped = data.group_by_stable(group.keys.iter().map(String::as_str))?;
                for rows in grouped.get_groups().iter() {
                    draw(rows)?;
                }
            } else {
                draw(GroupsIndicator::Slice([0, data.height() as IdxSize]))?;
            }
            data.take(&IdxCa::from_vec(PlSmallStr::EMPTY, indices))
        },
        AllowedOptimizations::empty(),
        None,
        Some("sample rows"),
    );
}

pub fn sample_n(p: &mut Plan, n: i64, seed: i64, replace: bool) -> Result<(), String> {
    let n = IdxSize::try_from(n).map_err(|_| format!("invalid sample size: {n}"))?;
    sample(p, Size::Count(n as usize), seed, replace);
    Ok(())
}

pub fn sample_frac(p: &mut Plan, fraction: f64, seed: i64, replace: bool) -> Result<(), String> {
    if !fraction.is_finite() || fraction < 0.0 || (!replace && fraction > 1.0) {
        return Err(format!("invalid sample fraction: {fraction}"));
    }
    sample(p, Size::Fraction(fraction), seed, replace);
    Ok(())
}
