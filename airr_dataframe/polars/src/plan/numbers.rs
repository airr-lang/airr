//! Numeric operations whose type and missing-value rules are fixed by AirR.
use super::{Plan, summary_result};
use polars::lazy::dsl::{cov, pearson_corr};
use polars::prelude::*;

pub(super) fn numeric(p: &mut Plan, e: &Expr, op: &str) -> Result<DataType, String> {
    let field = p.field(e)?;
    match field.dtype() {
        DataType::Int64 | DataType::Float64 => Ok(field.dtype().clone()),
        ty => Err(format!("{op} expects a numeric column, received {ty}")),
    }
}

pub fn round(p: &mut Plan, digits: i64, truncate: bool) -> Result<(), String> {
    let digits = u32::try_from(digits).map_err(|_| format!("invalid digits: {digits}"))?;
    let e = p.pop()?;
    let ty = numeric(p, &e, "rounding")?;
    p.stack.push(if ty == DataType::Int64 {
        e
    } else if truncate {
        e.truncate(digits)
    } else {
        e.round(digits, RoundMode::HalfToEven)
    });
    Ok(())
}

pub fn clip_int(p: &mut Plan, lo: i64, hi: i64) -> Result<(), String> {
    let e = p.pop()?;
    numeric(p, &e, "clip_col")?;
    p.stack.push(e.clip(lit(lo), lit(hi)));
    Ok(())
}

pub fn clip_float(p: &mut Plan, lo: f64, hi: f64) -> Result<(), String> {
    let e = p.pop()?;
    if numeric(p, &e, "clip_col")? != DataType::Float64 {
        return Err("clip_col on an i64 column requires integer bounds".into());
    }
    p.stack.push(e.clip(lit(lo), lit(hi)));
    Ok(())
}

pub fn quantile(p: &mut Plan, prob: f64, na_rm: bool) -> Result<(), String> {
    if !(0.0..=1.0).contains(&prob) {
        return Err(format!("invalid quantile probability: {prob}"));
    }
    let e = p.pop()?;
    numeric(p, &e, "quantile")?;
    let value = e
        .clone()
        .cast(DataType::Float64)
        .quantile(lit(prob), QuantileMethod::Linear);
    p.stack.push(summary_result(e, value, na_rm));
    Ok(())
}

pub fn pair(p: &mut Plan, op: String, na_rm: bool) -> Result<(), String> {
    let b = p.pop()?;
    let a = p.pop()?;
    numeric(p, &a, &op)?;
    numeric(p, &b, &op)?;
    let a = a.cast(DataType::Float64);
    let b = b.cast(DataType::Float64);
    let complete = a.clone().is_not_null().and(b.clone().is_not_null());
    let mut missing = complete.clone().not();
    let (undefined, value) = match op.as_str() {
        "weighted_mean" => {
            // Zero weights make no contribution, including for missing or
            // non-finite observations. Both sums use the same pairs.
            let active = b.clone().neq(lit(0.0));
            missing = b
                .clone()
                .is_null()
                .or(a.clone().is_null().and(active.clone()));
            let keep = complete.and(active);
            let weights = b.filter(keep.clone());
            let total = weights.clone().sum();
            let mean = (a.filter(keep) * weights).sum() / total.clone();
            (total.eq(lit(0.0)), mean)
        }
        "cor" | "cov" => {
            let short = complete.cast(DataType::Int64).sum().lt(lit(2i64));
            if op == "cor" {
                let r = pearson_corr(a, b);
                (short.or(r.clone().is_nan()), r)
            } else {
                (short, cov(a, b, 1))
            }
        }
        _ => return Err(format!("unknown pair operation {op}")),
    };
    let invalid = if na_rm {
        undefined
    } else {
        undefined.or(missing.any(false))
    };
    p.stack.push(when(invalid).then(lit(NULL)).otherwise(value));
    Ok(())
}
