//! Scalar and aggregate expressions used by the AirR postfix evaluator.
use super::Plan;
use polars::prelude::*;

pub fn integers(p: &mut Plan, values: Vec<Option<i64>>) {
    p.stack.push(lit(Series::new(PlSmallStr::EMPTY, values)));
}
pub fn floats(p: &mut Plan, values: Vec<Option<f64>>) {
    p.stack.push(lit(Series::new(PlSmallStr::EMPTY, values)));
}
pub fn strings(p: &mut Plan, values: Vec<Option<String>>) {
    p.stack.push(lit(Series::new(PlSmallStr::EMPTY, values)));
}
pub fn booleans(p: &mut Plan, values: Vec<Option<bool>>) {
    p.stack.push(lit(Series::new(PlSmallStr::EMPTY, values)));
}

pub fn alias(p: &mut Plan, name: String) -> Result<(), String> {
    if name.is_empty() {
        return Err("empty output name".into());
    }
    let e = p.pop()?;
    p.stack.push(e.alias(name));
    Ok(())
}

pub fn shift(p: &mut Plan, n: i64, ahead: bool) -> Result<(), String> {
    if n < 0 {
        return Err(format!("invalid shift distance: {n}"));
    }
    let e = p.pop()?;
    p.stack.push(e.shift(lit(if ahead { -n } else { n })));
    Ok(())
}

pub fn unary(p: &mut Plan, op: String) -> Result<(), String> {
    let e = p.pop()?;
    let result = match op.as_str() {
        "abs" | "sqrt" | "log" => {
            let ty = super::numbers::numeric(p, &e, &op)?;
            match op.as_str() {
                "abs" if ty == DataType::Int64 => {
                    e.cast(DataType::Int128).abs().strict_cast(DataType::Int64)
                }
                "abs" => e.abs(),
                "sqrt" => e.cast(DataType::Float64).sqrt(),
                _ => e.cast(DataType::Float64).log(lit(std::f64::consts::E)),
            }
        }
        "nan" => e.is_nan(),
        "finite" => e.is_finite(),
        "infinite" => e.is_infinite(),
        "not" => {
            p.require_boolean(&e)?;
            e.not()
        }
        "missing" => e.null_count().cast(DataType::Int64),
        "distinct" => e.drop_nulls().n_unique().cast(DataType::Int64),
        "true" => {
            p.require_boolean(&e)?;
            e.cast(DataType::Int64).sum()
        }
        _ => return Err(format!("unknown unary operation {op}")),
    };
    p.stack.push(result);
    Ok(())
}

pub fn convert(p: &mut Plan, name: String, strict: bool) -> Result<(), String> {
    let ty = crate::column_type(&name)?;
    let e = p.pop()?;
    // Polars does not parse a text column as booleans with a numeric cast.
    let result = if ty == DataType::Boolean && p.field(&e)?.dtype() == &DataType::String {
        e.map(
            move |c| {
                let values = c
                    .str()?
                    .iter()
                    .map(|value| match value {
                        Some("true") => Ok(Some(true)),
                        Some("false") => Ok(Some(false)),
                        Some(v) if strict => Err(polars_err!(ComputeError: "invalid bool {v:?}")),
                        _ => Ok(None),
                    })
                    .collect::<PolarsResult<Vec<_>>>()?;
                Ok(Column::new(c.name().clone(), values))
            },
            |_, field| Ok(Field::new(field.name().clone(), DataType::Boolean)),
        )
    } else if strict {
        e.strict_cast(ty)
    } else {
        e.cast(ty)
    };
    p.stack.push(result);
    Ok(())
}

pub fn choose(p: &mut Plan, has_missing: bool) -> Result<(), String> {
    let missing = if has_missing { Some(p.pop()?) } else { None };
    let no = p.pop()?;
    let yes = p.pop()?;
    let test = p.pop()?;
    p.require_boolean(&test)?;
    let dtype = p.field(&yes)?.dtype().clone();
    for other in std::iter::once(&no).chain(missing.iter()) {
        if p.field(other)?.dtype() != &dtype {
            return Err("if_else branches must have the same type".into());
        }
    }
    let value = when(test.clone()).then(yes).otherwise(no);
    p.stack.push(
        when(test.is_null())
            .then(missing.unwrap_or_else(|| lit(NULL)))
            .otherwise(value),
    );
    Ok(())
}

pub fn replace(p: &mut Plan, strict: bool) -> Result<(), String> {
    let new = p.pop()?;
    let old = p.pop()?;
    let e = p.pop()?;
    p.stack.push(if strict {
        e.replace_strict(old, new, None, None::<DataType>)
    } else {
        e.replace(old, new)
    });
    Ok(())
}
