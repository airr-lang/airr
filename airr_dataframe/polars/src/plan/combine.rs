//! Binary table operations. A branch suspends the current lazy plan while
//! AirR emits the right input. Neither side reads rows during construction.
use super::{Plan, Source, message, open, ungroup};
use polars::lazy::dsl::{concat, concat_lf_horizontal};
use polars::prelude::*;

pub fn sources(a: &Source, b: &Source) -> Source {
    Source(a.0.iter().chain(b.0.iter()).cloned().collect())
}

pub fn branch(p: &mut Plan) -> Result<(), String> {
    let next = p.inputs.0.get(p.next_input).ok_or("missing right input")?;
    let (data, group) = open(next)?;
    p.next_input += 1;
    p.left.push(std::mem::replace(&mut p.data, data));
    p.group = group;
    p.drop_groups = true;
    Ok(())
}

fn inputs(p: &mut Plan) -> Result<[LazyFrame; 2], String> {
    ungroup(p);
    Ok([p.left.pop().ok_or("missing left input")?, p.data.clone()])
}

pub fn bind(p: &mut Plan, mode: String) -> Result<(), String> {
    let [mut left, mut right] = inputs(p)?;
    let a = left.collect_schema().map_err(message)?;
    let b = right.collect_schema().map_err(message)?;
    p.data = match mode.as_str() {
        "columns" => {
            if let Some(name) = a.iter_names().find(|k| b.contains(k)) {
                return Err(format!("duplicate column {name}"));
            }
            let options = HConcatOptions {
                strict: true,
                ..Default::default()
            };
            // Dropping an entire side must not bypass the length check.
            concat_lf_horizontal([left, right], options)
                .map_err(message)?
                .map(
                    Ok,
                    AllowedOptimizations::empty(),
                    None,
                    Some("check equal row counts"),
                )
        }
        "rows" | "union" => {
            if mode == "rows" && a != b {
                return Err("bind_rows requires identical ordered schemas".into());
            }
            for (name, ty) in a.iter() {
                if b.get(name).is_some_and(|other| other != ty) {
                    return Err(format!("incompatible types for column {name}"));
                }
            }
            let options = UnionArgs {
                diagonal: mode == "union",
                strict: true,
                ..Default::default()
            };
            concat([left, right], options).map_err(message)?
        }
        _ => return Err(format!("unknown bind mode {mode}")),
    };
    Ok(())
}

// Check only matchable keys and identify the first conflict in input order.
fn unique_keys(
    frame: LazyFrame,
    keys: Vec<String>,
    side: &'static str,
    nulls_equal: bool,
) -> LazyFrame {
    frame.map(
        move |data| {
            let grouped = data.group_by_stable(keys.iter().map(String::as_str))?;
            for group in grouped.get_groups().iter().filter(|group| group.len() > 1) {
                let row = group.first() as usize;
                let values = keys
                    .iter()
                    .map(|name| data.column(name)?.get(row))
                    .collect::<PolarsResult<Vec<_>>>()?;
                if !nulls_equal && values.iter().any(AnyValue::is_null) {
                    continue;
                }
                let key = values
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                polars_bail!(ComputeError: "duplicate {side} join key ({key})");
            }
            Ok(data)
        },
        AllowedOptimizations::empty(),
        None,
        Some("check unique join keys"),
    )
}

pub fn join(
    p: &mut Plan,
    how: String,
    left_by: Vec<String>,
    right_by: Vec<String>,
    suffix: String,
    nulls_equal: bool,
    validate: String,
) -> Result<(), String> {
    let kind = match how.as_str() {
        "inner" => JoinType::Inner,
        "left" => JoinType::Left,
        "right" => JoinType::Right,
        "full" => JoinType::Full,
        "semi" => JoinType::Semi,
        "anti" => JoinType::Anti,
        _ => return Err(format!("unknown join kind {how}")),
    };
    if left_by.is_empty() || left_by.len() != right_by.len() {
        return Err("expected matching nonempty join keys".into());
    }
    let [mut left, mut right] = inputs(p)?;
    for (frame, keys) in [(&mut left, &left_by), (&mut right, &right_by)] {
        let schema = frame.collect_schema().map_err(message)?;
        let mut seen = std::collections::HashSet::new();
        for key in keys {
            if !schema.contains(key) {
                return Err(format!("unknown join key {key}"));
            }
            if !seen.insert(key) {
                return Err(format!("duplicate join column {key}"));
            }
        }
    }
    match validate.as_str() {
        "1:1" | "1:m" | "m:1" | "m:m" => {}
        _ => return Err(format!("unknown join validation {validate}")),
    }
    if validate.starts_with('1') {
        left = unique_keys(left, left_by.clone(), "left", nulls_equal);
    }
    if validate.ends_with('1') {
        right = unique_keys(right, right_by.clone(), "right", nulls_equal);
    }
    let mut args = JoinArgs::new(kind);
    args.suffix = Some(suffix.into());
    args.nulls_equal = nulls_equal;
    args.coalesce = JoinCoalesce::CoalesceColumns;
    args.maintain_order = if how == "right" {
        MaintainOrderJoin::RightLeft
    } else {
        MaintainOrderJoin::LeftRight
    };
    let keys = |names: Vec<String>| names.into_iter().map(col).collect::<Vec<_>>();
    p.data = left.join(right, keys(left_by), keys(right_by), args);
    Ok(())
}

// The right table is the requested key grid. Only its new keys receive fills.
// Existing rows, including duplicate keys and null observations, stay intact.
pub fn complete(p: &mut Plan) -> Result<(), String> {
    let [mut left, mut grid] = inputs(p)?;
    let schema = left.collect_schema().map_err(message)?;
    let keys = grid.collect_schema().map_err(message)?;
    if keys.is_empty() {
        return Err("complete requires a nonempty key schema".into());
    }
    for (name, ty) in keys.iter() {
        if schema.get(name) != Some(ty) {
            return Err(format!("missing or incompatible grid column {name}"));
        }
    }
    let mut fills = Vec::new();
    for (name, expr) in std::mem::take(&mut p.outputs) {
        let field = expr.to_field(&keys).map_err(message)?;
        if keys.contains(&name) || schema.get(&name) != Some(field.dtype()) {
            return Err(format!("unknown, key or incompatible fill column {name}"));
        }
        fills.push(expr.alias(name));
    }
    let by = keys.iter_names().cloned().map(col).collect::<Vec<_>>();
    let mut args = JoinArgs::new(JoinType::Anti);
    args.nulls_equal = true;
    args.maintain_order = MaintainOrderJoin::Left;
    let new_rows = grid
        .unique_stable(None, UniqueKeepStrategy::First)
        .join(left.clone(), &by, &by, args)
        .with_columns(fills);
    let options = UnionArgs {
        diagonal: true,
        strict: true,
        ..Default::default()
    };
    p.data = concat([left, new_rows], options).map_err(message)?;
    Ok(())
}
