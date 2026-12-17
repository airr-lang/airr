//! Resolve selectors against the schema at the current step. The selector
//! stack is independent of the scalar stack, including inside row functions.
use super::Plan;
use crate::{message, type_name};
use polars::lazy::dsl::{max_horizontal, mean_horizontal, min_horizontal, sum_horizontal};
use polars::prelude::*;
use std::collections::HashSet;

pub fn names(p: &mut Plan, names: Vec<String>) -> Result<(), String> {
    let schema = p.data.collect_schema().map_err(message)?;
    let mut seen = HashSet::new();
    for name in &names {
        if !schema.contains(name.as_str()) {
            return Err(format!("unknown column {name}"));
        }
        if !seen.insert(name) {
            return Err(format!("duplicate column {name}"));
        }
    }
    p.sets.push(names);
    Ok(())
}

pub fn positions(p: &mut Plan, indices: Vec<i64>) -> Result<(), String> {
    let schema = p.data.collect_schema().map_err(message)?;
    let columns = indices
        .into_iter()
        .map(|i| {
            usize::try_from(i)
                .ok()
                .and_then(|i| schema.get_at_index(i))
                .map(|(name, _)| name.to_string())
                .ok_or_else(|| format!("column index out of bounds: {i}"))
        })
        .collect::<Result<_, _>>()?;
    names(p, columns)
}

pub fn matching(p: &mut Plan, kind: String, value: String) -> Result<(), String> {
    let pattern = if kind == "regex" {
        Some(regex::Regex::new(&value).map_err(message)?)
    } else {
        None
    };
    let schema = p.data.collect_schema().map_err(message)?;
    let mut selected = Vec::new();
    for (name, ty) in schema.iter() {
        let matches = match kind.as_str() {
            "prefix" => name.starts_with(&value),
            "suffix" => name.ends_with(&value),
            "regex" => pattern.as_ref().is_some_and(|r| r.is_match(name.as_str())),
            "type" if value == "numeric" => matches!(ty, DataType::Int64 | DataType::Float64),
            "type" => type_name(ty) == Some(value.as_str()),
            _ => return Err(format!("unknown column selector {kind}")),
        };
        if matches {
            selected.push(name.to_string());
        }
    }
    p.sets.push(selected);
    Ok(())
}

pub fn combine(p: &mut Plan, op: String) -> Result<(), String> {
    let right = p.sets.pop().ok_or("missing right selector")?;
    let left = p.sets.last_mut().ok_or("missing left selector")?;
    match op.as_str() {
        "union" => {
            let seen = left.iter().cloned().collect::<HashSet<_>>();
            left.extend(right.into_iter().filter(|s| !seen.contains(s)));
        }
        "intersection" | "difference" => {
            let include = op == "intersection";
            let names = right.into_iter().collect::<HashSet<_>>();
            left.retain(|name| names.contains(name) == include);
        }
        _ => return Err(format!("unknown selector operation {op}")),
    }
    Ok(())
}

fn resolve(p: &mut Plan) -> Result<Vec<Expr>, String> {
    if p.sets.len() != 1 {
        return Err("invalid column selector".into());
    }
    let names = p.sets.pop().ok_or("missing column selector")?;
    if names.is_empty() {
        return Err("empty column selection".into());
    }
    Ok(names.into_iter().map(col).collect())
}

pub fn expand(p: &mut Plan) -> Result<(), String> {
    let columns = resolve(p)?;
    p.stack.extend(columns);
    Ok(())
}

pub fn keys(p: &mut Plan) -> Result<Vec<String>, String> {
    p.keys()
}

pub fn project(p: &mut Plan, relocate: bool) -> Result<(), String> {
    let mut selected = p.keys()?;
    let keep = {
        let chosen: HashSet<_> = selected.iter().map(String::as_str).collect();
        if !relocate
            && let Some(group) = &p.group
            && let Some(key) = group.keys.iter().find(|k| chosen.contains(k.as_str()))
        {
            return Err(format!("cannot drop group key {key}, ungroup first"));
        }
        super::names(&mut p.data)?
            .into_iter()
            .filter(|name| !chosen.contains(name.as_str()))
            .collect::<Vec<_>>()
    };
    if !relocate {
        selected.clear();
    }
    selected.extend(keep);
    if selected.is_empty() {
        return Err("empty column selection".into());
    }
    p.data = p
        .data
        .clone()
        .select(selected.into_iter().map(col).collect::<Vec<_>>());
    Ok(())
}

pub fn window(p: &mut Plan, ordered: bool) -> Result<(), String> {
    let keys = resolve(p)?;
    let order = if ordered {
        let options = SortOptions::default()
            .with_nulls_last(true)
            .with_maintain_order(true);
        Some((vec![p.pop()?], options))
    } else {
        None
    };
    let e = p.pop()?;
    let result = e
        .over_with_options(Some(keys), order, WindowMapping::GroupsToRows)
        .map_err(message)?;
    p.stack.push(result);
    Ok(())
}

pub fn horizontal(p: &mut Plan, op: String, remove: bool) -> Result<(), String> {
    let mut cols = resolve(p)?;
    let mut integral = true;
    for e in &cols {
        let field = p.field(e)?;
        let ty = field.dtype();
        match op.as_str() {
            "any" | "all" if ty != &DataType::Boolean => {
                return Err("expected boolean columns".into());
            }
            "sum" | "mean" | "min" | "max"
                if !matches!(ty, DataType::Int64 | DataType::Float64) =>
            {
                return Err("expected numeric columns".into());
            }
            _ => {}
        }
        integral &= ty == &DataType::Int64;
    }
    let e = match op.as_str() {
        "duplicated" => len().over(cols).map_err(message)?.gt(lit(1u32)),
        "all" => all_horizontal(cols).map_err(message)?,
        "any" => any_horizontal(cols).map_err(message)?,
        "coalesce" => coalesce(&cols),
        "mean" => mean_horizontal(cols, remove).map_err(message)?,
        "sum" if integral => {
            for e in &mut cols {
                *e = e.clone().cast(DataType::Int128);
            }
            sum_horizontal(cols, remove)
                .map_err(message)?
                .strict_cast(DataType::Int64)
        }
        "sum" => sum_horizontal(cols, remove).map_err(message)?,
        "min" | "max" => {
            let value = if op == "min" {
                min_horizontal(&cols)
            } else {
                max_horizontal(&cols)
            }
            .map_err(message)?;
            if remove {
                value
            } else {
                let missing =
                    any_horizontal(cols.into_iter().map(Expr::is_null).collect::<Vec<_>>())
                        .map_err(message)?;
                when(missing).then(lit(NULL)).otherwise(value)
            }
        }
        _ => return Err(format!("unknown row operation {op}")),
    };
    p.stack.push(e);
    Ok(())
}
