//! Reshape with a known output schema, including for a file-backed input.
use super::{Plan, message, ungroup};
use polars::frame::PivotColumnNaming;
use polars::lazy::dsl::{by_name, element};
use polars::prelude::*;
use std::collections::HashSet;
use std::sync::Arc;

fn remaining(p: &mut Plan, keys: &[String]) -> Result<Vec<String>, String> {
    let used = keys.iter().collect::<HashSet<_>>();
    Ok(super::names(&mut p.data)?
        .into_iter()
        .filter(|k| !used.contains(k))
        .collect())
}

pub fn longer(p: &mut Plan, names_to: String, values_to: String) -> Result<(), String> {
    let keys = p.keys()?;
    let ids = remaining(p, &keys)?;
    if names_to == values_to
        || [&names_to, &values_to]
            .iter()
            .any(|k| k.is_empty() || ids.contains(k))
    {
        return Err("invalid or duplicate pivot_longer output names".into());
    }
    let schema = p.data.collect_schema().map_err(message)?;
    let ty = schema.get(&keys[0]);
    if keys.iter().any(|name| schema.get(name) != ty) {
        return Err("pivot_longer requires columns of the same type".into());
    }
    p.data = p.data.clone().unpivot(UnpivotArgsDSL {
        on: Some(by_name(keys, true, false)),
        index: by_name(ids, true, false),
        variable_name: Some(names_to.into()),
        value_name: Some(values_to.into()),
    });
    ungroup(p);
    Ok(())
}

pub fn wider(
    p: &mut Plan,
    levels: Vec<String>,
    aggregate: String,
    counts: bool,
) -> Result<(), String> {
    let keys = p.keys()?;
    let [first, second] = keys.as_slice() else {
        return Err("expected two distinct columns".into());
    };
    let (ids, names, values) = if counts {
        (vec![first.clone()], second, first)
    } else {
        (remaining(p, &keys)?, first, second)
    };
    if ids.is_empty() {
        return Err("pivot_wider requires at least one id column".into());
    }
    let mut used = ids.iter().cloned().collect::<HashSet<_>>();
    if levels.is_empty()
        || levels
            .iter()
            .any(|label| label.is_empty() || !used.insert(label.clone()))
    {
        return Err("expected nonempty, unique output levels distinct from id columns".into());
    }
    let schema = p.data.collect_schema().map_err(message)?;
    if schema.get(names) != Some(&DataType::String) {
        return Err(format!("expected a String column for levels: {names}"));
    }
    let label = names.clone();
    let allowed = levels.iter().cloned().collect::<HashSet<_>>();
    // Reject unexpected labels instead of silently losing observations.
    let input = p.data.clone().map(
        move |data| {
            for value in data.column(&label)?.str()?.iter() {
                polars_ensure!(value.is_some_and(|s| allowed.contains(s)), ComputeError:
                    "unknown or missing pivot level in {label}: {value:?}");
            }
            Ok(data)
        },
        AllowedOptimizations::empty(),
        None,
        Some("check pivot levels"),
    );
    p.data = if counts {
        let expressions = levels
            .into_iter()
            .map(|level| {
                col(names)
                    .eq(lit(level.clone()))
                    .cast(DataType::Int64)
                    .sum()
                    .alias(level)
            })
            .collect::<Vec<_>>();
        input.group_by_stable([col(first)]).agg(expressions)
    } else {
        let ty = schema.get(values).ok_or("missing pivot values")?;
        let agg = match aggregate.as_str() {
            "error" => element().item(true),
            "first" => element().first(),
            "last" => element().last(),
            "sum" | "mean" if !matches!(ty, DataType::Int64 | DataType::Float64) => {
                return Err(format!("{aggregate} requires numeric values"));
            }
            "sum" => {
                let total = if ty == &DataType::Int64 {
                    element()
                        .cast(DataType::Int128)
                        .sum()
                        .strict_cast(DataType::Int64)
                } else {
                    element().sum()
                };
                when(element().len().eq(lit(0u32)))
                    .then(lit(NULL))
                    .otherwise(total)
            }
            "mean" => element().mean(),
            _ => return Err(format!("unknown pivot aggregate {aggregate}")),
        };
        let labels = DataFrame::new(levels.len(), vec![Column::new(names.into(), levels)])
            .map_err(message)?;
        input.pivot(
            by_name([names], true, false),
            Arc::new(labels),
            by_name(ids, true, false),
            by_name([values], true, false),
            agg,
            true,
            PlSmallStr::EMPTY,
            PivotColumnNaming::Auto,
        )
    };
    ungroup(p);
    Ok(())
}
