//! A single Polars execution with one output per submitted plan.
use super::{Frame, Prepared, Source, message, optimizations, share};
use polars::prelude::*;

// Keep the snapshot or path, never a resolved file scan, across collections.
pub struct Sources(Vec<Source>);
pub struct Plans(Vec<Prepared>);
pub struct Results(Vec<Frame>);

pub fn sources() -> Sources {
    Sources(Vec::new())
}

pub fn append(sources: &mut Sources, source: &Source) {
    sources.0.push(share(source));
}

pub fn source(sources: &Sources, index: i64) -> Result<Source, String> {
    usize::try_from(index)
        .ok()
        .and_then(|i| sources.0.get(i))
        .map(share)
        .ok_or_else(|| format!("query source index out of bounds: {index}"))
}

impl Plans {
    fn inputs(&self) -> Vec<DslPlan> {
        self.0.iter().map(|q| q.data.logical_plan.clone()).collect()
    }
}

pub fn plans() -> Plans {
    Plans(Vec::new())
}

pub fn push(plans: &mut Plans, query: &Prepared) {
    plans.0.push(query.clone());
}

pub fn explain(plans: &Plans) -> Result<String, String> {
    if plans.0.is_empty() {
        return Ok("Polars\n0 queries".into());
    }
    LazyFrame::explain_all(plans.inputs(), optimizations(OptFlags::default()))
        .map(|s| format!("Polars\n{s}"))
        .map_err(message)
}

pub fn collect_all(plans: &Plans) -> Result<Results, String> {
    let outputs = LazyFrame::collect_all_with_engine(
        plans.inputs(),
        Engine::Auto,
        optimizations(OptFlags::default()),
    )
    .map_err(message)?;
    if outputs.len() != plans.0.len() {
        return Err("wrong number of query results".into());
    }
    Ok(Results(
        outputs
            .into_iter()
            .zip(&plans.0)
            .map(|(data, query)| Frame {
                data,
                group: query.group.clone(),
            })
            .collect(),
    ))
}

pub fn count(results: &Results) -> i64 {
    results.0.len() as i64
}

pub fn get(results: &Results, index: i64) -> Result<Frame, String> {
    usize::try_from(index)
        .ok()
        .and_then(|i| results.0.get(i))
        .cloned()
        .ok_or_else(|| format!("query result index out of bounds: {index}"))
}
