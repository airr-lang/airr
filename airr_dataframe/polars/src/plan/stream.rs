//! A bounded, ordered stream. Dropping the receiver signals the Polars sink to stop.
use super::{Frame, Group, Prepared, message};
use polars::prelude::*;
use std::num::NonZeroUsize;

pub struct Batches {
    reader: Option<CollectBatches>,
    group: Option<Group>,
}

pub fn batches(query: &Prepared, size: i64) -> Result<Batches, String> {
    let size = usize::try_from(size)
        .ok()
        .and_then(NonZeroUsize::new)
        .ok_or_else(|| format!("batch size must be positive: {size}"))?;
    let reader = query
        .data
        .clone()
        .collect_batches(Engine::Streaming, true, Some(size), true)
        .map_err(message)?;
    Ok(Batches {
        reader: Some(reader),
        group: query.group.clone(),
    })
}

pub fn stop(stream: &mut Batches) {
    stream.reader = None;
}

pub fn read(stream: &mut Batches) -> Result<Option<Frame>, String> {
    let next = stream.reader.as_mut().and_then(Iterator::next);
    if !matches!(next, Some(Ok(_))) {
        stop(stream);
    }
    next.transpose().map_err(message).map(|item| {
        item.map(|data| Frame {
            data,
            group: stream.group.clone(),
        })
    })
}
