//! Per-invocation diagnostics. Never shared with another target or used as evidence.
use super::{Arc, Columns, Mutex, Position, brief};
use airr_proof_ir::vc::{CaseProfile, Goal, V};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::time::Instant;

#[derive(Clone, Default)]
pub(crate) struct Log(Arc<Mutex<Data>>);

impl PartialEq for Log {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for Log {}

#[derive(Default)]
struct Data {
    label: String,
    tokens: BTreeMap<(usize, usize), (usize, String)>,
    totals: BTreeMap<&'static str, u64>,
    rows: Vec<Value>,
    hottest: Option<Value>,
    last: Option<Value>,
}

pub(crate) struct Probe<'a> {
    log: &'a Log,
    info: Value,
    started: Instant,
    pub counters: CaseProfile,
    describe: Box<dyn Fn(usize, &V) -> (String, Option<Position>) + 'a>,
}

impl Data {
    fn locate(&self, info: &mut Value, at: Position) {
        info["file"] = json!(self.label);
        info["line"] = json!(at.line);
        info["column"] = json!(at.column);
        if let Some(((_, column), (index, text))) = self
            .tokens
            .range((at.line, 0)..=(at.line, at.column))
            .next_back()
            && at.column - column < text.chars().count()
        {
            info["target_token"] = json!({"index":index,"text":text,"delta":at.column-column});
        }
    }
}

impl Log {
    pub(super) fn source(&self, label: &str, source: &str, owned: &[std::ops::Range<usize>]) {
        let mut data = self.0.lock().unwrap();
        data.label = label.into();
        if !owned.is_empty() {
            data.tokens = brief::tokens(source, owned, true)
                .enumerate()
                .map(|(i, (at, t))| ((at.line, at.column), (i, t.to_owned())))
                .collect();
        }
    }

    pub(crate) fn begin<'a>(
        &'a self,
        name: &str,
        goal: &Goal,
        size: Option<(usize, usize, Option<(usize, usize)>)>,
        columns: &Columns,
        describe: impl Fn(usize, &V) -> (String, Option<Position>) + 'a,
    ) -> Probe<'a> {
        let at = columns.original(Position {
            line: goal.line,
            column: goal.column,
        });
        let (nodes, conclusion_nodes, largest) = size.unwrap_or_default();
        let data = self.0.lock().unwrap();
        let mut info = json!({"function":name,"operation":goal.operation,"kind":goal.kind,
            "nodes":nodes,
            "conclusion_nodes":conclusion_nodes,"premises":goal.facts.len()});
        if let Some((index, count)) = largest {
            info["largest_premise"] = json!({"index":index,"nodes":count});
        }
        data.locate(&mut info, at);
        Probe {
            log: self,
            info,
            counters: CaseProfile::per_goal(),
            describe: Box::new(describe),
            started: Instant::now(),
        }
    }

    pub(super) fn report(&self, brief: bool) -> Value {
        let mut data = self.0.lock().unwrap();
        let mut profile = json!({"totals":data.totals,"hottest":data.hottest,"last":data.last});
        if !brief {
            profile["truncated"] =
                json!(data.rows.len() < data.totals.get("goals").copied().unwrap_or(0) as usize);
            profile["goals"] = Value::Array(std::mem::take(&mut data.rows));
        }
        profile
    }
}

// Include the failing goal even when validation returns early.
impl Drop for Probe<'_> {
    fn drop(&mut self) {
        let us = self.started.elapsed().as_micros() as u64;
        let row = &mut self.info;
        row["elapsed_us"] = json!(us);
        if let Some((id, v, n)) = self.counters.hottest_definition() {
            let (term, origin) = (self.describe)(id, &v);
            let mut hot = json!({"binding":id,"term":term,"inclusive_steps":n});
            if let Some(at) = origin {
                self.log.0.lock().unwrap().locate(&mut hot, at);
            }
            row["hot_definition"] = hot;
        }
        let counts = json!(self.counters);
        let mut data = self.log.0.lock().unwrap();
        *data.totals.entry("goals").or_default() += 1;
        for key in ["reduction_steps", "proof_steps", "cache_hits"] {
            row[key] = json!(
                counts["search"][key].as_u64().unwrap_or(0)
                    + counts["replay"][key].as_u64().unwrap_or(0)
            );
        }
        row["peak_branches"] = json!(
            counts["search"]["peak_branches"]
                .as_u64()
                .max(counts["replay"]["peak_branches"].as_u64())
        );
        row["replay_steps"] = counts["replay"]["reduction_steps"].clone();
        for key in [
            "nodes",
            "elapsed_us",
            "reduction_steps",
            "proof_steps",
            "replay_steps",
            "cache_hits",
        ] {
            *data.totals.entry(key).or_default() += row[key].as_u64().unwrap_or(0);
        }
        let cost = |r: &Value| (r["reduction_steps"].as_u64(), r["elapsed_us"].as_u64());
        if data
            .hottest
            .as_ref()
            .is_none_or(|old| cost(row) > cost(old))
        {
            data.hottest = Some(row.clone());
        }
        if data.rows.len() < 2048 {
            data.rows.push(row.clone());
        }
        data.last = Some(row.take());
    }
}
