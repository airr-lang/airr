//! Per-block happens-before for the two possible paths of a guarded
//! element kernel. Keep the actual barrier IDs in control-flow order,
//! including barriers introduced by inlined helpers.
use super::*;
use std::collections::BTreeMap;
#[path = "simt_pipeline.rs"]
mod protocol;

#[derive(Default, Serialize)]
pub(super) struct Schedule {
    barriers: [Vec<usize>; 2],
    allocations: Vec<Allocation>,
    accesses: Vec<Access>,
    events: [Vec<protocol::Event>; 2],
    shared_bytes: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    rounds: Vec<protocol::Round>,
}

#[derive(Serialize)]
struct Allocation {
    operation: usize,
    slots: usize,
    bytes: usize,
    offset: Option<usize>,
}

#[derive(Serialize)]
struct Access {
    operation: usize,
    allocation: usize,
    bytes: usize,
    phase: usize,
    store: bool,
    reverse: bool,
    paths: [bool; 2],
}

pub(super) struct Block<'a> {
    pub width: i64,
    pub grid: &'a V,
    pub n: &'a V,
    pub block: &'a V,
    pub lane: &'a V,
    pub other: &'a V,
    pub slot: &'a V,
}

impl Schedule {
    pub(super) fn empty(&self) -> bool {
        self.allocations.is_empty()
            && self.barriers.iter().all(Vec::is_empty)
            && self.events.iter().all(Vec::is_empty)
    }

    pub(super) fn new(
        model: &Model<'_>,
        body: &Checked,
        limit: usize,
        width: usize,
    ) -> Option<Self> {
        let mut schedule = Self::default();
        let mut blocks = vec![vec![]; model.control.len()];
        let mut total = 0usize;
        for (id, s) in body.steps.iter().enumerate() {
            let Instruction::Apply(Operator::Tensor(op), _) = &s.instruction else {
                continue;
            };
            match op {
                TensorOp::Shared(t, count) => {
                    if *count != width {
                        return None;
                    }
                    let bytes = if *t == Ty::I64 { 8 } else { 4 };
                    let offset = if model.signature.shared_max != 0 {
                        let base = total.next_multiple_of(8);
                        total = base + bytes * count;
                        Some(base)
                    } else {
                        None
                    };
                    schedule.allocations.push(Allocation {
                        operation: id,
                        slots: *count,
                        bytes,
                        offset,
                    });
                }
                TensorOp::Barrier
                | TensorOp::SimtLoad
                | TensorOp::SimtStore
                | TensorOp::CopyAsync
                | TensorOp::CommitGroup
                | TensorOp::WaitGroup(_)
                | TensorOp::MBarrier(_)
                | TensorOp::MArrive
                | TensorOp::MWait
                | TensorOp::MTest => {
                    blocks[s.block].push((id, matches!(op, TensorOp::Barrier | TensorOp::MWait)))
                }
                TensorOp::SyncWarp(_)
                | TensorOp::BlockSum
                | TensorOp::BlockPrefix(_)
                | TensorOp::BlockBroadcast(_) => return None,
                _ => (),
            }
        }
        if total != model.signature.shared_min {
            return None;
        }
        schedule.shared_bytes = model.signature.shared_min;
        let mut phases = BTreeMap::new();
        for (active, barriers) in schedule.barriers.iter_mut().enumerate() {
            let mut b = 0;
            let mut arrived = false;
            loop {
                for &(id, barrier) in &blocks[b] {
                    if let Some(event) = protocol::Event::at(body, id, barriers.len(), arrived) {
                        arrived = event.arrived(arrived);
                        schedule.events[active].push(event);
                    }
                    if barrier {
                        barriers.push(id);
                    } else {
                        phases.entry(id).or_insert([None, None])[active] = Some(barriers.len());
                    }
                }
                b = match model.control[b] {
                    Exit::Return => break,
                    Exit::Jump(to) => to,
                    Exit::Branch { yes, no, .. } => {
                        if active == 1 {
                            yes
                        } else {
                            no
                        }
                    }
                };
            }
        }
        for site in model.accesses.iter().filter(|s| s.parameter.is_none()) {
            let allocation = schedule
                .allocations
                .iter()
                .find(|a| a.operation == site.base)?;
            let visits = phases.get(&site.operation)?;
            let phase = visits[0].or(visits[1])?;
            if visits.iter().flatten().any(|&p| p != phase) || allocation.bytes != site.bytes {
                return None;
            }
            let reverse = !coordinate(&body.steps, site.index, TensorOp::ThreadIdx(0));
            if reverse
                && (site.store
                    || !verification::reverse_axis(&body.steps, site.index, limit, width))
            {
                return None;
            }
            schedule.accesses.push(Access {
                operation: site.operation,
                allocation: site.base,
                bytes: site.bytes,
                phase,
                store: site.store,
                reverse,
                paths: visits.map(|v| v.is_some()),
            });
        }
        schedule.accesses.sort_by_key(|s| (s.phase, s.operation));
        Some(schedule)
    }

    pub(super) fn report(&self, name: &str) {
        eprintln!(
            "SIMT {name} inactive_barriers={:?} active_barriers={:?}",
            self.barriers[0], self.barriers[1]
        );
        for s in &self.accesses {
            eprintln!(
                "  op={} shared={} phase={} paths={:?}",
                s.operation, s.allocation, s.phase, s.paths
            );
        }
        if !self.events[1].is_empty() {
            eprintln!("  pipeline={:?}", self.events[1]);
        }
    }

    pub(super) fn prove(
        &mut self,
        body: &Checked,
        vc: &mut Conditions,
        operations: &mut Vec<usize>,
        env: Block<'_>,
    ) -> Result<(), Diagnostic> {
        let Block {
            width: w,
            grid,
            n,
            block,
            lane,
            other,
            slot,
        } = env;
        let mut prove = |op: usize, kind: &str, facts: &[V], goal: V| {
            let pos = body.steps[op].pos;
            vc.push(
                pos.line,
                pos.column,
                &format!("{kind} op={op}"),
                facts,
                &goal,
            );
            operations.push(op);
        };
        let fail = |op: usize, why| {
            Diagnostic::new("VerificationError", body.steps[op].pos, why)
                .in_file(&body.steps[op].source)
        };
        let host = [
            grid.between(0, i64::from(i32::MAX)),
            n.between(0, grid.times(w)),
            block.index(grid),
        ];
        let base = block.times(w);
        let active = |t: &V| base.plus(t).lt(n);
        let two = [lane.index(&w.into()), other.index(&w.into())];
        let [inactive, live] = &self.barriers;
        if inactive.len() != live.len() {
            let id = inactive.iter().chain(live).next().unwrap();
            return Err(fail(*id, "non-uniform barrier count"));
        }
        let mut pair = host.to_vec();
        pair.extend(two.clone());
        for (&a, &b) in inactive.iter().zip(live) {
            let at = |t| active(t).choose(&b.into(), &a.into());
            prove(a, "uniform_barriers", &pair, at(lane).eqv(at(other)));
        }
        let completed = protocol::check(body, &self.events, w, &mut prove)?;
        let mut end = 0;
        for a in &self.allocations {
            if let Some(start) = a.offset {
                prove(
                    a.operation,
                    "shared_allocation",
                    &[],
                    V::from(start)
                        .between(end, self.shared_bytes)
                        .and(V::from(start + a.slots * a.bytes).le(self.shared_bytes)),
                );
                end = start + a.slots * a.bytes;
            }
        }
        let remaining = n.minus(&base);
        let used = remaining.lt(w).choose(&remaining, &w.into());
        let index = |s: &Access, t: &V| {
            if s.reverse {
                used.minus(1).minus(t)
            } else {
                t.clone()
            }
        };
        let enabled = |s: &Access, t: &V| match s.paths {
            [true, true] => V::boolean(true),
            [false, true] => active(t),
            [true, false] => active(t).not(),
            _ => V::boolean(false),
        };
        let mut writers: BTreeMap<usize, &Access> = BTreeMap::new();
        let mut reads: BTreeMap<usize, usize> = BTreeMap::new();
        for s in &self.accesses {
            let id = s.operation;
            let bytes = s.bytes;
            let mut path = host.to_vec();
            path.extend([two[0].clone(), enabled(s, lane)]);
            let addr = index(s, lane).times(bytes);
            prove(
                id,
                "shared_no_oob_bytes",
                &path,
                addr.between(0, w * bytes as i64 - bytes as i64),
            );
            if s.store {
                // A fresh epoch needs all slots, including inactive lanes.
                let mut all = host.to_vec();
                all.push(slot.index(&w.into()));
                prove(
                    id,
                    "writes_all_slots",
                    &all,
                    enabled(s, slot).and(index(s, slot).eqv(slot)),
                );
                let mut ordered = pair.clone();
                ordered.push(lane.lt(other));
                prove(
                    id,
                    "shared_disjoint_writes",
                    &ordered,
                    addr.plus(bytes).le(index(s, other).times(bytes)),
                );
                if let Some(old) = writers.insert(s.allocation, s) {
                    let last = reads.remove(&s.allocation).unwrap_or_else(|| {
                        completed.get(&old.operation).copied().unwrap_or(old.phase)
                    });
                    if last >= s.phase {
                        return Err(fail(
                            id,
                            "shared slot reused before the copy completed and the block synchronized",
                        ));
                    }
                    prove(id, "no_data_race_reuse", &[], V::from(last).lt(s.phase));
                }
            } else {
                let Some(writer) = writers.get(&s.allocation) else {
                    return Err(fail(id, "shared read without a writer"));
                };
                // Every read names the lane that initialized its slot. The
                // common phase boundary orders this writer before the read,
                // even if the two lanes execute on different warps.
                let peer = index(s, lane);
                prove(
                    id,
                    "shared_initialized",
                    &path,
                    peer.index(&w.into())
                        .and(enabled(writer, &peer))
                        .and(index(writer, &peer).eqv(&peer)),
                );
                let ready = completed
                    .get(&writer.operation)
                    .copied()
                    .unwrap_or(writer.phase);
                if ready >= s.phase {
                    return Err(fail(
                        id,
                        "copy_async requires wait_group and a subsequent block barrier before reading",
                    ));
                }
                prove(id, "no_data_race_read", &[], V::from(ready).lt(s.phase));
                reads.insert(s.allocation, s.phase);
            }
        }
        self.rounds = protocol::slots(
            body,
            &self.events[1],
            &self.accesses,
            &completed,
            &mut prove,
        )?;
        Ok(())
    }
}
