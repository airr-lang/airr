//! Each issuing thread has a FIFO of committed copy groups. A wait with
//! parameter N leaves at most the newest N outstanding. Completion for the
//! issuing lane still needs a block rendezvous before another lane reads.
use super::*;
use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
enum Action {
    Memory,
    Copy,
    Bulk { barrier: usize, bytes: usize },
    Commit,
    Wait(usize),
    Init(usize),
    Arrive(usize),
    Test(usize, usize),
    Acquire(usize, usize),
}

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
pub(super) struct Event {
    operation: usize,
    phase: usize,
    action: Action,
}

impl Event {
    pub(super) fn at(
        body: &Checked,
        operation: usize,
        phase: usize,
        arrived: bool,
    ) -> Option<Self> {
        let Instruction::Apply(Operator::Tensor(op), args) = &body.steps[operation].instruction
        else {
            return None;
        };
        let arg = |i: usize| origin(&body.steps, args[i]);
        let action = match op {
            TensorOp::CopyAsync if args.len() == 7 => {
                let Instruction::Literal(Value::I64(bytes)) = body.steps[arg(6)].instruction else {
                    unreachable!("constant transaction size")
                };
                Action::Bulk {
                    barrier: arg(5),
                    bytes: bytes as usize,
                }
            }
            TensorOp::CopyAsync => Action::Copy,
            TensorOp::CommitGroup => Action::Commit,
            TensorOp::WaitGroup(n) => Action::Wait(*n),
            TensorOp::MBarrier(count) => Action::Init(*count),
            TensorOp::MArrive => Action::Arrive(arg(0)),
            TensorOp::MTest => Action::Test(arg(0), arg(1)),
            TensorOp::MWait => Action::Acquire(arg(0), arg(1)),
            _ if arrived => Action::Memory,
            _ => return None,
        };
        Some(Self {
            operation,
            phase,
            action,
        })
    }

    pub(super) fn arrived(self, previous: bool) -> bool {
        match self.action {
            Action::Arrive(_) => true,
            Action::Acquire(..) => false,
            _ => previous,
        }
    }
}

pub(super) fn check(
    body: &Checked,
    events: &[Vec<Event>; 2],
    width: i64,
    prove: &mut impl FnMut(usize, &str, &[V], V),
) -> Result<BTreeMap<usize, usize>, Diagnostic> {
    let fail = |id: usize, why| {
        Diagnostic::new("VerificationError", body.steps[id].pos, why)
            .in_file(&body.steps[id].source)
    };
    let [tail, live] = events;
    if let Some(e) = events.iter().flatten().find(|e| e.action == Action::Memory) {
        return Err(fail(
            e.operation,
            "mbarrier requires wait before other memory or synchronization operations",
        ));
    }
    if tail != live {
        let i = tail.iter().zip(live).take_while(|(a, b)| a == b).count();
        let event = tail.get(i).or_else(|| live.get(i)).unwrap();
        return Err(fail(
            event.operation,
            "pipeline operations must be uniform across active and tail lanes",
        ));
    }
    let mut group = vec![];
    let mut pending = VecDeque::new();
    let mut complete = BTreeMap::new();
    let mut submitted = 0usize;
    let mut barriers = BTreeMap::new();
    let mut outstanding = None;
    let mut transaction = None;
    for &Event {
        operation: id,
        phase,
        action,
    } in live
    {
        // Only prior effects are ordered by arrival. Keep intervening
        // memory operations out of the model until they can be separated.
        if outstanding.is_some()
            && !matches!(
                action,
                Action::Test(..) | Action::Acquire(..) | Action::Arrive(_)
            )
        {
            return Err(fail(
                id,
                "mbarrier requires wait before other memory or synchronization operations",
            ));
        }
        match action {
            Action::Memory => unreachable!("no intervening memory effect"),
            Action::Init(count) => {
                barriers.insert(id, (count, 0usize));
                prove(id, "mbarrier_published", &[], V::from(count).eqv(width));
            }
            Action::Arrive(bar) => {
                let Some(&(count, round)) = barriers.get(&bar) else {
                    return Err(fail(
                        id,
                        "mbarrier must be initialized and published before arrival",
                    ));
                };
                if outstanding.replace((bar, id, round)).is_some() {
                    return Err(fail(id, "mbarrier requires wait before a second arrival"));
                }
                prove(id, "mbarrier_arrivals", &[], V::from(width).eqv(count));
            }
            Action::Test(bar, token) | Action::Acquire(bar, token) => {
                let Some(&(count, round)) = barriers.get(&bar) else {
                    return Err(fail(id, "unknown mbarrier"));
                };
                let Some((owner, arrival, generation)) = outstanding else {
                    return Err(fail(id, "missing or stale mbarrier token"));
                };
                if (owner, arrival, generation) != (bar, token, round) {
                    return Err(fail(
                        id,
                        "mbarrier token must match the barrier and current round",
                    ));
                }
                prove(
                    id,
                    "mbarrier_token_round",
                    &[],
                    V::from(owner)
                        .eqv(bar)
                        .and(V::from(arrival).eqv(token))
                        .and(V::from(generation).eqv(round)),
                );
                if matches!(action, Action::Acquire(..)) {
                    outstanding = None;
                    if let Some((expected, copy)) = transaction.take() {
                        if expected != bar {
                            return Err(fail(id, "bulk copy completion requires its own mbarrier"));
                        }
                        complete.insert(copy, phase);
                    }
                    barriers.insert(bar, (count, round + 1));
                }
            }
            Action::Bulk { barrier, bytes } => {
                if !barriers.contains_key(&barrier) {
                    return Err(fail(id, "bulk copy requires an initialized mbarrier"));
                }
                if transaction.replace((barrier, id)).is_some() {
                    return Err(fail(id, "bulk copy requires a separate mbarrier round"));
                }
                let Instruction::Apply(_, args) = &body.steps[id].instruction else {
                    unreachable!()
                };
                let stride = if body.steps[args[0]].ty.tensor_parts().unwrap().1 == &Ty::I64 {
                    8
                } else {
                    4
                };
                // The full-block instruction completes in bytes. The scalar
                // tail has no async transaction and registers zero bytes.
                let actual = width * stride;
                if actual != bytes as i64 {
                    return Err(fail(
                        id,
                        "mbarrier transaction bytes must equal the full block size in bytes",
                    ));
                }
                prove(
                    id,
                    "mbarrier_transaction_bytes",
                    &[],
                    V::from(width).times(stride).eqv(bytes),
                );
            }
            Action::Copy => group.push(id),
            Action::Commit => {
                if group.is_empty() {
                    return Err(fail(id, "commit_group requires a preceding copy_async"));
                }
                submitted += 1;
                pending.push_back((submitted, std::mem::take(&mut group)));
                if pending.len() > 8 {
                    return Err(fail(id, "more than eight pending copy groups"));
                }
                prove(
                    id,
                    "copy_group_depth",
                    &[],
                    V::from(pending.len()).between(1, 8),
                );
            }
            Action::Wait(n) => {
                if !group.is_empty() || pending.is_empty() {
                    return Err(fail(id, "wait_group requires committed copies"));
                }
                while pending.len() > n {
                    let (number, copies) = pending.pop_front().unwrap();
                    for copy in copies {
                        prove(
                            copy,
                            "copy_complete",
                            &[],
                            V::from(number).plus(n).le(submitted),
                        );
                        complete.insert(copy, phase);
                    }
                }
            }
        }
    }
    if let Some((_, id, _)) = outstanding {
        return Err(fail(id, "mbarrier arrival requires a matching wait"));
    }
    if let Some((_, id)) = transaction {
        return Err(fail(
            id,
            "bulk copy requires arrival and wait on its mbarrier",
        ));
    }
    if let Some(&id) = group.first() {
        return Err(fail(id, "copy_async requires commit_group"));
    }
    if let Some((_, copies)) = pending.front() {
        return Err(fail(
            copies[0],
            "every committed copy needs wait_group before kernel exit",
        ));
    }
    Ok(complete)
}

// A copy owns one complete shared allocation until its last consumer.
// The release boundary is the block handoff after that consumer, or
// kernel exit if the slot is never reused.
#[derive(Serialize)]
pub(super) struct Round {
    allocation: usize,
    generation: usize,
    producer: usize,
    issued: usize,
    completed: usize,
    consumers: Vec<usize>,
    first_read: usize,
    last_read: usize,
}

pub(super) fn slots(
    body: &Checked,
    events: &[Event],
    accesses: &[Access],
    completed: &BTreeMap<usize, usize>,
    prove: &mut impl FnMut(usize, &str, &[V], V),
) -> Result<Vec<Round>, Diagnostic> {
    if completed.is_empty() {
        return Ok(vec![]);
    }
    let fail = |id: usize, why| {
        Diagnostic::new("VerificationError", body.steps[id].pos, why)
            .in_file(&body.steps[id].source)
    };
    let mut generations = BTreeMap::new();
    let mut owners = BTreeMap::new();
    let mut rounds: Vec<Round> = vec![];
    for a in accesses {
        if a.store {
            owners.remove(&a.allocation);
            if let Some(&ready) = completed.get(&a.operation) {
                let generation = generations.entry(a.allocation).or_insert(0);
                owners.insert(a.allocation, rounds.len());
                rounds.push(Round {
                    allocation: a.allocation,
                    generation: *generation,
                    producer: a.operation,
                    issued: a.phase,
                    completed: ready,
                    consumers: vec![],
                    first_read: usize::MAX,
                    last_read: 0,
                });
                *generation += 1;
            }
        } else if let Some(&owner) = owners.get(&a.allocation) {
            let slot = &mut rounds[owner];
            if a.paths[1] {
                slot.first_read = slot.first_read.min(a.phase);
            }
            slot.last_read = a.phase;
            slot.consumers.push(a.operation);
        }
    }
    for slot in &rounds {
        if slot.first_read == usize::MAX {
            return Err(fail(
                slot.producer,
                "copy_async slot was never consumed by active lanes",
            ));
        }
        prove(
            slot.producer,
            "slot_ready",
            &[],
            V::from(slot.completed).lt(slot.first_read),
        );
    }

    // Recognize a two-stage pipeline with one allocation per committed
    // group. General multi-copy groups keep their ordinary FIFO semantics.
    if generations.len() == 2
        && events.iter().any(|e| e.action == Action::Wait(1))
        && events.iter().filter(|e| e.action == Action::Commit).count() == rounds.len()
    {
        let slots = [rounds[0].allocation, rounds[1].allocation];
        let mut released = 0;
        for (g, round) in rounds.iter().enumerate() {
            while released < g && rounds[released].last_read < round.issued {
                released += 1;
            }
            if slots[0] == slots[1] || round.allocation != slots[g % 2] || round.generation != g / 2
            {
                return Err(fail(
                    round.producer,
                    "expected alternating double-buffer slots and generations",
                ));
            }
            if g > 0 && rounds[g - 1].last_read > round.first_read {
                return Err(fail(
                    round.producer,
                    "double-buffer consumers must follow submission order",
                ));
            }
            prove(
                round.producer,
                "slot_generation",
                &[],
                V::from(round.generation).times(2).plus(g % 2).eqv(g),
            );
            prove(
                round.producer,
                "slot_released",
                &[],
                V::from(g).minus(released).between(0, 1),
            );
        }
    }
    Ok(rounds)
}
