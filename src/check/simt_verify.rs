//! Prove a single writer per output coordinate and full participation at
//! shared-memory handoff. The host checks extents before allocating or submitting.
use super::*;

struct Domain<'a> {
    steps: &'a [Step],
    limits: Vec<usize>,
    block: &'a [usize],
    width: usize,
}

impl Domain<'_> {
    fn at(&self, id: usize) -> &Instruction {
        &self.steps[origin(self.steps, id)].instruction
    }

    fn global(&self, id: usize, axis: usize) -> bool {
        coordinate(self.steps, id, TensorOp::GlobalIdx(axis))
            || global_sum(self.steps, self.at(id), axis)
    }

    fn guard(&self, id: usize) -> Option<(usize, usize)> {
        if let Instruction::Apply(Operator::Lt, args) = self.at(id) {
            for axis in 0..self.limits.len() {
                if self.global(args[0], axis) {
                    return Some((axis, origin(self.steps, args[1])));
                }
            }
        }
        None
    }

    // Horner form, e.g. (z * height + y) * width + x. The host checks
    // the physical product in i64 before any of these operations can run.
    fn row(&self, id: usize, axis: usize, local: bool) -> bool {
        let Instruction::Apply(
            Operator::Mul | Operator::WrappingMul | Operator::Tensor(TensorOp::IndexMul),
            a,
        ) = self.at(id)
        else {
            return false;
        };
        axis + 1 < self.limits.len()
            && self.linear(a[0], axis + 1, local)
            && if local {
                coordinate(self.steps, a[1], TensorOp::BlockDim(axis))
            } else {
                origin(self.steps, a[1]) == self.limits[axis]
            }
    }

    fn linear(&self, id: usize, axis: usize, local: bool) -> bool {
        let component = |value| {
            if local {
                coordinate(self.steps, value, TensorOp::ThreadIdx(axis))
            } else {
                self.global(value, axis)
            }
        };
        if axis + 1 == self.limits.len() {
            return component(id);
        }
        let Instruction::Apply(
            Operator::Add | Operator::WrappingAdd | Operator::Tensor(TensorOp::IndexAdd),
            a,
        ) = self.at(id)
        else {
            return false;
        };
        self.row(a[0], axis, local) && component(a[1])
    }

    fn index(&self, id: usize) -> bool {
        self.linear(id, 0, false)
    }

    fn sub(&self, id: usize) -> Option<(usize, usize)> {
        match self.at(id) {
            Instruction::Apply(
                Operator::Sub | Operator::WrappingSub | Operator::Tensor(TensorOp::IndexSub),
                a,
            ) => Some((a[0], a[1])),
            _ => None,
        }
    }

    fn local(&self, id: usize) -> bool {
        self.linear(id, 0, true)
    }

    fn constant(&self, id: usize, n: usize) -> bool {
        matches!(self.at(id), Instruction::Literal(Value::I64(k)) if *k == n as i64)
    }

    // Remaining elements from this block's first logical position. The
    // validated one-dimensional launch bounds both operands by i32::MAX*1024.
    fn remaining(&self, id: usize) -> bool {
        self.limits.len() == 1
            && self.width != 0
            && self.sub(id).is_some_and(|(n, base)| {
                origin(self.steps, n) == self.limits[0]
                    && (block_base(self.steps, self.at(base), 0)
                        || self
                            .sub(base)
                            .is_some_and(|(i, t)| self.global(i, 0) && self.local(t)))
            })
    }

    fn last(&self, id: usize) -> bool {
        let Some((used, one)) = self.sub(id) else {
            return false;
        };
        let Instruction::Apply(Operator::Tensor(TensorOp::SimtMin), args) = self.at(used) else {
            return false;
        };
        self.constant(one, 1) && self.constant(args[0], self.width) && self.remaining(args[1])
    }

    // Under i < n, t < min(block_dim, n - block_base). Hence last - t
    // lies in the initialized portion even for a partial block.
    fn reverse(&self, id: usize) -> bool {
        self.sub(id)
            .is_some_and(|(last, t)| self.last(last) && self.local(t))
    }
}

#[path = "simt_control.rs"]
mod control;

pub(super) fn reverse_axis(steps: &[Step], index: usize, extent: usize, width: usize) -> bool {
    Domain {
        steps,
        limits: vec![extent],
        block: &[width],
        width,
    }
    .reverse(index)
}

#[path = "simt_groups.rs"]
mod groups;

fn diagnostic(step: &Step, why: impl Into<String>) -> Diagnostic {
    step.simt_error(why)
}

// Within one block schedule, every required barrier is visited exactly
// once on each participating path. Topological order therefore separates
// the shared accesses of all threads into the same synchronization phases.
struct SharedRounds {
    access: Vec<Option<usize>>,
    per_warp: Vec<bool>,
}

fn shared_rounds(
    steps: &[Step],
    order: &[usize],
    accesses: &[Vec<(usize, Option<usize>)>],
    allocations: &[(usize, bool)],
) -> Result<SharedRounds, Diagnostic> {
    use TensorOp::*;
    struct Slot {
        round: usize,
        write_phase: Option<usize>,
        read_phase: Option<usize>,
    }
    let mut slots: Vec<_> = allocations
        .iter()
        .map(|_| Slot {
            round: 0,
            write_phase: None,
            read_phase: None,
        })
        .collect();
    let mut rounds = SharedRounds {
        access: vec![None; steps.len()],
        per_warp: Vec::new(),
    };
    let mut phase = 0;
    for &b in order {
        for &(id, _) in &accesses[b] {
            let step = &steps[id];
            let Instruction::Apply(Operator::Tensor(op), args) = &step.instruction else {
                unreachable!()
            };
            match op {
                Barrier | MWait | SyncWarp(_) => {
                    phase += 1;
                    continue;
                }
                SimtLoad | SimtStore | CopyAsync => (),
                _ => continue,
            }
            let base = origin(steps, args[0]);
            let Some(k) = allocations.iter().position(|&(v, _)| v == base) else {
                continue;
            };
            let slot = &mut slots[k];
            if matches!(op, SimtStore | CopyAsync) {
                if slot.read_phase == Some(phase) {
                    return Err(diagnostic(
                        step,
                        "gpu.barrier required after shared reads before reusing a slot",
                    ));
                }
                if slot.write_phase.replace(phase) != Some(phase) {
                    // Track only rounds used on this path. Each new round
                    // requires a fresh writer for every slot.
                    slot.round = rounds.per_warp.len();
                    rounds.per_warp.push(allocations[k].1);
                }
            } else {
                if slot.write_phase.is_none_or(|p| p == phase) {
                    return Err(diagnostic(
                        step,
                        "shared read requires initialization followed by a barrier",
                    ));
                }
                slot.read_phase = Some(phase);
            }
            rounds.access[id] = Some(slot.round);
        }
    }
    for (slot, &(base, _)) in slots.iter().zip(allocations) {
        if slot.write_phase == Some(phase) {
            return Err(diagnostic(
                &steps[base],
                "shared stores require a subsequent barrier",
            ));
        }
    }
    Ok(rounds)
}

pub(super) fn verify(
    body: &mut Checked,
    count: usize,
    rank: usize,
    block: Option<&[usize]>,
    sig: &mut SimtSignature,
    pos: Position,
    cycle: Option<cycle::Cycle>,
) -> Result<(Vec<usize>, Vec<SumBound>), Diagnostic> {
    let steps = &body.steps;
    let params = &body.blocks[0].arguments;
    let error = |why| Diagnostic::new("BackendError", pos, why);
    let result = &steps[body.outputs[0]].ty;
    if params.len() != count
        || !(*result == Ty::Null
            || result
                .tuple_fields()
                .is_some_and(|fields| fields.is_empty()))
    {
        return Err(error("SIMT kernel must return ()"));
    }
    let grouped = steps.iter().any(|s| matches!(&s.instruction, Instruction::Apply(Operator::Tensor(op), _) if groups::group_op(op)));
    let width = block.and_then(|dims| dims.iter().try_fold(1usize, |n, &d| n.checked_mul(d)));
    let mut domain = Domain {
        steps,
        block: block.unwrap_or_default(),
        limits: vec![usize::MAX; rank],
        width: 0,
    };
    if grouped {
        domain.width = width.filter(|&n| (1..=1024).contains(&n)).ok_or_else(|| {
            error("warp and block operations require constant block_dim with product in 1..=1024")
        })?;
    }
    let mut shared = Vec::new();
    let mut collectives = Vec::new();
    let mut warp_sync = None;
    let mut block_sync = false;
    let mut accesses = vec![vec![]; body.blocks.len()];
    for (id, step) in steps.iter().enumerate() {
        let fail = |why| diagnostic(step, why);
        let Instruction::Apply(Operator::Tensor(op), _) = &step.instruction else {
            continue;
        };
        use TensorOp::*;
        match op {
            ThreadIdx(axis) | BlockDim(axis) | BlockIdx(axis) | GlobalIdx(axis)
                if *axis >= rank =>
            {
                return Err(fail(if rank == 1 {
                    "one-dimensional SIMT launches require axis 0"
                } else {
                    "two-dimensional SIMT launches require axis 0 or 1"
                }));
            }
            Shared(_, n) => {
                let partial = grouped && *n == domain.width.div_ceil(WARP) && *n != domain.width;
                if !partial && domain.width != 0 && domain.width != *n {
                    return Err(fail(
                        "shared capacity must match the block width or number of warps",
                    ));
                }
                if !grouped {
                    domain.width = *n;
                }
                shared.push((id, partial));
            }
            MBarrier(count) if rank != 1 || width != Some(*count) => {
                return Err(fail(
                    "mbarrier arrival count must match the constant 1D block width",
                ));
            }
            Barrier | MWait if warp_sync.is_none() => block_sync = true,
            SyncWarp(mask) if !block_sync && warp_sync.is_none() => {
                warp_sync = Some((collectives.len(), *mask))
            }
            Barrier | MWait | SyncWarp(_) => {
                return Err(fail(
                    "use block barriers or a single syncwarp for shared exchange",
                ));
            }
            _ => (),
        }
        match op {
            Shared(..) | Barrier | MBarrier(_) | MArrive | MWait | SyncWarp(_) | WarpSum
            | BlockSum | BlockPrefix(_) | BlockBroadcast(_) | WarpPrefix(_) | WarpBroadcast(..)
            | ShuffleUp(..) | ShuffleDown(..) | ShuffleXor(..) => {
                accesses[step.block].push((id, Some(collectives.len())));
                collectives.push((id, op));
            }
            SimtLoad | SimtStore | CopyAsync => accesses[step.block].push((id, None)),
            _ => (),
        }
    }
    sig.block_width = domain.width;
    if domain.width != 0 && width.is_some_and(|n| n != domain.width) {
        return Err(error("shared capacity must match block_dim"));
    }
    let mut incoming = vec![0; body.blocks.len()];
    let mut edges = vec![vec![]; body.blocks.len()];
    let guard =
        "SIMT memory requires an entry guard if global_idx(0) < n and a bound for each axis";
    for (b, block) in body.blocks.iter().enumerate() {
        if let Some(to) = cycle.and_then(|c| c.projection(b)) {
            edges[b].push((to, None));
            incoming[to] += 1;
            continue;
        }
        match block.end {
            Some(Terminator::Branch { condition, yes, no }) => {
                if let Some((axis, limit)) = domain.guard(condition) {
                    if !params.contains(&limit)
                        || (domain.limits[axis] != usize::MAX && domain.limits[axis] != limit)
                    {
                        return Err(error(guard));
                    }
                    domain.limits[axis] = limit;
                }
                edges[b].push((yes, Some((condition, true))));
                edges[b].push((no, Some((condition, false))));
            }
            Some(Terminator::Jump { to, .. }) => edges[b].push((to, None)),
            Some(Terminator::Return) => (),
            _ => return Err(error("SIMT requires a non-panicking kernel")),
        }
        for &(to, _) in &edges[b] {
            incoming[to] += 1;
        }
    }
    // With no logical guards the launch spans its physical grid. Once
    // guarded, every axis needs its own bound in the original axis order.
    let full_grid =
        (grouped || sig.outputs.is_empty()) && domain.limits.iter().all(|&n| n == usize::MAX);
    if !full_grid {
        for &limit in &domain.limits {
            sig.extents.push(
                params
                    .iter()
                    .position(|&id| id == limit)
                    .ok_or_else(|| error(guard))?,
            );
        }
    }
    let mut order = Vec::new();
    let mut pending = vec![0];
    if incoming[0] != 0 {
        return Err(error("SIMT loops are not supported"));
    }
    while let Some(b) = pending.pop() {
        order.push(b);
        for &(to, _) in &edges[b] {
            incoming[to] -= 1;
            if incoming[to] == 0 {
                pending.push(to);
            }
        }
    }
    if order.len() != body.blocks.len() {
        return Err(error("SIMT loops are not supported"));
    }
    let mut sums = vec![];
    let proofs = if grouped {
        groups::integer_proofs(body, &order, sig, &mut sums)?
    } else {
        vec![]
    };
    // Account for explicit allocations and per-call scratch in emission order.
    // The accumulator width is known only after integer range analysis.
    let warps = domain.width.div_ceil(WARP);
    let mut bytes = 0usize;
    let mut offsets = Vec::new();
    for &(id, op) in &collectives {
        use TensorOp::*;
        let item = |ty: &Ty| if *ty == Ty::I64 { 8 } else { 4 };
        let size = item(&steps[id].ty);
        let (slots, stride) = match op {
            Shared(ty, n) => (*n, item(ty)),
            MBarrier(_) => (1, 8),
            BlockBroadcast(_) if warps > 1 => (1, size),
            BlockSum | BlockPrefix(_) if warps > 1 && size == 8 && !proofs[id] => (warps, 16),
            BlockSum | BlockPrefix(_) if warps > 1 => (warps, size),
            _ => continue,
        };
        if sig.shared_max != 0 && matches!(op, Shared(..)) {
            let start = sig.shared_min.next_multiple_of(8);
            offsets.push(start);
            sig.shared_min = start + slots * stride;
            continue;
        }
        let alignment = if matches!(op, Shared(..)) {
            16
        } else {
            stride.max(8)
        };
        bytes = bytes.next_multiple_of(alignment) + slots * stride;
        if bytes > 48 * 1024 {
            return Err(diagnostic(
                &steps[id],
                "static shared memory exceeds 48 KiB",
            ));
        }
    }
    if sig.shared_max != 0 {
        if offsets.is_empty() {
            return Err(error("shared_bytes requires gpu.shared"));
        }
        // The driver places the external region after static collective scratch.
        sig.shared_max -= bytes.next_multiple_of(16);
        if sig.shared_min > sig.shared_max {
            return Err(error("combined shared memory exceeds 48 KiB"));
        }
    }
    let sync_mask = warp_sync.map(|(_, mask)| mask);
    if !block_sync
        && (!shared.is_empty() && warp_sync.is_none() || shared.iter().any(|&(_, partial)| partial))
    {
        return Err(error(
            "SIMT shared exchange across warps requires a uniform gpu.barrier",
        ));
    }
    let outputs = sig.outputs.len();
    let mut domains = vec![None; outputs];
    for (id, step) in steps.iter().enumerate() {
        let Instruction::Apply(Operator::Tensor(op), args) = &step.instruction else {
            continue;
        };
        if *op == TensorOp::CopyAsync {
            let dst = origin(steps, args[0]);
            let src = origin(steps, args[2]);
            let input = params.iter().position(|&id| id == src);
            if rank != 1
                || !shared.iter().any(|&(v, partial)| v == dst && !partial)
                || !input.is_some_and(|p| !sig.outputs.contains(&p))
                || !domain.index(args[3])
                || origin(steps, args[4]) != domain.limits[0]
            {
                return Err(diagnostic(
                    step,
                    "copy_async requires a full shared destination, read-only global input and matching 1D extent",
                ));
            }
        }
        let safe = match op {
            TensorOp::IndexMul => (0..rank - 1).any(|axis| domain.row(id, axis, false)),
            TensorOp::IndexAdd => {
                (0..rank - 1).any(|axis| domain.linear(id, axis, false))
                    || grouped && proofs[id]
                    || cycle.is_some_and(|c| c.increment == id)
            }
            TensorOp::IndexSub => domain.remaining(id) || domain.last(id) || domain.reverse(id),
            _ => true,
        };
        if !safe {
            return Err(Diagnostic::new(
                "OverflowError",
                step.pos,
                "unproven SIMT arithmetic requires explicit wrapping",
            )
            .in_file(&step.source));
        }
        if *op == TensorOp::SimtStore
            && let Some(p) = params.iter().position(|&v| v == origin(steps, args[0]))
            && let Some(i) = sig.outputs.iter().position(|&v| v == p)
        {
            let mode = domain
                .output(args[1])
                .filter(|mode| grouped || *mode == SimtDomain::Element)
                .ok_or_else(|| {
                    diagnostic(
                        step,
                        "SIMT output subscript must identify one element, warp or block",
                    )
                })?;
            if domains[i].replace(mode).is_some_and(|old| old != mode) {
                return Err(diagnostic(
                    step,
                    "SIMT output cannot mix different writer domains",
                ));
            }
        }
    }
    // Keep an unwritten output subject to the normal per-element obligation.
    // Report duplicate stores at their source before reporting missing stores.
    sig.domains = domains
        .into_iter()
        .map(|d| d.unwrap_or(SimtDomain::Element))
        .collect();

    let control = control::Control::new(body, &order, &edges, &collectives, !shared.is_empty());
    for schedule in control.schedules(steps, &order, &edges) {
        let order = &schedule.order;
        let rounds = shared_rounds(steps, order, &accesses, &shared)?;

        // Each flag describes the possible write counts at a point in the CFG.
        // Merge by union. For collectives enumerate local thread identities, but
        // keep the block number and the input values symbolic across the grid.
        const FRESH: u8 = 1;
        const WRITTEN: u8 = 2;
        let first_op = outputs + rounds.per_warp.len();
        let slots = (first_op + collectives.len()).max(1);
        let threads = if grouped { domain.width } else { 1 };
        let mut writers = vec![vec![0; threads.div_ceil(WARP)]; first_op];
        for t in 0..threads {
            let mut totals = vec![0; first_op];
            for lane in 0..(1 << sig.extents.len()) {
                let active = lane == (1 << sig.extents.len()) - 1;
                let mut states = vec![vec![0u8; slots]; body.blocks.len()];
                states[0].fill(FRESH);
                let mut finished = vec![0; slots];
                for &b in order {
                    let mut state = states[b].clone();
                    if state[0] == 0 {
                        continue;
                    }
                    for &(id, site) in &accesses[b] {
                        let step = &steps[id];
                        let fail = |why| diagnostic(step, why);
                        if let Some(site) = site {
                            state[first_op + site] = WRITTEN;
                            continue;
                        }
                        let Instruction::Apply(Operator::Tensor(op), args) = &step.instruction
                        else {
                            unreachable!()
                        };
                        let base = origin(steps, args[0]);
                        let store = matches!(op, TensorOp::SimtStore | TensorOp::CopyAsync);
                        if let Some(k) = rounds.access[id] {
                            let partial = rounds.per_warp[k];
                            if store {
                                let own = if partial {
                                    coordinate(steps, args[1], TensorOp::WarpId)
                                } else {
                                    domain.local(args[1])
                                };
                                if state[outputs + k] != FRESH || !own {
                                    return Err(fail(
                                        "shared stores require one thread_idx or warp_id write per slot before barrier",
                                    ));
                                }
                                state[outputs + k] = WRITTEN;
                            } else {
                                let valid = if partial {
                                    matches!(domain.at(args[1]),Instruction::Literal(Value::I64(i)) if (0..domain.width.div_ceil(WARP) as i64).contains(i))
                                } else if let Some(mask) = sync_mask {
                                    domain.local(args[1]) || domain.synced_peer(args[1], mask)?
                                } else {
                                    domain.local(args[1]) || active && domain.reverse(args[1])
                                };
                                if !valid
                                    || warp_sync
                                        .is_some_and(|(site, _)| state[first_op + site] != WRITTEN)
                                {
                                    return Err(fail(
                                        "shared read requires a barrier and a proven in-bounds subscript",
                                    ));
                                }
                            }
                            continue;
                        }
                        let p = params
                            .iter()
                            .position(|&v| v == base)
                            .ok_or_else(|| fail("SIMT requires an entry buffer"))?;
                        let out = sig.outputs.iter().position(|&v| v == p);
                        if store != out.is_some() {
                            return Err(fail(
                                "SIMT may read only input tensors and write only the mut outputs",
                            ));
                        }
                        if !store && !domain.index(args[1]) {
                            return Err(fail(
                                "SIMT input subscript must be a row-major global index with x fastest",
                            ));
                        }
                        if !active && out.is_none_or(|i| sig.domains[i] == SimtDomain::Element) {
                            return Err(fail("SIMT access must be guarded by i < n on every axis"));
                        }
                        if let Some(i) = out {
                            if state[i] != FRESH {
                                return Err(fail("SIMT requires a single store per output"));
                            }
                            state[i] = WRITTEN;
                        }
                    }
                    if edges[b].is_empty() {
                        for (dst, s) in finished.iter_mut().zip(&state) {
                            *dst |= s;
                        }
                    }
                    for &(to, test) in &edges[b] {
                        if let Some((condition, yes)) = test {
                            let taken =
                                if let Some(choice) = schedule.choices[origin(steps, condition)] {
                                    Some(choice)
                                } else if let Some((axis, _)) = domain.guard(condition) {
                                    Some(lane & (1 << axis) != 0)
                                } else if grouped {
                                    domain.branch(condition, t)
                                } else {
                                    None
                                };
                            if taken.is_some_and(|result| result != yes) {
                                continue;
                            }
                        }
                        for (dst, s) in states[to].iter_mut().zip(&state) {
                            *dst |= s;
                        }
                    }
                }
                for (k, &(id, op)) in collectives.iter().enumerate() {
                    if !schedule.live[steps[id].block] {
                        continue;
                    }
                    let expected = groups::participant(op, t, threads)
                        .map_err(|why| diagnostic(&steps[id], why))?;
                    let visits = finished[first_op + k];
                    if expected && control.divergence[k].is_none() {
                        continue;
                    }
                    if visits != if expected { WRITTEN } else { FRESH } {
                        let name = match op {
                            TensorOp::ShuffleXor(..) => "shuffle_xor",
                            TensorOp::ShuffleUp(..) => "shuffle_up",
                            TensorOp::WarpBroadcast(..) => "warp.broadcast",
                            TensorOp::WarpPrefix(_) => "warp.prefix_sum",
                            TensorOp::ShuffleDown(..) => "shuffle_down",
                            TensorOp::WarpSum => "warp.sum",
                            TensorOp::BlockSum => "block.sum",
                            TensorOp::BlockPrefix(_) => "block.prefix_sum",
                            TensorOp::BlockBroadcast(_) => "block.broadcast",
                            TensorOp::SyncWarp(_) => "syncwarp",
                            TensorOp::Shared(..) => "shared allocation",
                            _ => "barrier",
                        };
                        let detail = control.divergence[k]
                            .and_then(|cond| domain.diverging_threads(cond, width))
                            .unwrap_or_else(|| format!("at thread {t}"));
                        return Err(diagnostic(
                            &steps[id],
                            format!("gpu.{name} participation mismatch {detail}"),
                        ));
                    }
                }
                if active
                    && sig
                        .domains
                        .iter()
                        .zip(&finished)
                        .any(|(mode, &s)| *mode == SimtDomain::Element && s != WRITTEN)
                {
                    return Err(error("every active SIMT thread must write its output"));
                }
                for (dst, s) in totals.iter_mut().zip(&finished) {
                    *dst |= s;
                }
            }
            for (k, &written) in totals.iter().enumerate() {
                let mode = if k < outputs {
                    sig.domains[k]
                } else if rounds.per_warp[k - outputs] {
                    SimtDomain::Warp
                } else {
                    let needed = sync_mask.is_none_or(|m| m == 0 || m & (1 << (t % WARP)) != 0);
                    if written != if needed { WRITTEN } else { FRESH } {
                        return Err(error(
                            "participating lanes must initialize their shared slots before the barrier",
                        ));
                    }
                    continue;
                };
                let slot = match mode {
                    SimtDomain::Block => 0,
                    SimtDomain::Warp => t / WARP,
                    _ => continue,
                };
                if written == WRITTEN {
                    writers[k][slot] += 1;
                } else if written != FRESH {
                    return Err(error(
                        "a group writer must be independent of data and tail guards",
                    ));
                }
            }
        }
        for (k, counts) in writers.iter().enumerate() {
            let mode = if k < outputs {
                sig.domains[k]
            } else if rounds.per_warp[k - outputs] {
                SimtDomain::Warp
            } else {
                continue;
            };
            let valid = match mode {
                SimtDomain::Warp => counts.iter().all(|&n| n == 1),
                SimtDomain::Block => counts[0] == 1,
                _ => true,
            };
            if !valid {
                return Err(error("each warp or block slot requires exactly one writer"));
            }
        }
    }
    // Keep range facts local to this device instance. The launch signature
    // only records whether the kernel needs a shared overflow status word.
    for (step, safe) in body.steps.iter_mut().zip(proofs) {
        step.proven_safe |= safe;
    }
    Ok((offsets, sums))
}
