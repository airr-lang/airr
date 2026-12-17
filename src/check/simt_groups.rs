//! Static facts about the local thread and the result slots of a collective.
//! Block indices and kernel arguments are deliberately unknown.
use super::*;

pub(super) fn group_op(op: &TensorOp) -> bool {
    use TensorOp::*;
    matches!(
        op,
        WarpId
            | LaneId
            | WarpSize
            | WarpSum
            | BlockSum
            | BlockPrefix(_)
            | BlockBroadcast(_)
            | WarpPrefix(_)
            | WarpBroadcast(..)
            | ShuffleUp(..)
            | ShuffleDown(..)
            | ShuffleXor(..)
            | SyncWarp(_)
    )
}

pub(super) fn participant(op: &TensorOp, t: usize, width: usize) -> Result<bool, &'static str> {
    use TensorOp::*;
    let lane = t % WARP;
    let size = (width - (t - lane)).min(WARP);
    let (mask, source) = match *op {
        BlockBroadcast(src) if src as usize >= width => {
            return Err("block.broadcast source must be less than block_dim");
        }
        WarpBroadcast(src, m) => (m, src as usize),
        ShuffleUp(d, m) => (m, lane.checked_sub(d as usize).unwrap_or(lane)),
        ShuffleDown(d, m) => (
            m,
            if lane + (d as usize) < size {
                lane + d as usize
            } else {
                lane
            },
        ),
        ShuffleXor(d, m) => (m, lane ^ d as usize),
        SyncWarp(m) => (m, lane),
        _ => return Ok(true),
    };
    let present = u32::MAX >> (WARP - size);
    if mask & !present != 0 {
        return Err("warp mask includes a lane missing from the partial warp");
    }
    let mask = if mask == 0 { present } else { mask };
    if mask & (1 << lane) == 0 {
        return Ok(false);
    }
    if mask & (1 << source) == 0 {
        return Err("warp source lane is outside the participation mask");
    }
    Ok(true)
}

impl Domain<'_> {
    fn local_value(&self, id: usize, t: usize, depth: usize) -> Option<i64> {
        if depth == 0 {
            return None;
        }
        if self.local(id) {
            return Some(t as i64);
        }
        let value = |x| self.local_value(x, t, depth - 1);
        match self.at(id) {
            Instruction::Literal(Value::I64(n)) => Some(*n),
            Instruction::Apply(Operator::Tensor(op), _) => Some(match op {
                TensorOp::WarpSize => WARP,
                TensorOp::WarpId => t / WARP,
                TensorOp::LaneId => t % WARP,
                TensorOp::BlockDim(axis) => *self.block.get(*axis)?,
                TensorOp::ThreadIdx(axis) => {
                    let stride = self.block[..*axis].iter().product::<usize>();
                    t / stride % self.block[*axis]
                }
                _ => return None,
            } as i64),
            Instruction::Apply(Operator::Sub, a) => value(a[0])?.checked_sub(value(a[1])?),
            _ => None,
        }
    }

    pub(super) fn branch(&self, id: usize, t: usize) -> Option<bool> {
        let Instruction::Apply(op, args) = self.at(id) else {
            return None;
        };
        let [a, b] = args.as_slice() else { return None };
        let a = self.local_value(*a, t, 8)?;
        let b = self.local_value(*b, t, 8)?;
        Some(match op {
            Operator::Eq => a == b,
            Operator::Ne => a != b,
            Operator::Lt => a < b,
            Operator::Le => a <= b,
            Operator::Gt => a > b,
            Operator::Ge => a >= b,
            _ => return None,
        })
    }

    pub(super) fn output(&self, index: usize) -> Option<SimtDomain> {
        if self.index(index) {
            return Some(SimtDomain::Element);
        }
        if self.local(index) {
            return Some(SimtDomain::Local);
        }
        // A single block_idx(0) would alias distinct rows or planes.
        if self.limits.len() != 1 {
            return None;
        }
        let block = |id| coordinate(self.steps, id, TensorOp::BlockIdx(0));
        if block(index) {
            return Some(SimtDomain::Block);
        }
        let Instruction::Apply(Operator::Add, args) = self.at(index) else {
            return None;
        };
        let Instruction::Apply(Operator::Mul, factors) = self.at(args[0]) else {
            return None;
        };
        let stride =
            |k| self.constant(factors[k], self.width.div_ceil(WARP)) && block(factors[1 - k]);
        ((stride(0) || stride(1)) && coordinate(self.steps, args[1], TensorOp::WarpId))
            .then_some(SimtDomain::Warp)
    }

    pub(super) fn synced_peer(&self, id: usize, mask: u32) -> Result<bool, Diagnostic> {
        let Instruction::Apply(Operator::Tensor(op), args) = self.at(id) else {
            return Ok(false);
        };
        let (source, name) = match op {
            TensorOp::ShuffleXor(_, m) => (*m, "shuffle_xor"),
            TensorOp::ShuffleUp(_, m) => (*m, "shuffle_up"),
            TensorOp::ShuffleDown(_, m) => (*m, "shuffle_down"),
            TensorOp::WarpBroadcast(_, m) => (*m, "broadcast"),
            _ => return Ok(false),
        };
        let effective = |m| {
            if m == 0 {
                u32::MAX >> (WARP - self.width.min(WARP))
            } else {
                m
            }
        };
        if effective(source) != effective(mask) {
            return Err(diagnostic(
                &self.steps[origin(self.steps, id)],
                format!("gpu.warp.{name} and syncwarp need matching masks for a shared read"),
            ));
        }
        Ok(self.local(args[0]))
    }
}

// Propagate conservative integer bounds through inlined helper joins,
// sums and shared memory. Only the individual collectives whose results
// might overflow need wide accumulation and a runtime check.
pub(super) fn integer_proofs(
    body: &Checked,
    order: &[usize],
    sig: &mut SimtSignature,
    sums: &mut Vec<SumBound>,
) -> Result<Vec<bool>, Diagnostic> {
    use Operator::*;
    use TensorOp::*;
    type Range = (i128, i128);
    const ANY: Range = (i64::MIN as i128, i64::MAX as i128);
    let merge = |old: &mut Option<Range>, (lo, hi): Range| {
        *old = Some(old.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))));
    };
    let steps = &body.steps;
    let width = sig.block_width;
    let mut by_block = vec![vec![]; body.blocks.len()];
    for (id, s) in steps.iter().enumerate() {
        by_block[s.block].push(id);
    }
    let mut range = vec![None; steps.len()];
    let mut shared = vec![None; steps.len()];
    let mut proven = vec![false; steps.len()];
    for &b in order {
        for &id in &by_block[b] {
            let step = &steps[id];
            let get = |i| {
                range[origin(steps, i)]
                    .filter(|(l, h)| l <= h)
                    .unwrap_or(ANY)
            };
            if let Instruction::Apply(Tensor(SimtStore), a) = &step.instruction {
                merge(&mut shared[origin(steps, a[0])], get(a[2]));
            }
            if step.ty != Ty::I64 {
                continue;
            }
            let bounds = match &step.instruction {
                Instruction::BlockArgument(_) | Instruction::Alias(_) => continue,
                Instruction::Literal(Value::I64(n)) => (*n as i128, *n as i128),
                Instruction::Apply(Tensor(op), a) => match op {
                    BlockIdx(_) => (0, i32::MAX as i128 - 1),
                    BlockDim(_) => (1, width as i128),
                    GlobalIdx(_) => (0, i32::MAX as i128 * width as i128 - 1),
                    ThreadIdx(_) => (0, width as i128 - 1),
                    WarpSize => (32, 32),
                    LaneId => (0, 31),
                    WarpId => (0, (width.div_ceil(WARP)) as i128 - 1),
                    BlockBroadcast(_) | WarpBroadcast(..) | ShuffleUp(..) | ShuffleDown(..)
                    | ShuffleXor(..) => get(a[0]),
                    SimtLoad => shared[origin(steps, a[0])].unwrap_or(ANY),
                    WarpSum | BlockSum | WarpPrefix(_) | BlockPrefix(_) => {
                        let size = if matches!(op, BlockSum | BlockPrefix(_)) {
                            width
                        } else {
                            width.min(WARP)
                        };
                        let exclusive = matches!(op, WarpPrefix(true) | BlockPrefix(true));
                        let terms = (size - usize::from(exclusive)) as i128;
                        let (lo, hi) = get(a[0]);
                        // The first group always has 'size' physical threads.
                        // Reject a guaranteed overflow even before device JIT.
                        if matches!(op, WarpSum | BlockSum)
                            && (lo * terms > ANY.1 || hi * terms < ANY.0)
                        {
                            return Err(Diagnostic::new(
                                "OverflowError",
                                step.pos,
                                "i64 collective sum is outside the representable range",
                            )
                            .in_file(&step.source));
                        }
                        // Prefixes and the last physical warp can be shorter.
                        let bounds = (lo.min(0) * terms, hi.max(0) * terms);
                        proven[id] = bounds.0 >= ANY.0 && bounds.1 <= ANY.1;
                        sig.check_overflow |= !proven[id];
                        if matches!(op, WarpSum | BlockSum) {
                            sums.push(SumBound {
                                input: a[0],
                                operation: id,
                                block: matches!(op, BlockSum),
                                width,
                                lo: lo as i64,
                                hi: hi as i64,
                                bits: if proven[id] { 64 } else { 128 },
                            });
                        }
                        bounds
                    }
                    IndexAdd => {
                        let (lo, hi) = get(a[0]);
                        let (l, h) = get(a[1]);
                        proven[id] = lo + l >= ANY.0 && hi + h <= ANY.1;
                        (lo + l, hi + h)
                    }
                    _ => ANY,
                },
                Instruction::Apply(op @ (Operator::Add | Sub | Mul), a) => {
                    crate::check::ranges::binary_bounds(op, get(a[0]), get(a[1]))
                }
                _ => ANY,
            };
            range[id] = Some((bounds.0.max(ANY.0), bounds.1.min(ANY.1)));
        }
        if let Some(Terminator::Jump { to, args }) = &body.blocks[b].end {
            for (&arg, &param) in args.iter().zip(&body.blocks[*to].arguments) {
                let from = range[origin(steps, arg)].unwrap_or(ANY);
                merge(&mut range[param], from);
            }
        }
    }
    Ok(proven)
}
