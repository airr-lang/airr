//! Recover structured regions from checked AirR edges. Only Tile values
//! cross these regions. Loads dominate them and the sole store postdominates
//! them, so a zero-trip loop or untaken arm cannot change the access trace.
use super::*;
use crate::check::Terminator;

pub(super) enum Action {
    Step(usize),
    Forward {
        dst: usize,
        src: usize,
    },
    Bind {
        dst: usize,
        op: TileFn,
        inputs: Vec<usize>,
    },
}

fn one_tile(
    body: &Checked,
    block: usize,
    skip: impl Fn(usize) -> bool,
    pos: Position,
) -> Result<usize, Diagnostic> {
    let bad = || {
        Diagnostic::new(
            "TileError",
            pos,
            "Tile control flow must carry one block value",
        )
    };
    let mut slot = None;
    for (i, &id) in body.blocks[block].arguments.iter().enumerate() {
        let ty = &body.steps[id].ty;
        // The ownership checker also threads drop flags through joins.
        if skip(i) || matches!(ty, Ty::Bool | Ty::Null) {
            continue;
        }
        if ty.tensor_parts().is_none() || slot.replace(i).is_some() {
            return Err(bad());
        }
    }
    slot.ok_or_else(bad)
}

pub(super) fn actions(
    body: &Checked,
    start: usize,
    pos: Position,
) -> Result<Vec<Action>, Diagnostic> {
    use Action::*;
    let steps = &body.steps;
    if body.blocks.len() == 1 {
        return Ok((start..steps.len()).map(Step).collect());
    }
    let fail = |why| Diagnostic::new("TileError", pos, why);
    let invalid = || fail("expected a single-body Tile range loop or a block-uniform if");
    let arg = |v| origin(steps, v);
    let int = |v| match steps[arg(v)].instruction {
        Instruction::Literal(Value::I64(n)) => Some(n),
        _ => None,
    };
    let bound = |v| {
        int(v)
            .filter(|n| n.unsigned_abs() <= 1 << 24)
            .map(|n| n as i32)
            .ok_or_else(|| {
                fail("Tile range requires constant bounds in the exact f32 integer range")
            })
    };
    let parameter = body.blocks[0]
        .arguments
        .iter()
        .copied()
        .find(|&v| steps[v].ty == Ty::I64);
    let upper = |v| {
        if Some(arg(v)) == parameter {
            Ok(None)
        } else {
            bound(v).map(Some)
        }
    };
    let jump = |b: usize| match &body.blocks[b].end {
        Some(Terminator::Jump { to, args }) => Ok((*to, args.as_slice())),
        _ => Err(invalid()),
    };
    let mut by_block = vec![vec![]; body.blocks.len()];
    for (i, s) in steps.iter().enumerate() {
        by_block[s.block].push(i);
        if matches!(
            s.instruction,
            Instruction::Apply(
                Operator::Tensor(TensorOp::TileStore | TensorOp::TileScatter(_)),
                _
            )
        ) && !matches!(body.blocks[s.block].end, Some(Terminator::Return))
        {
            return Err(fail(
                "Tile control flow requires one unconditional final store",
            ));
        }
    }
    let mut actions = vec![];
    let mut current = 0;
    let append = |out: &mut Vec<_>, b: usize, skip: Option<usize>| {
        out.extend(
            by_block[b]
                .iter()
                .copied()
                .filter(|&v| Some(v) != skip)
                .map(Step),
        );
    };
    loop {
        let block = &body.blocks[current];
        match &block.end {
            Some(Terminator::Return) => {
                append(&mut actions, current, None);
                break;
            }
            Some(Terminator::Jump { to, args }) if *to > current => {
                let header = *to;
                let params = &body.blocks[header].arguments;
                let (latch, exit, item, cursor, lo, hi, skip) = if let Some(r) = block.range_loop {
                    // RangeLoop is the same checked std Range<i64> iterator
                    // used by native AOT. Skip only its internal next() CFG.
                    if r.header != header || !(header < r.body && r.body < r.exit) {
                        return Err(invalid());
                    }
                    let (&initial, carried) = args.split_last().ok_or_else(invalid)?;
                    let Instruction::Apply(Operator::Construct(_), fields) =
                        &steps[arg(initial)].instruction
                    else {
                        return Err(invalid());
                    };
                    let &[lo, hi] = fields.as_slice() else {
                        return Err(invalid());
                    };
                    (
                        r.body,
                        r.exit,
                        r.item,
                        carried.len(),
                        bound(lo)?,
                        upper(hi)?,
                        r.item,
                    )
                } else {
                    let Some(Terminator::Branch { condition, yes, no }) = body.blocks[header].end
                    else {
                        return Err(invalid());
                    };
                    let bad =
                        || fail("Tile while requires an i64 counter, < limit and unit increment");
                    let Instruction::Apply(Operator::Lt, test) = &steps[arg(condition)].instruction
                    else {
                        return Err(bad());
                    };
                    let item = arg(test[0]);
                    let slot = params.iter().position(|&id| id == item).ok_or_else(bad)?;
                    if steps[item].ty != Ty::I64
                        || by_block[header].iter().any(|&v| {
                            v != arg(condition)
                                && !matches!(
                                    steps[v].instruction,
                                    Instruction::BlockArgument(_)
                                        | Instruction::Alias(_)
                                        | Instruction::Literal(_)
                                )
                        })
                    {
                        return Err(bad());
                    }
                    let update = arg(jump(yes)?.1.get(slot).copied().ok_or_else(bad)?);
                    let Instruction::Apply(Operator::Add, inc) = &steps[update].instruction else {
                        return Err(bad());
                    };
                    if arg(inc[0]) != item || int(inc[1]) != Some(1) || steps[update].block != yes {
                        return Err(bad());
                    }
                    (
                        yes,
                        no,
                        item,
                        slot,
                        bound(args[slot])?,
                        upper(test[1])?,
                        update,
                    )
                };
                let (back, next) = jump(latch)?;
                if back != header
                    || exit <= current
                    || params.len() != args.len()
                    || params.len() != next.len()
                {
                    return Err(invalid());
                }
                // The ownership checker conservatively passes call arguments
                // through the header. Only an unchanged SSA value on the
                // back edge can keep its preheader binding.
                let invariant = |i: usize| i != cursor && arg(next[i]) == params[i];
                let slot = one_tile(
                    body,
                    header,
                    |i| i == cursor || invariant(i),
                    steps[item].pos,
                )?;
                let carry = params[slot];
                append(&mut actions, current, None);
                for (i, &dst) in params.iter().enumerate() {
                    if invariant(i) && !matches!(steps[dst].ty, Ty::Bool | Ty::Null) {
                        actions.push(Forward { dst, src: args[i] });
                    }
                }
                actions.push(Bind {
                    dst: carry,
                    op: hi.map_or(TileFn::ForBound(lo), |hi| TileFn::For(lo, hi)),
                    inputs: vec![args[slot]],
                });
                actions.push(Bind {
                    dst: item,
                    op: TileFn::Iteration,
                    inputs: vec![carry],
                });
                append(&mut actions, latch, Some(skip));
                actions.push(Bind {
                    dst: carry,
                    op: TileFn::Next,
                    inputs: vec![carry, next[slot]],
                });
                if block.range_loop.is_none() {
                    // In a while loop the counter is also live after exit.
                    actions.push(Bind {
                        dst: item,
                        op: TileFn::Bits((lo.max(hi.unwrap_or(lo)) as f32).to_bits()),
                        inputs: vec![],
                    });
                    if hi.is_none() {
                        actions.push(Bind {
                            dst: item,
                            op: TileFn::Max,
                            inputs: vec![item, parameter.unwrap()],
                        });
                    }
                }
                current = exit;
            }
            Some(Terminator::Branch { condition, yes, no }) => {
                let cond = arg(*condition);
                let bad = || {
                    Diagnostic::new(
                        "TileError",
                        steps[cond].pos,
                        "Tile if requires tile.id(axis) < constant",
                    )
                };
                let Instruction::Apply(Operator::Lt, test) = &steps[cond].instruction else {
                    return Err(bad());
                };
                let axis = matrix::block_axis(steps, test[0]).ok_or_else(bad)?;
                let predicate = if Some(arg(test[1])) == parameter {
                    TileFn::IfBlockBound(axis)
                } else {
                    TileFn::IfBlock(axis, int(test[1]).ok_or_else(bad)?)
                };
                let (join, left) = jump(*yes)?;
                let (other, right) = jump(*no)?;
                if join != other
                    || join <= current
                    || left.len() != right.len()
                    || left.len() != body.blocks[join].arguments.len()
                    || steps[cond].block != current
                {
                    return Err(invalid());
                }
                let slot = one_tile(body, join, |_| false, steps[cond].pos)?;
                let dst = body.blocks[join].arguments[slot];
                append(&mut actions, current, Some(cond));
                actions.push(Bind {
                    dst: cond,
                    op: predicate,
                    inputs: vec![],
                });
                append(&mut actions, *yes, None);
                actions.push(Bind {
                    dst: cond,
                    op: TileFn::Else,
                    inputs: vec![cond, left[slot]],
                });
                append(&mut actions, *no, None);
                actions.push(Bind {
                    dst,
                    op: TileFn::EndIf,
                    inputs: vec![cond, right[slot]],
                });
                current = join;
            }
            _ => return Err(invalid()),
        }
    }
    Ok(actions)
}
