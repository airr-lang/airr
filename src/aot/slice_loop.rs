use crate::{
    check::{Checked, Instruction, Terminator},
    rewrites::Rewrites,
    value::{Operator, Ty, Value},
};
use std::collections::HashMap;

pub(super) struct SliceLoop {
    pub view: usize,
    pub index: usize,
    pub item: usize,
    pub body: usize,
    pub exit: usize,
}

/// Recover a forward slice traversal from checked control flow. The two
/// guards must be pure and have the same empty/exhausted continuation. The
/// body still computes every callback, carried value and checked operation.
pub(super) fn analyze(
    p: &Checked,
    rewrites: &Rewrites,
    live: &[bool],
) -> HashMap<usize, SliceLoop> {
    let op = |id: usize| {
        rewrites
            .instructions
            .get(&id)
            .unwrap_or(&p.steps[id].instruction)
    };
    let mut ops = vec![vec![]; p.blocks.len()];
    let mut uses = vec![0; p.steps.len()];
    for (id, s) in p
        .steps
        .iter()
        .enumerate()
        .filter(|(id, s)| live[*id] && !s.analysis_only)
    {
        if !matches!(op(id), Instruction::BlockArgument(_)) {
            ops[s.block].push(id);
        }
        for &arg in op(id).inputs() {
            uses[arg] += 1;
        }
    }
    let mut incoming = vec![0; p.blocks.len()];
    for b in &p.blocks {
        match b.end.as_ref().unwrap() {
            Terminator::Jump { to, args } => {
                incoming[*to] += 1;
                for &arg in args {
                    uses[arg] += 1;
                }
            }
            Terminator::Branch { yes, no, condition } => {
                incoming[*yes] += 1;
                incoming[*no] += 1;
                uses[*condition] += 1;
            }
            Terminator::Return => {
                for &arg in &p.outputs {
                    uses[arg] += 1;
                }
            }
            Terminator::Panic(message) => uses[*message] += 1,
        }
    }
    let empty_jump = |b: usize| match &p.blocks[b].end {
        Some(Terminator::Jump { to, args })
            if ops[b].is_empty() && p.blocks[b].arguments.is_empty() =>
        {
            Some((to, args))
        }
        _ => None,
    };
    let mut scans = HashMap::new();
    for (header, block) in p.blocks.iter().enumerate() {
        let Some(Terminator::Branch {
            condition,
            yes: bounds,
            no: exit,
        }) = &block.end
        else {
            continue;
        };
        let Some(Terminator::Branch {
            condition: in_bounds,
            yes: body,
            no: exhausted,
        }) = &p.blocks[*bounds].end
        else {
            continue;
        };
        let Some(Terminator::Jump { to, args: next }) = &p.blocks[*body].end else {
            continue;
        };
        if *to != header
            || incoming[*bounds] != 1
            || incoming[*body] != 1
            || (*exit != *exhausted
                && !(empty_jump(*exit).is_some() && empty_jump(*exit) == empty_jump(*exhausted)))
        {
            continue;
        }
        let ([zero, ge], [len, lt], [item, ..]) = (
            ops[header].as_slice(),
            ops[*bounds].as_slice(),
            ops[*body].as_slice(),
        ) else {
            continue;
        };
        let (
            Instruction::Literal(Value::I64(0)),
            Instruction::Apply(Operator::Ge, lower),
            Instruction::Apply(Operator::Length, vector),
            Instruction::Apply(Operator::Lt, upper),
            Instruction::Apply(Operator::Index, load),
        ) = (op(*zero), op(*ge), op(*len), op(*lt), op(*item))
        else {
            continue;
        };
        let (index, view) = (lower[0], vector[0]);
        // A conservatively carried view is invariant when the loop passes
        // exactly the same checked value on its only back edge.
        let invariant_view = p.steps[view].block != header
            || block
                .arguments
                .iter()
                .position(|&id| id == view)
                .is_some_and(|slot| next[slot] == view);
        if ge != condition
            || lt != in_bounds
            || lower[1] != *zero
            || upper != &[index, *len]
            || load != &[view, index]
            || p.steps[index].ty != Ty::I64
            || !super::columns::scalar_vector(&p.steps[view].ty)
            || !invariant_view
            || [*bounds, *body].contains(&p.steps[view].block)
            || [*zero, *ge, *len, *lt].iter().any(|&id| uses[id] != 1)
        {
            continue;
        }
        let Some(slot) = block.arguments.iter().position(|&id| id == index) else {
            continue;
        };
        let Instruction::Apply(Operator::Add, advance) = op(next[slot]) else {
            continue;
        };
        if advance[0] == index && matches!(op(advance[1]), Instruction::Literal(Value::I64(1))) {
            scans.insert(
                header,
                SliceLoop {
                    view,
                    index,
                    item: *item,
                    body: *body,
                    exit: *exit,
                },
            );
        }
    }
    scans
}
