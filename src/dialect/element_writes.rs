//! Replace a value-preserving update with a store only if the previous words of
//! a fresh allocation cannot be observed. Slice values alias their allocation.
use super::{Checked, Instruction, Operator, Terminator};
use std::collections::HashMap;

pub(super) fn specialize(program: &Checked, rewrites: &mut HashMap<usize, Instruction>) {
    for (id, step) in program.steps.iter().enumerate() {
        let Instruction::Apply(Operator::SetElement, args) = &step.instruction else {
            continue;
        };
        if unique_at_write(program, rewrites, id, args[0]) {
            rewrites.insert(id, Instruction::Apply(Operator::StoreElement, args.clone()));
        }
    }
}

fn unique_at_write(
    program: &Checked,
    rewrites: &HashMap<usize, Instruction>,
    write: usize,
    mut root: usize,
) -> bool {
    let instruction = |id: usize| rewrites.get(&id).unwrap_or(&program.steps[id].instruction);
    loop {
        match instruction(root) {
            Instruction::Alias(input) => root = *input,
            Instruction::Apply(Operator::Slice, args) => root = args[0],
            Instruction::Apply(
                Operator::Vector | Operator::Indices | Operator::Filled(_) | Operator::Repeat,
                _,
            ) if program.steps[root].block == 0 => break,
            _ => return false,
        }
    }

    let block = program.steps[write].block;
    let mut later = vec![false; program.blocks.len()];
    let mut work = vec![block];
    while let Some(at) = work.pop() {
        let mut visit = |next: usize| {
            if !std::mem::replace(&mut later[next], true) {
                work.push(next);
            }
        };
        match &program.blocks[at].end {
            Some(Terminator::Jump { to, .. }) => visit(*to),
            Some(Terminator::Branch { yes, no, .. }) => {
                visit(*yes);
                visit(*no);
            }
            _ => {}
        }
    }
    if later[block] {
        return false;
    }
    let mut alias = vec![false; program.steps.len()];
    alias[root] = true;
    for (id, step) in program.steps.iter().enumerate().skip(root + 1) {
        if id == write {
            continue;
        }
        match instruction(id) {
            Instruction::Alias(input) => alias[id] = alias[*input],
            Instruction::Apply(Operator::Slice, args) => alias[id] = alias[args[0]],
            Instruction::Apply(op, args) if args.iter().any(|&a| alias[a]) => {
                match op {
                    Operator::Length => {}
                    Operator::Index
                        if !(later[step.block] || (step.block == block && id > write)) => {}
                    // Publishing a record, closure, prefix or call operand can
                    // retain the input. Preserve it even for a use before the store.
                    _ => return false,
                }
            }
            _ => {}
        }
    }
    if program.outputs.iter().any(|&id| alias[id]) {
        return false;
    }
    // A branch can pass its old value into an unused join parameter. A live
    // parameter may carry an old snapshot, including through a loop backedge.
    let mut used = vec![false; program.steps.len()];
    for id in 0..program.steps.len() {
        match instruction(id) {
            Instruction::Apply(_, args) => {
                for &arg in args {
                    used[arg] = true;
                }
            }
            Instruction::Alias(arg) => used[*arg] = true,
            _ => {}
        }
    }
    for b in &program.blocks {
        match &b.end {
            Some(Terminator::Jump { args, .. }) => {
                for &arg in args {
                    used[arg] = true;
                }
            }
            Some(Terminator::Branch { condition, .. }) => used[*condition] = true,
            _ => {}
        }
    }
    for &arg in &program.outputs {
        used[arg] = true;
    }
    !program.blocks.iter().any(|b| matches!(&b.end, Some(Terminator::Jump { to, args })
        if args.iter().zip(&program.blocks[*to].arguments).any(|(&arg, &param)| alias[arg] && used[param])))
}
