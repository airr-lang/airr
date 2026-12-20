//! Track last uses on the checked control-flow graph. The interpreter sees
//! all instructions, while code generation can supply a rewritten live subset.
use super::{Checked, Instruction, Terminator};
use crate::value::{BigOp, HashOp, Operator};
use std::collections::HashSet;

/// A Vec can move into an append or a block argument on its last use. A use
/// reachable on a loop backedge counts until the definition executes again.
#[derive(Default)]
pub(crate) struct LastUses {
    steps: HashSet<(usize, usize)>,
    edges: HashSet<(usize, usize)>,
    unused_params: HashSet<usize>,
}

impl LastUses {
    pub(crate) fn analyze<'a>(
        p: &'a Checked,
        instruction: impl Fn(usize) -> Option<&'a Instruction>,
        borrowed: &HashSet<usize>,
    ) -> Self {
        let mut moves = Self::default();
        let mut blocks = vec![vec![]; p.blocks.len()];
        let mut predecessors = vec![vec![]; p.blocks.len()];
        let mut exits = vec![HashSet::new(); p.blocks.len()];
        let mut work = vec![];
        // A Rust call may retain a string loan beyond its direct SSA use.
        let string_moves = !p.steps.iter().any(|s| {
            matches!(&s.instruction, Instruction::RustCall(f, _) if
                f.retain_str_inputs || f.signature.as_ref().is_ok_and(|sig|
                    sig.output.is_str_view() || sig.output.record().is_some()))
        });
        // A match arm may return its accumulator and pass the same value as
        // a local. Only one destination is read when the match result is discarded.
        let mut used: HashSet<_> = p
            .outputs
            .iter()
            .copied()
            .chain(borrowed.iter().copied())
            .collect();
        for block in &p.blocks {
            match &block.end {
                Some(Terminator::Jump { args, .. }) => used.extend(args),
                Some(Terminator::Branch { condition, .. } | Terminator::Panic(condition)) => {
                    used.insert(*condition);
                }
                _ => {}
            }
            if let Some(c) = block.chunks_loop {
                used.extend([c.source, c.offset, c.width]);
            }
        }
        let movable = |i: usize| {
            use crate::value::Ty;
            !borrowed.contains(&i)
                && (matches!(
                    p.steps[i].ty,
                    Ty::Hash(_) | Ty::Vector(_) | Ty::ByteView | Ty::BigInt
                ) || matches!(p.steps[i].instruction,
                    Instruction::Apply(Operator::Hash(HashOp::SetInsert | HashOp::SetRemove), _))
                    || p.steps[i].ty.tensor_parts().is_some() || string_moves && p.steps[i].ty == Ty::String)
        };
        for (i, step) in p.steps.iter().enumerate() {
            let Some(op) = instruction(i) else { continue };
            used.extend(op.inputs());
            used.extend(step.instruction.inputs());
            blocks[step.block].push((i, op));
            work.extend(
                op.inputs()
                    .iter()
                    .filter(|&&a| movable(a))
                    .map(|&a| (step.block, a)),
            );
        }
        moves.unused_params = p
            .blocks
            .iter()
            .skip(1)
            .flat_map(|b| b.arguments.iter().copied())
            .filter(|id| !used.contains(id))
            .collect();
        let mut edge_inputs = vec![vec![]; p.blocks.len()];
        for (b, block) in p.blocks.iter().enumerate() {
            match block.end.as_ref().unwrap() {
                Terminator::Jump { to, args } => {
                    predecessors[*to].push(b);
                    for (&arg, &dest) in args.iter().zip(&p.blocks[*to].arguments) {
                        if movable(arg) && !moves.unused_params.contains(&dest) {
                            edge_inputs[b].push(arg);
                            work.push((b, arg));
                        }
                    }
                }
                Terminator::Branch { yes, no, .. } => {
                    predecessors[*yes].push(b);
                    predecessors[*no].push(b);
                }
                Terminator::Return => {
                    work.extend(p.outputs.iter().filter(|&&a| movable(a)).map(|&a| (b, a)))
                }
                Terminator::Panic(_) => {}
            }
        }
        while let Some((b, id)) = work.pop() {
            if p.steps[id].block != b {
                for &pred in &predecessors[b] {
                    if exits[pred].insert(id) {
                        work.push((pred, id));
                    }
                }
            }
        }
        for (b, (steps, mut later)) in blocks.into_iter().zip(exits).enumerate() {
            if matches!(p.blocks[b].end, Some(Terminator::Jump { .. })) {
                for &arg in edge_inputs[b].iter().rev() {
                    if later.insert(arg) {
                        moves.edges.insert((b, arg));
                    } else {
                        // A simultaneous assignment may copy one Vec to two parameters.
                        moves.edges.remove(&(b, arg));
                    }
                }
            } else if matches!(p.blocks[b].end, Some(Terminator::Return)) {
                later.extend(p.outputs.iter().copied());
            }
            for (id, op) in steps.into_iter().rev() {
                let args = op.inputs();
                if let Instruction::RustCall(f, ids) = op
                    && let Ok(sig) = &f.signature
                {
                    let path_input = f.path.starts_with("::std::")
                        && (f.path.ends_with("::Path::new")
                            || f.path.ends_with("::Path::parent")
                            || f.path.ends_with("::Path::file_name"));
                    for ((_, ty), &input) in sig.inputs.iter().zip(ids) {
                        if (ty.writable()
                            || path_input
                            || matches!(ty, crate::rust_crates::RustType::String))
                            && movable(input)
                            && !later.contains(&input)
                            && ids.iter().filter(|&&id| id == input).count() == 1
                        {
                            moves.steps.insert((id, input));
                        }
                    }
                } else if matches!(
                    op,
                    Instruction::Alias(_)
                        | Instruction::Apply(
                            Operator::Append
                                | Operator::Field(_)
                                | Operator::AsBytes
                                | Operator::Slice
                                | Operator::SetElement
                                | Operator::StoreElement
                                | Operator::SetRange
                                | Operator::ExtendPrefix
                                | Operator::ReserveHint
                                | Operator::Hash(HashOp::Rebind | HashOp::Remove | HashOp::SetRemove | HashOp::SetInsert),
                            _
                        )
                ) && movable(args[0])
                    && !later.contains(&args[0])
                {
                    moves.steps.insert((id, args[0]));
                } else if matches!(op, Instruction::Apply(Operator::Paste0, _))
                    && let Some((&first, rest)) = args.split_first()
                    && movable(first)
                    && !rest.contains(&first)
                    && !later.contains(&first)
                {
                    moves.steps.insert((id, first));
                } else if matches!(
                    op,
                    Instruction::Apply(
                        Operator::Construct(_)
                            | Operator::Closure(_)
                            | Operator::Variant(..)
                            | Operator::Hash(HashOp::Put | HashOp::Replace | HashOp::Ensure)
                            | Operator::Big(BigOp::Add | BigOp::Sub | BigOp::Mul | BigOp::Neg),
                        _
                    )
                ) {
                    for &arg in args.iter().rev().filter(|&&a| movable(a)) {
                        if later.insert(arg) {
                            moves.steps.insert((id, arg));
                        } else {
                            moves.steps.remove(&(id, arg));
                        }
                    }
                }
                later.extend(args.iter().filter(|&&a| movable(a)).copied());
            }
        }
        moves
    }

    pub(crate) fn step(&self, id: usize, input: usize) -> bool {
        self.steps.contains(&(id, input))
    }

    pub(crate) fn edge(&self, block: usize, input: usize) -> bool {
        self.edges.contains(&(block, input))
    }

    pub(crate) fn unused_param(&self, id: usize) -> bool {
        self.unused_params.contains(&id)
    }
}
