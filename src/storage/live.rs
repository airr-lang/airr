use crate::{
    check::{Checked, Instruction, LastUses, Terminator},
    rewrites::Rewrites,
    value::{BigOp, HashOp, Operator},
};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub(crate) struct VecMoves {
    last: LastUses,
    owners: HashMap<usize, usize>,
}

impl VecMoves {
    pub fn analyze(
        p: &Checked,
        rewrites: &mut Rewrites,
        live: &[bool],
        owned_vectors: bool,
        borrowed: &HashSet<usize>,
    ) -> Self {
        let last = LastUses::analyze(
            p,
            |i| {
                let step = &p.steps[i];
                (live[i] && !step.analysis_only)
                    .then(|| rewrites.instructions.get(&i).unwrap_or(&step.instruction))
            },
            borrowed,
        );
        let mut moves = Self {
            last,
            owners: HashMap::new(),
        };
        if owned_vectors {
            moves.coalesce(p, rewrites, live);
        }
        moves
    }

    /// Moves from a single allocation can share its Rust local, even across a
    /// loop. Reject a component with a copying edge or a second allocation:
    /// both versions might then be observed at the same time.
    fn coalesce(&mut self, p: &Checked, rewrites: &mut Rewrites, live: &[bool]) {
        if !crate::check::graph::entry_once(&p.blocks) {
            return;
        }
        let mut edges = HashMap::<usize, Vec<usize>>::new();
        let mut copies = HashSet::new();
        let mut link = |a, b, moves| {
            edges.entry(a).or_default().push(b);
            edges.entry(b).or_default().push(a);
            if !moves {
                copies.insert(b);
            }
        };
        let mut seeds = HashSet::new();
        let mut grows = vec![];
        for (id, step) in p
            .steps
            .iter()
            .enumerate()
            .filter(|(i, s)| live[*i] && !s.analysis_only && super::scalar_vector(&s.ty))
        {
            match rewrites.instructions.get(&id).unwrap_or(&step.instruction) {
                Instruction::Apply(Operator::Append | Operator::ReserveHint, args) => {
                    grows.push(id);
                    link(args[0], id, self.last.step(id, args[0]));
                }
                Instruction::Alias(input) => link(*input, id, self.last.step(id, *input)),
                Instruction::BlockArgument(_) => (),
                _ => {
                    seeds.insert(id);
                }
            }
        }
        for (b, block) in p.blocks.iter().enumerate() {
            if let Some(Terminator::Jump { to, args }) = &block.end {
                for (&from, &to) in args.iter().zip(&p.blocks[*to].arguments) {
                    if super::scalar_vector(&p.steps[from].ty) && !self.last.unused_param(to) {
                        link(from, to, self.last.edge(b, from));
                    }
                }
            }
        }
        let mut seen = HashSet::new();
        for id in grows {
            if !seen.insert(id) {
                continue;
            }
            let mut family = vec![id];
            let mut i = 0;
            while i < family.len() {
                for &next in &edges[&family[i]] {
                    if seen.insert(next) {
                        family.push(next);
                    }
                }
                i += 1;
            }
            let mut roots = family.iter().filter(|i| seeds.contains(i));
            if let Some(&root) = roots.next()
                && roots.next().is_none()
                && p.steps[root].block == 0
                && family.iter().all(|i| !copies.contains(i))
            {
                self.owners.extend(family.into_iter().map(|id| (id, root)));
            }
        }
        for (id, step) in p.steps.iter().enumerate() {
            let op = rewrites.instructions.get(&id).unwrap_or(&step.instruction);
            if let Instruction::Apply(op, args) = op
                && args
                    .iter()
                    .any(|a| self.owners.get(a).is_some_and(|root| root != a))
            {
                let args = args
                    .iter()
                    .map(|a| *self.owners.get(a).unwrap_or(a))
                    .collect();
                rewrites
                    .instructions
                    .insert(id, Instruction::Apply(op.clone(), args));
            }
        }
    }

    pub fn owner(&self, id: usize) -> Option<usize> {
        self.owners.get(&id).copied()
    }

    pub fn unused_param(&self, id: usize) -> bool {
        self.last.unused_param(id)
    }

    pub fn step(&self, id: usize, input: usize) -> bool {
        self.last.step(id, input)
    }

    pub fn edge(&self, block: usize, input: usize) -> bool {
        self.last.edge(block, input)
    }
}

/// Only block parameters and values read in another block need an outer Rust local.
pub(crate) fn outer_locals(program: &Checked, rewrites: &Rewrites) -> Vec<bool> {
    let mut outer = vec![false; program.steps.len()];
    let mut read = |id: usize, block| outer[id] |= program.steps[id].block != block;
    for (id, step) in program.steps.iter().enumerate() {
        for &arg in rewrites
            .instructions
            .get(&id)
            .unwrap_or(&step.instruction)
            .inputs()
        {
            read(arg, step.block);
        }
    }
    for (id, block) in program.blocks.iter().enumerate() {
        let args = match &block.end {
            Some(Terminator::Jump { args, .. }) => args.as_slice(),
            Some(Terminator::Branch { condition, .. }) => std::slice::from_ref(condition),
            Some(Terminator::Return) => &program.outputs,
            Some(Terminator::Panic(message)) => std::slice::from_ref(message),
            None => continue,
        };
        for &arg in args {
            read(arg, id);
        }
    }
    for block in &program.blocks {
        for &arg in &block.arguments {
            outer[arg] = true;
        }
    }
    outer
}

/// Remove unused SSA temporaries that only package values. A checked operation
/// that could fail or have side effects remains live even when its result dies.
pub(crate) fn values(program: &Checked, rewrites: &Rewrites) -> Vec<bool> {
    use Operator::*;
    let mut live = vec![false; program.steps.len()];
    for &id in &program.outputs {
        live[id] = true;
    }
    for block in &program.blocks {
        match &block.end {
            Some(Terminator::Jump { args, .. }) => {
                for &id in args {
                    live[id] = true;
                }
            }
            Some(Terminator::Branch { condition, .. }) => live[*condition] = true,
            Some(Terminator::Panic(message)) => live[*message] = true,
            _ => (),
        }
    }
    for (id, step) in program
        .steps
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, s)| !s.analysis_only)
    {
        let op = rewrites.instructions.get(&id).unwrap_or(&step.instruction);
        live[id] |= !matches!(
            op,
            Instruction::Alias(_)
                | Instruction::Literal(_)
                | Instruction::Apply(
                    Construct(_)
                        | Big(BigOp::FromInt)
                        | Closure(_)
                        | Variant(..)
                        | Discriminant
                        | Payload(..)
                        | Field(_)
                        | Capture(_)
                        | Hash(HashOp::Entry(..)),
                    _
                )
        );
        if live[id] {
            for &input in op.inputs() {
                live[input] = true;
            }
        }
    }
    // The Rust for binds the item and drives next(). Carried arguments precede
    // the private cursor, so they remain available after the loop finishes.
    for range in program.blocks.iter().filter_map(|b| b.range_loop) {
        let cursor = program.blocks[range.header].arguments.last().unwrap();
        live[*cursor..=range.item].fill(false);
    }
    live
}
