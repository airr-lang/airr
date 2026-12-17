//! A local map can update a bucket in place while only its latest version is
//! accessible. Follow map versions through assignments and loop parameters.
use super::{Checked, Instruction, Operator, Terminator};
use crate::value::{HashOp, Ty};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Clone, Copy)]
pub struct WordAccess {
    pub allocation: usize,
    pub operation: WordOp,
}

#[derive(Clone, Copy)]
pub enum WordOp {
    New,
    Read(usize),
    Write(usize),
}

fn word_map(ty: &Ty) -> bool {
    matches!(ty, Ty::Hash(t) if matches!(t.key(), Ty::I64 | Ty::U8 | Ty::Bool)
        && matches!(t.value(), Some(Ty::I64 | Ty::U8 | Ty::Bool | Ty::F64)))
}

struct Flow<'a> {
    program: &'a Checked,
    instructions: Vec<&'a Instruction>,
    origin: Vec<usize>,
    blocks: Vec<Vec<usize>>,
    used: HashSet<usize>,
}

pub(super) fn plan(
    program: &Checked,
    rewrites: &HashMap<usize, Instruction>,
    pairs: &[(usize, usize, usize)],
    map_lengths: &mut HashMap<usize, usize>,
) -> HashMap<usize, WordAccess> {
    let pairs: Vec<_> = pairs
        .iter()
        .copied()
        .filter(|&(map, _, _)| word_map(&program.steps[map].ty))
        .collect();
    let mut result = HashMap::new();
    if pairs.is_empty() {
        return result;
    }
    let instructions: Vec<_> = program
        .steps
        .iter()
        .enumerate()
        .map(|(i, s)| rewrites.get(&i).unwrap_or(&s.instruction))
        .collect();
    let mut origin = Vec::with_capacity(instructions.len());
    let mut lengths_by_map = HashMap::<usize, Vec<usize>>::new();
    let mut used = HashSet::new();
    let mut blocks = vec![vec![]; program.blocks.len()];
    for (id, op) in instructions.iter().enumerate() {
        origin.push(match op {
            Instruction::Alias(input) => origin[*input],
            _ => id,
        });
        if matches!(op, Instruction::Alias(_)) {
            continue;
        }
        blocks[program.steps[id].block].push(id);
        if let Instruction::Apply(Operator::Length | Operator::Hash(HashOp::Len), args) = op
            && word_map(&program.steps[args[0]].ty)
        {
            lengths_by_map.entry(origin[args[0]]).or_default().push(id);
        }
        if let Instruction::Apply(_, args) = op {
            used.extend(args.iter().map(|&a| origin[a]));
        }
    }

    // Joins and the result of an entry write can carry the same allocation.
    let mut edges = HashMap::<usize, Vec<usize>>::new();
    let mut link = |a, b| {
        edges.entry(a).or_default().push(b);
        edges.entry(b).or_default().push(a);
    };
    for &(map, _, store) in &pairs {
        link(origin[map], store);
    }
    for block in &program.blocks {
        if let Some(Terminator::Jump { to, args }) = &block.end {
            for (&arg, &param) in args.iter().zip(&program.blocks[*to].arguments) {
                used.insert(origin[arg]);
                if word_map(&program.steps[param].ty) {
                    link(origin[arg], param);
                }
            }
        }
    }
    used.extend(program.outputs.iter().map(|&id| origin[id]));
    let flow = Flow {
        program,
        instructions,
        origin,
        blocks,
        used,
    };
    let mut seen = HashSet::new();
    for &(root, _, _) in &pairs {
        let root = flow.origin[root];
        if !seen.insert(root) {
            continue;
        }
        let mut work = vec![root];
        let mut family = HashSet::from([root]);
        while let Some(node) = work.pop() {
            for &next in &edges[&node] {
                if seen.insert(next) {
                    family.insert(next);
                    work.push(next);
                }
            }
        }
        let mut accesses = HashMap::new();
        for &(_, read, write) in pairs
            .iter()
            .filter(|&&(map, _, _)| family.contains(&flow.origin[map]))
        {
            accesses.insert(read, WordOp::Read(write));
            accesses.insert(write, WordOp::Write(write));
        }
        let Some(allocation) = flow.allocation(&family, &accesses) else {
            continue;
        };
        accesses.insert(allocation, WordOp::New);
        if flow.exclusive(&family, &accesses) {
            for map in &family {
                if let Some(lengths) = lengths_by_map.remove(map) {
                    map_lengths.extend(lengths.into_iter().map(|id| (id, allocation)));
                }
            }
            for (id, operation) in accesses {
                result.insert(
                    id,
                    WordAccess {
                        allocation,
                        operation,
                    },
                );
            }
        }
    }
    result
}

#[derive(Clone, Copy, Default)]
struct State {
    current: Option<usize>,
    published: bool,
}

impl Flow<'_> {
    fn allocation(
        &self,
        family: &HashSet<usize>,
        accesses: &HashMap<usize, WordOp>,
    ) -> Option<usize> {
        let mut seed = None;
        for &id in family {
            match self.instructions[id] {
                Instruction::Apply(Operator::Hash(HashOp::New(_)), _)
                    if self.program.steps[id].block == 0 && seed.is_none() =>
                {
                    seed = Some(id)
                }
                Instruction::BlockArgument(_) if self.program.steps[id].block != 0 => {}
                _ if matches!(accesses.get(&id), Some(WordOp::Write(_))) => {}
                _ => return None,
            }
        }
        seed
    }

    fn exclusive(&self, family: &HashSet<usize>, accesses: &HashMap<usize, WordOp>) -> bool {
        let mut entries = vec![None; self.blocks.len()];
        entries[0] = Some(State::default());
        let mut work = VecDeque::from([0]);
        while let Some(block) = work.pop_front() {
            let mut state = entries[block].unwrap();
            for &id in &self.blocks[block] {
                let Instruction::Apply(op, args) = self.instructions[id] else {
                    continue;
                };
                match accesses.get(&id) {
                    Some(WordOp::New) => state.current = Some(id),
                    Some(WordOp::Read(store)) => {
                        if state.published || state.current != Some(self.origin[args[0]]) {
                            return false;
                        }
                        // Reserve the new version at the lookup. Any other use
                        // of the old map before its paired store now fails too.
                        state.current = Some(*store);
                    }
                    Some(WordOp::Write(_)) => {}
                    None => {
                        if matches!(op, Operator::Hash(HashOp::Entry(..)))
                            && !self.used.contains(&id)
                        {
                            continue;
                        }
                        for arg in args
                            .iter()
                            .map(|&a| self.origin[a])
                            .filter(|a| family.contains(a))
                        {
                            if state.current != Some(arg) {
                                return false;
                            }
                            // Aggregates, escaping references and unknown
                            // consumers can keep the map for later observation.
                            state.published |= !matches!(
                                op,
                                Operator::Length
                                    | Operator::Hash(
                                        HashOp::Contains
                                            | HashOp::Len
                                            | HashOp::SlotValue
                                            | HashOp::GetOrDefault
                                    )
                            );
                        }
                    }
                }
            }
            let mut visit = |to: usize, state: State| {
                if let Some(prior) = &mut entries[to] {
                    if prior.current != state.current {
                        return false;
                    }
                    if !state.published || prior.published {
                        return true;
                    }
                    prior.published = true;
                } else {
                    entries[to] = Some(state);
                }
                work.push_back(to);
                true
            };
            let ok = match self.program.blocks[block].end.as_ref().unwrap() {
                Terminator::Jump { to, args } => {
                    let mut forwarded = None;
                    for (&arg, &param) in args.iter().zip(&self.program.blocks[*to].arguments) {
                        if family.contains(&param) {
                            if state.current != Some(self.origin[arg]) || forwarded.is_some() {
                                return false;
                            }
                            forwarded = Some(param);
                        }
                    }
                    state.current = forwarded.or(state.current);
                    visit(*to, state)
                }
                Terminator::Branch { yes, no, .. } => visit(*yes, state) && visit(*no, state),
                Terminator::Return => self
                    .program
                    .outputs
                    .iter()
                    .map(|&a| self.origin[a])
                    .all(|id| !family.contains(&id) || Some(id) == state.current),
                Terminator::Panic(_) => true,
            };
            if !ok {
                return false;
            }
        }
        true
    }
}
