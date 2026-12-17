//! Reuse a fresh vector for a monotonically growing output prefix. The proof
//! runs after inlining, so user iterators and records use the same rules as std.
//!
//! Input reads must visit positions 0, 1, ... in order. Each write must extend
//! the latest prefix and follow a successful read since the previous write.
//! Thus every overwritten slot is in bounds and has already been consumed.
//! Any other operation that could observe the input's contents rejects reuse.
use crate::{
    check::{Checked, Instruction, Terminator},
    value::{Operator, Ty, Value},
};
use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::Range;

struct Compaction {
    input: usize,
    empty: usize,
    append: usize,
}

pub(super) fn rewrites(program: &Checked) -> HashMap<usize, Instruction> {
    let mut rewrites = HashMap::new();
    let mut inputs = Vec::new();
    let mut seeds = Vec::new();
    let mut appends = Vec::new();
    let mut projections = Vec::new();
    for (id, step) in program.steps.iter().enumerate() {
        match &step.instruction {
            Instruction::Apply(
                Operator::Filled(_) | Operator::Repeat | Operator::Indices | Operator::Vector,
                _,
            ) if step.block == 0 => inputs.push(id),
            Instruction::Literal(Value::Vector(_, items))
                if step.block == 0 && items.0.is_empty() =>
            {
                seeds.push((id, None))
            }
            // A one-to-one collection may reserve its output up front. The
            // source already has room for that many elements if it can be reused.
            Instruction::Apply(Operator::ReserveHint, args)
                if step.block == 0
                    && matches!(&program.steps[args[0]].instruction,
                        Instruction::Literal(Value::Vector(_, items)) if items.0.is_empty()) =>
            {
                if let Instruction::Apply(Operator::Length, source) =
                    &program.steps[args[1]].instruction
                {
                    seeds.push((id, Some(source[0])));
                }
            }
            Instruction::Apply(Operator::Append, args) => appends.push((id, args)),
            Instruction::Apply(Operator::Field(_) | Operator::Capture(_), _)
                if matches!(step.ty, Ty::Vector(_)) =>
            {
                projections.push(id)
            }
            _ => {}
        }
    }
    let can_compact = !inputs.is_empty() && !seeds.is_empty() && !appends.is_empty();
    if projections.is_empty() && !can_compact {
        return rewrites;
    }
    let mut incoming = vec![vec![]; program.steps.len()];
    for block in &program.blocks {
        if let Some(Terminator::Jump { to, args }) = &block.end {
            for (&param, &arg) in program.blocks[*to].arguments.iter().zip(args) {
                incoming[param].push(arg);
            }
        }
    }
    // Hoist the vector value out of a changing cursor when every predecessor
    // forwards the same column. A runtime grow can still change its data pointer.
    for id in projections {
        if let Some(source) = origin(program, &incoming, id, None)
            && program.steps[source].block == 0
            && source < id
        {
            rewrites.insert(id, Instruction::Alias(source));
        }
    }
    if !can_compact {
        return rewrites;
    }
    let flow = Flow::new(program);
    let mut used = HashSet::new();
    for (append, args) in appends {
        let Some(empty) = origin(program, &incoming, args[0], Some(append)) else {
            continue;
        };
        let Ok(seed) = seeds.binary_search_by_key(&empty, |&(id, _)| id) else {
            continue;
        };
        if used.contains(&empty) {
            continue;
        }
        for &input in inputs.iter().rev() {
            if input >= empty
                || seeds[seed].1.is_some_and(|source| source != input)
                || used.contains(&input)
                || program.steps[input].ty != program.steps[empty].ty
            {
                continue;
            }
            let plan = Compaction {
                input,
                empty,
                append,
            };
            let mut signs = HashMap::new();
            if flow.proves(&plan, &mut signs) {
                used.extend([input, empty]);
                rewrites.insert(
                    empty,
                    Instruction::Apply(Operator::EmptyPrefix, vec![input]),
                );
                rewrites.insert(
                    append,
                    Instruction::Apply(Operator::ExtendPrefix, args.clone()),
                );
                for (id, value) in signs {
                    if let Some(value) = value {
                        rewrites.insert(id, Instruction::Literal(Value::Bool(value)));
                    }
                }
                break;
            }
        }
    }
    rewrites
}

// Follow copies, projections and block arguments to a single SSA definition.
// For an accumulator skip its own append on the backedge to find the seed.
fn origin(
    program: &Checked,
    incoming: &[Vec<usize>],
    id: usize,
    backedge: Option<usize>,
) -> Option<usize> {
    let mut pending = vec![(id, Vec::new())];
    let mut seen = HashSet::new();
    let mut source = None;
    while let Some((id, mut path)) = pending.pop() {
        if (Some(id) == backedge && path.is_empty()) || !seen.insert((id, path.clone())) {
            continue;
        }
        match &program.steps[id].instruction {
            Instruction::Alias(value) => pending.push((*value, path)),
            Instruction::BlockArgument(_) if !incoming[id].is_empty() => {
                pending.extend(incoming[id].iter().map(|&v| (v, path.clone())));
            }
            Instruction::Apply(Operator::Field(name), args) => {
                let fields = program.steps[args[0]].ty.fields()?;
                path.push(fields.iter().position(|f| f.name == *name)?);
                pending.push((args[0], path));
            }
            Instruction::Apply(Operator::Capture(i), args) => {
                path.push(*i);
                pending.push((args[0], path));
            }
            Instruction::Apply(Operator::Construct(_) | Operator::Closure(_), args)
                if !path.is_empty() =>
            {
                let field = path.pop().unwrap();
                pending.push((args[field], path));
            }
            _ if path.is_empty() && source.is_none_or(|other| other == id) => source = Some(id),
            _ => return None,
        }
    }
    source
}

// Track the scalar leaves of records and closure captures independently. An
// enum needs only its tag: putting the original input in a payload escapes it.
fn width(ty: &Ty) -> usize {
    ty.fields()
        .map_or(1, |fields| fields.iter().map(|f| width(&f.ty)).sum())
}

// Only retain facts that can reach a use from the block entry. This avoids
// keeping an entire inlined function's SSA state at every control-flow join.
fn live_slots(program: &Checked, slots: &[usize]) -> Vec<Vec<usize>> {
    let mut predecessors = vec![vec![]; program.blocks.len()];
    let mut live = vec![HashSet::new(); program.blocks.len()];
    let mut uses = Vec::new();
    for step in &program.steps {
        match &step.instruction {
            Instruction::Apply(_, args) => uses.extend(args.iter().map(|&id| (step.block, id))),
            Instruction::Alias(id) => uses.push((step.block, *id)),
            _ => {}
        }
    }
    for (block, data) in program.blocks.iter().enumerate() {
        match data.end.as_ref().unwrap() {
            Terminator::Jump { to, args } => {
                predecessors[*to].push(block);
                uses.extend(args.iter().map(|&id| (block, id)));
            }
            Terminator::Branch { condition, yes, no } => {
                predecessors[*yes].push(block);
                predecessors[*no].push(block);
                uses.push((block, *condition));
            }
            Terminator::Return => uses.extend(program.outputs.iter().map(|&id| (block, id))),
            Terminator::Panic(message) => uses.push((block, *message)),
        }
    }
    while let Some((block, id)) = uses.pop() {
        let def = &program.steps[id];
        if def.block == block {
            if matches!(def.instruction, Instruction::BlockArgument(_)) {
                live[block].insert(id);
            }
        } else if live[block].insert(id) {
            uses.extend(predecessors[block].iter().map(|&pred| (pred, id)));
        }
    }
    live.into_iter()
        .map(|values| {
            let mut leaves: Vec<_> = values
                .into_iter()
                .flat_map(|id| slots[id]..slots[id + 1])
                .collect();
            leaves.sort_unstable();
            leaves
        })
        .collect()
}

struct Flow<'a> {
    program: &'a Checked,
    slots: Vec<usize>,
    blocks: Vec<Vec<usize>>,
    live: Vec<Vec<usize>>,
}

impl<'a> Flow<'a> {
    fn new(program: &'a Checked) -> Self {
        let mut blocks = vec![vec![]; program.blocks.len()];
        let mut slots = vec![0];
        for (i, step) in program.steps.iter().enumerate() {
            blocks[step.block].push(i);
            slots.push(slots[i] + width(&step.ty));
        }
        let live = live_slots(program, &slots);
        Self {
            program,
            slots,
            blocks,
            live,
        }
    }

    fn span(&self, id: usize) -> Range<usize> {
        self.slots[id]..self.slots[id + 1]
    }

    // Explore the two cases separately: after at least one successful input
    // read, or after none since the last write. For example, an exhausted
    // iterator's None arm must not lend its path a successful read.
    fn proves(&self, plan: &Compaction, signs: &mut HashMap<usize, Option<bool>>) -> bool {
        let mut entries = vec![[None, None]; self.blocks.len()];
        let mut pending = VecDeque::from([(0, false)]);
        entries[0][0] = Some(State::new(self.live[0].len()));
        let mut state = State::new(*self.slots.last().unwrap());
        let mut saw_append = false;
        while let Some((block, read_since_write)) = pending.pop_front() {
            let entry = entries[block][usize::from(read_since_write)]
                .as_ref()
                .unwrap();
            state.zero = entry.zero;
            for (&slot, &fact) in self.live[block].iter().zip(&entry.facts) {
                state.facts[slot] = fact;
            }
            let mut read_since_write = read_since_write;
            for &id in &self.blocks[block] {
                if !self.evaluate(id, plan, &mut state, &mut read_since_write, signs) {
                    return false;
                }
                saw_append |= id == plan.append;
            }
            let mut visit = |to: usize, state: &State| {
                let incoming = State {
                    facts: self.live[to].iter().map(|&i| state.facts[i]).collect(),
                    zero: state.zero,
                };
                let entry = &mut entries[to][usize::from(read_since_write)];
                if let Some(old) = entry {
                    if !old.merge(&incoming) {
                        return;
                    }
                } else {
                    *entry = Some(incoming);
                }
                pending.push_back((to, read_since_write));
            };
            match self.program.blocks[block].end.as_ref().unwrap() {
                Terminator::Jump { to, args } => {
                    // Block arguments are assigned in parallel on a backedge.
                    let previous = &state.facts;
                    let forwarded: Vec<_> = args
                        .iter()
                        .flat_map(|&id| previous[self.span(id)].iter().copied())
                        .collect();
                    let mut fields = forwarded.into_iter();
                    for &arg in &self.program.blocks[*to].arguments {
                        for slot in self.span(arg) {
                            state.facts[slot] = fields.next().unwrap();
                        }
                    }
                    visit(*to, &state);
                }
                Terminator::Branch { condition, yes, no } => {
                    match state.facts[self.slots[*condition]].number {
                        Some(0) => visit(*no, &state),
                        Some(_) => visit(*yes, &state),
                        None => {
                            visit(*yes, &state);
                            visit(*no, &state);
                        }
                    }
                }
                Terminator::Return => {
                    if self
                        .program
                        .outputs
                        .iter()
                        .any(|&id| self.observes(&state, id))
                    {
                        return false;
                    }
                }
                Terminator::Panic(message) => {
                    if self.observes(&state, *message) {
                        return false;
                    }
                }
            }
        }
        saw_append
    }

    fn observes(&self, state: &State, id: usize) -> bool {
        state.facts[self.span(id)]
            .iter()
            .any(|fact| fact.role.may_be_input())
    }

    fn evaluate(
        &self,
        id: usize,
        plan: &Compaction,
        state: &mut State,
        read_since_write: &mut bool,
        signs: &mut HashMap<usize, Option<bool>>,
    ) -> bool {
        use Operator::*;
        use Role::*;
        let step = &self.program.steps[id];
        let dest = self.slots[id];
        let mut result = Fact::default();
        match &step.instruction {
            Instruction::BlockArgument(_) => return true,
            Instruction::Alias(arg) => {
                state.facts.copy_within(self.span(*arg), dest);
                return true;
            }
            _ if id == plan.empty => result.role = Latest,
            Instruction::Literal(Value::I64(n)) => {
                result.number = Some(*n);
                if *n == 0 {
                    result.role = state.zero;
                }
            }
            Instruction::Literal(Value::Bool(b)) => result.number = Some(i64::from(*b)),
            Instruction::Apply(Construct(_) | Closure(_), args) => {
                let mut dst = dest;
                for &arg in args {
                    let part = self.span(arg);
                    state.facts.copy_within(part.clone(), dst);
                    dst += part.len();
                }
                return true;
            }
            Instruction::Apply(op @ (Field(_) | Capture(_)), args) => {
                let base = args[0];
                let fields = self.program.steps[base].ty.fields().unwrap();
                let index = match op {
                    Field(name) => fields.iter().position(|f| f.name == *name).unwrap(),
                    Capture(i) => *i,
                    _ => unreachable!(),
                };
                let start =
                    self.slots[base] + fields[..index].iter().map(|f| width(&f.ty)).sum::<usize>();
                state
                    .facts
                    .copy_within(start..start + self.span(id).len(), dest);
                return true;
            }
            Instruction::Apply(op, args) => {
                let observes = args.iter().any(|&arg| self.observes(state, arg));
                let arg = |i: usize| state.facts[self.slots[args[i]]];
                match op {
                    Index if observes => {
                        if arg(0).role != Input
                            || self.program.steps[args[1]].ty != Ty::I64
                            || arg(1).role != Next
                        {
                            return false;
                        }
                        // A failing checked load exits before a write can occur.
                        state.advance();
                        *read_since_write = true;
                    }
                    Length if observes => {}
                    _ if observes => return false,
                    _ if id == plan.input => result.role = Input,
                    Append if id == plan.append => {
                        if !*read_since_write || arg(0).role != Latest {
                            return false;
                        }
                        state.invalidate_prefix();
                        *read_since_write = false;
                        result.role = Latest;
                    }
                    Add if step.ty == Ty::I64 => {
                        let (a, b) = (arg(0), arg(1));
                        if b.number == Some(1) {
                            result.role = a.role.plus_one();
                        } else if a.number == Some(1) {
                            result.role = b.role.plus_one();
                        }
                    }
                    Variant(_, tag) => result.number = i64::try_from(*tag).ok(),
                    Discriminant => result.number = arg(0).number,
                    Lt | Ge | Gt | Le
                        if self.program.steps[args[0]].ty == Ty::I64
                            && self.program.steps[args[1]].ty == Ty::I64 =>
                    {
                        let (a, b) = (arg(0), arg(1));
                        let known = match op {
                            Lt | Ge if b.number == Some(0) && matches!(a.role, Next | Ahead) => {
                                Some(*op == Ge)
                            }
                            Gt | Le if a.number == Some(0) && matches!(b.role, Next | Ahead) => {
                                Some(*op == Le)
                            }
                            _ => None,
                        };
                        // Fold only if every visit, including loop backedges,
                        // proves the same outcome for this SSA instruction.
                        signs
                            .entry(id)
                            .and_modify(|old| {
                                if *old != known {
                                    *old = None;
                                }
                            })
                            .or_insert(known);
                        result.number = known.map(i64::from);
                    }
                    Eq | Ne
                        if matches!(self.program.steps[args[0]].ty, Ty::I64 | Ty::Bool)
                            && self.program.steps[args[0]].ty == self.program.steps[args[1]].ty =>
                    {
                        result.number = arg(0)
                            .number
                            .zip(arg(1).number)
                            .map(|(a, b)| i64::from((a == b) == (*op == Eq)));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        // An opaque operation can also produce a record (e.g. enum payload).
        // Clear all of its previous iteration's fields.
        state.facts[self.span(id)].fill(Fact::default());
        if !self.span(id).is_empty() {
            state.facts[dest] = result;
        }
        true
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Role {
    #[default]
    Unknown,
    Input,
    MaybeInput,
    Latest,
    // Integer relative to the number of input slots read so far.
    Previous,
    Next,
    Ahead,
}

impl Role {
    fn may_be_input(self) -> bool {
        matches!(self, Self::Input | Self::MaybeInput)
    }

    fn plus_one(self) -> Self {
        match self {
            Self::Previous => Self::Next,
            Self::Next => Self::Ahead,
            _ => Self::Unknown,
        }
    }

    fn after_read(self) -> Self {
        match self {
            Self::Ahead => Self::Next,
            Self::Next => Self::Previous,
            Self::Previous => Self::Unknown,
            other => other,
        }
    }

    fn merge(self, other: Self) -> Self {
        if self == other {
            self
        } else if self.may_be_input() || other.may_be_input() {
            Self::MaybeInput
        } else {
            Self::Unknown
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Fact {
    role: Role,
    number: Option<i64>,
}

#[derive(Clone)]
struct State {
    facts: Vec<Fact>,
    // The relationship of the integer literal zero to the next unread index.
    zero: Role,
}

impl State {
    fn new(size: usize) -> Self {
        Self {
            facts: vec![Fact::default(); size],
            zero: Role::Next,
        }
    }

    fn advance(&mut self) {
        self.zero = self.zero.after_read();
        for fact in &mut self.facts {
            fact.role = fact.role.after_read();
        }
    }

    fn invalidate_prefix(&mut self) {
        for fact in &mut self.facts {
            if fact.role == Role::Latest {
                fact.role = Role::Unknown;
            }
        }
    }

    fn merge(&mut self, incoming: &Self) -> bool {
        let zero = self.zero.merge(incoming.zero);
        let mut changed = self.zero != zero;
        self.zero = zero;
        for (old, new) in self.facts.iter_mut().zip(&incoming.facts) {
            let merged = Fact {
                role: old.role.merge(new.role),
                number: old.number.filter(|n| Some(*n) == new.number),
            };
            changed |= *old != merged;
            *old = merged;
        }
        changed
    }
}
