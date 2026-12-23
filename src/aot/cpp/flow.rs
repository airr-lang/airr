//! Lay out the checked graph without duplicating effects. A failed layout
//! leaves the original blocks and all their parallel transfers intact.
use super::*;
use crate::check::graph::successors;

#[derive(Clone, Copy)]
pub(super) enum Part {
    Block(usize),
    Test(usize),
    Loop,
    For {
        item: usize,
        first: usize,
        end: Option<usize>,
    },
    Entries {
        item: usize,
        table: usize,
    },
    Else,
    End,
}

pub(super) struct Layout {
    pub parts: Vec<Part>,
    pub dispatch: bool,
    pub skip: Vec<bool>,
    pub direct_return: Option<usize>,
}

#[derive(Default, Clone)]
struct Incoming {
    count: usize,
    back: usize,
    visited: bool,
}

struct Planner<'a> {
    p: &'a Checked,
    incoming: Vec<Incoming>,
    uses: Vec<usize>,
    layout: Layout,
}

impl Layout {
    // An immediately awaited call produces its final value in the await's
    // slot. All other futures keep their creation and execution separate.
    pub fn instruction<'a>(&self, p: &'a Checked, id: usize) -> &'a Instruction {
        let op = &p.steps[id].instruction;
        if let Instruction::Apply(Operator::Await, args) = op
            && self.skip[args[0]]
        {
            return &p.steps[args[0]].instruction;
        }
        op
    }

    pub fn new(p: &Checked, library: bool) -> Self {
        let mut incoming = vec![Incoming::default(); p.blocks.len()];
        let mut uses = vec![0; p.steps.len()];
        for (i, b) in p.blocks.iter().enumerate() {
            for next in successors(b) {
                incoming[next].count += 1;
                if next <= i {
                    incoming[next].back += 1;
                }
            }
            match b.end.as_ref().unwrap() {
                Terminator::Jump { args, .. } => {
                    for &arg in args {
                        uses[arg] += 1;
                    }
                }
                Terminator::Branch { condition, .. } | Terminator::Panic(condition) => {
                    uses[*condition] += 1
                }
                Terminator::Return if library => {
                    for &out in &p.outputs {
                        if p.steps[out].ty != Ty::Null {
                            uses[out] += 1;
                        }
                    }
                }
                Terminator::Return => {}
            }
        }
        for step in &p.steps {
            for &id in step.instruction.inputs() {
                uses[id] += 1;
            }
        }
        // Keep shared error translation and any cleanup or postcondition
        // in a single place. A plain return can go directly in each arm.
        let direct_return = p.outputs.first().and_then(|&id| {
            let b = p.steps[id].block;
            (library
                && b != 0
                && p.blocks[b].arguments == [id]
                && matches!(p.blocks[b].end, Some(Terminator::Return))
                && host::result_items(&p.steps[id].ty).is_none()
                && !p
                    .steps
                    .iter()
                    .enumerate()
                    .any(|(i, s)| i != id && s.block == b && !s.analysis_only))
            .then_some(b)
        });
        let mut planner = Planner {
            p,
            incoming,
            uses,
            layout: Layout {
                parts: vec![],
                dispatch: false,
                skip: vec![false; p.steps.len()],
                direct_return,
            },
        };
        if planner.region(0, None, 0) == Some((p.blocks.len(), 0)) {
            let mut active = vec![false; p.blocks.len()];
            for part in &planner.layout.parts {
                if let Part::Block(b) | Part::Test(b) = *part {
                    active[b] = true;
                }
            }
            for (id, step) in p.steps.iter().enumerate() {
                planner.layout.skip[id] |= !active[step.block]
                    && !matches!(step.instruction, Instruction::BlockArgument(_));
            }
        } else {
            planner.layout.parts = (0..p.blocks.len()).map(Part::Block).collect();
            planner.layout.dispatch = true;
            planner.layout.skip.fill(false);
            planner.layout.direct_return = None;
        }
        let mut layout = planner.layout;
        for (id, step) in p.steps.iter().enumerate() {
            // A discarded branch result needs no incoming transfers. The
            // operations producing it (in particular await) still execute.
            if matches!(step.instruction, Instruction::BlockArgument(_)) && planner.uses[id] == 0 {
                layout.skip[id] = true;
            }
            if let Instruction::Apply(Operator::Await, args) = &step.instruction
                && let [call] = args.as_slice()
                && *call + 1 == id
                && planner.uses[*call] == 1
                && p.steps[*call].block == step.block
                && matches!(
                    p.steps[*call].instruction,
                    Instruction::Apply(Operator::Call(_), _)
                )
            {
                layout.skip[*call] = true;
            }
        }
        layout
    }
}

type Inputs<'a> = Vec<Vec<(usize, &'a [usize])>>;

pub(super) fn inputs(p: &Checked) -> Inputs<'_> {
    let mut edges = vec![vec![]; p.blocks.len()];
    for (from, block) in p.blocks.iter().enumerate() {
        if let Some(Terminator::Jump { to, args }) = &block.end {
            edges[*to].push((from, args.as_slice()));
        }
    }
    edges
}

// The checker can conservatively carry an unchanged collection through
// a loop. Keep it in its original slot when every back edge forwards it.
pub(super) fn invariants(
    p: &Checked,
    edges: &Inputs<'_>,
    owners: &mut [usize],
    borrowed: &mut HashSet<usize>,
) {
    for (header, block) in p.blocks.iter().enumerate() {
        if block.loop_test.is_none() {
            continue;
        }
        let [(initial, args), rest @ ..] = edges[header].as_slice() else {
            continue;
        };
        if *initial >= header || rest.is_empty() {
            continue;
        }
        for (i, &id) in block.arguments.iter().enumerate() {
            if matches!(p.steps[id].ty, Ty::Vector(_) | Ty::Hash(_) | Ty::String)
                && rest
                    .iter()
                    .all(|(from, next)| *from >= header && next[i] == id)
            {
                owners[id] = owners[args[i]];
                borrowed.extend([id, owners[id]]);
            }
        }
    }
}

pub(super) struct Storage {
    pub reuse: Vec<bool>,
    pub set_change: Vec<bool>,
}

pub(super) fn storage(
    p: &Checked,
    edges: &Inputs<'_>,
    moves: &LastUses,
    owners: &mut [usize],
) -> Storage {
    let mut set_change = vec![false; p.steps.len()];
    // Reuse a dead source slot for a destructive update. Keep the
    // mutation itself, and suppress only the redundant transfer back.
    let mut reuse = vec![false; p.steps.len()];
    for (id, step) in p.steps.iter().enumerate() {
        if let Instruction::Apply(
            Operator::Append
            | Operator::ExtendPrefix
            | Operator::SetElement
            | Operator::StoreElement
            | Operator::Hash(
                HashOp::Rebind | HashOp::Ensure | HashOp::Replace | HashOp::Put | HashOp::Remove,
            ),
            args,
        ) = &step.instruction
            && moves.step(id, args[0])
            && step.ty == p.steps[args[0]].ty
        {
            owners[id] = owners[args[0]];
            reuse[id] = true;
        }
        // A branch can update a collection on one path and keep it on
        // the other. Coalesce only if all paths transfer the same dead slot.
        if let Instruction::BlockArgument(slot) = step.instruction
            && matches!(step.ty, Ty::Vector(_) | Ty::Hash(_))
            && let [(from, args), rest @ ..] = edges[step.block].as_slice()
            && !rest.is_empty()
            && *from < step.block
            && moves.edge(*from, args[slot])
            && rest.iter().all(|&(b, next)| {
                b < step.block
                    && moves.edge(b, next[slot])
                    && owners[next[slot]] == owners[args[slot]]
            })
        {
            owners[id] = owners[args[slot]];
        }
        // Standard set methods immediately split (changed, set). Keep a
        // real tuple whenever a caller also retains a snapshot of the pair.
        if let Instruction::Apply(Operator::Hash(HashOp::SetInsert | HashOp::SetRemove), args) =
            &step.instruction
            && moves.step(id, args[0])
            && moves.step(id + 2, id)
            && matches!(&p.steps[args[0]].ty, Ty::Hash(t) if *t.key() == p.steps[args[1]].ty)
            && ["0", "1"].iter().enumerate().all(|(offset, &name)| {
                let field = &p.steps[id + 1 + offset];
                field.block == step.block
                    && matches!(&field.instruction, Instruction::Apply(Operator::Field(f), inputs)
                    if f == name && inputs == &[id])
            })
        {
            owners[id + 1] = id;
            owners[id + 2] = owners[args[0]];
            set_change[id] = true;
        }
        owners[id] = owners[owners[id]];
    }
    Storage { reuse, set_change }
}

impl Planner<'_> {
    // Fold only a fresh standard cursor. A saved or advanced cursor still
    // executes its checked next() implementation, including its initial index.
    fn traversal(&mut self, header: usize, args: &[usize]) -> Option<Part> {
        let h = &self.p.blocks[header];
        let item = h.iter_item?;
        let cursor = *args.last()?;
        let mut id = cursor;
        while let Instruction::Alias(input) = self.p.steps[id].instruction {
            if self.uses[id] != 1 {
                return None;
            }
            id = input;
        }
        let Instruction::Apply(Operator::Construct(record), fields) = &self.p.steps[id].instruction
        else {
            return None;
        };
        let &[first, last] = fields.as_slice() else {
            return None;
        };
        if self.uses[id] != 1 {
            return None;
        }
        let end = if record.is_slice_iter() || self.p.steps[first].ty == Ty::ByteView {
            if !matches!(
                self.p.steps[last].instruction,
                Instruction::Literal(Value::I64(0))
            ) {
                return None;
            }
            None
        } else {
            Some(last)
        };
        self.layout.skip[*h.arguments.last()?] = true;
        self.layout.skip[item] = true;
        let mut id = cursor;
        loop {
            self.layout.skip[id] = true;
            let Instruction::Alias(input) = self.p.steps[id].instruction else {
                break;
            };
            id = input;
        }
        // A single traversal of hash_entries needs one pair at a time.
        // The source is protected from moves or writes for the whole loop.
        if end.is_none()
            && self.uses[first] == 1
            && let Instruction::Apply(Operator::Hash(HashOp::Entries), args) =
                &self.p.steps[first].instruction
        {
            self.layout.skip[first] = true;
            return Some(Part::Entries {
                item,
                table: args[0],
            });
        }
        Some(Part::For { item, first, end })
    }

    // Stop at a shared continuation and count how many incoming edges
    // this region accounts for. Only their common parent may emit the join.
    fn region(
        &mut self,
        mut i: usize,
        test: Option<usize>,
        depth: usize,
    ) -> Option<(usize, usize)> {
        if depth > 64 {
            return None;
        }
        let p = self.p;
        let done = p.blocks.len();
        while i < done {
            if std::mem::replace(&mut self.incoming[i].visited, true) {
                return None;
            }
            if test == Some(i) {
                self.layout.parts.push(Part::Test(i));
                return Some((i, 0));
            }
            self.layout.parts.push(Part::Block(i));
            match p.blocks[i].end.as_ref()? {
                Terminator::Return | Terminator::Panic(_) => return Some((done, 0)),
                Terminator::Jump { to, args } => {
                    let to = *to;
                    if Some(to) == self.layout.direct_return {
                        return Some((done, 0));
                    }
                    let back = self.incoming[to].back;
                    if to > i && back > 0 && self.incoming[to].count == back + 1 {
                        let check = p.blocks[to].loop_test?;
                        let Terminator::Branch { yes, no, .. } = *p.blocks[check].end.as_ref()?
                        else {
                            return None;
                        };
                        if self.incoming[yes].count != 1 || self.incoming[no].count != 1 {
                            return None;
                        }
                        if let Some(traversal) = self.traversal(to, args) {
                            self.layout.parts.push(traversal);
                        } else {
                            self.layout.parts.push(Part::Loop);
                            if self.region(to, Some(check), depth + 1)? != (check, 0) {
                                return None;
                            }
                        }
                        if self.region(yes, None, depth + 1)? != (to, back) {
                            return None;
                        }
                        self.layout.parts.push(Part::End);
                        i = no;
                    } else if to <= i || self.incoming[to].count > 1 {
                        return Some((to, 1));
                    } else {
                        i = to;
                    }
                }
                Terminator::Branch { yes, no, .. } => {
                    if self.incoming[*yes].count != 1 || self.incoming[*no].count != 1 {
                        return None;
                    }
                    let (a, left) = self.region(*yes, test, depth + 1)?;
                    if a == done {
                        self.layout.parts.push(Part::End);
                        i = *no;
                        continue;
                    }
                    self.layout.parts.push(Part::Else);
                    let (b, right) = self.region(*no, test, depth + 1)?;
                    self.layout.parts.push(Part::End);
                    if b != done && a != b {
                        return None;
                    }
                    if self.incoming[a].count > left + right || self.incoming[a].back > 0 {
                        return Some((a, left + right));
                    }
                    i = a;
                }
            }
        }
        Some((done, 0))
    }
}
