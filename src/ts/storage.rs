//! Keep a slice as a view only while every consumer understands its offset.
//! In-place writes additionally need both a last use and an exclusive array.
//! A last use of one SSA name alone says nothing about escaped aliases.
use super::{Checked, Instruction, Terminator, Ty};
use crate::{
    check::{LastUses, graph},
    value::{HashOp, Operator::*, Value},
};

pub(super) fn managed(ty: &Ty) -> bool {
    match ty {
        Ty::Struct(s) if s.is_box() => s.object_trait().is_none() && managed(&s.0.arguments[0]),
        Ty::Struct(s) if s.is_native_handle() => false,
        Ty::RustObject(crate::value::RustObject::Container) => true,
        Ty::Struct(s) if s.0.module != "<builtin>" || s.is_tuple() || s.is_array() => {
            s.0.fields.iter().all(|f| managed(&f.ty))
        }
        Ty::Enum(e) => e.0.variants.iter().flat_map(|v| &v.fields).all(managed),
        Ty::Vector(e) => managed(&e.ty()),
        Ty::Hash(t) => t.0.iter().all(managed),
        _ => !ty.owns_resources() && !ty.needs_statement_cleanup(),
    }
}

pub(super) struct Buffers {
    pub view: Vec<bool>,
    pub reuse: Vec<bool>,
}

// Return the view flags and the SSA value that owns each view's storage.
// Aliases and parallel assignments have no conversion at runtime, so every
// connected group needs a single representation, even on loop backedges.
fn views(p: &Checked) -> (Vec<bool>, Vec<usize>) {
    let mut view = vec![false; p.steps.len()];
    let mut backing = (0..p.steps.len()).collect::<Vec<_>>();
    let mut slices = vec![];
    let mut allowed = vec![false; p.steps.len()];
    for (i, step) in p.steps.iter().enumerate() {
        if step.analysis_only || !matches!(step.ty, Ty::Vector(_)) {
            continue;
        }
        match step.instruction {
            Instruction::Apply(Slice, _) if step.borrowed_slice => slices.push(i),
            Instruction::Alias(_) => (),
            Instruction::BlockArgument(_) if step.block != 0 => (),
            _ => continue,
        }
        allowed[i] = true;
    }
    if slices.is_empty() {
        return (view, backing);
    }
    // One owned producer or an array-only consumer rules out the group.
    let mut links = vec![vec![]; p.steps.len()];
    let mut link = |a: usize, b: usize| {
        links[a].push(b);
        links[b].push(a);
    };
    for (i, step) in p.steps.iter().enumerate().filter(|(_, s)| !s.analysis_only) {
        for (slot, &arg) in step.instruction.inputs().iter().enumerate() {
            if !matches!(p.steps[arg].ty, Ty::Vector(_)) {
                continue;
            }
            match (&step.instruction, slot) {
                (Instruction::Alias(_), _) => link(arg, i),
                (Instruction::Apply(Length | Slice | SliceFirst(_) | SliceSlot(_), _), 0) => (),
                (Instruction::Apply(Index, args), 0) => {
                    if matches!(p.steps[args[1]].ty, Ty::Vector(_)) {
                        allowed[arg] = false;
                    }
                }
                (Instruction::Apply(SetRange, _), 3) => (),
                _ => allowed[arg] = false,
            }
        }
    }
    for block in &p.blocks {
        if let Some(Terminator::Jump { to, args }) = &block.end {
            for (&arg, &dest) in args.iter().zip(&p.blocks[*to].arguments) {
                if matches!(p.steps[arg].ty, Ty::Vector(_)) {
                    link(arg, dest);
                }
            }
        }
    }
    for &id in &p.outputs {
        allowed[id] = false;
    }
    let mut seen = vec![false; p.steps.len()];
    let mut group = vec![];
    for start in slices {
        if seen[start] {
            continue;
        }
        group.clear();
        group.push(start);
        seen[start] = true;
        let mut next = 0;
        while next < group.len() {
            for &id in &links[group[next]] {
                if !std::mem::replace(&mut seen[id], true) {
                    group.push(id);
                }
            }
            next += 1;
        }
        if group.iter().all(|&id| allowed[id]) {
            // A branch can choose different offsets in the same vector.
            // Charge reads after that join to the common owner, so an
            // append after the last read can still reuse the array.
            let base = p.steps[start].instruction.inputs()[0];
            let common = group.iter().all(|&id| match &p.steps[id].instruction {
                Instruction::Apply(Slice, args) => args[0] == base,
                Instruction::BlockArgument(_) => {
                    base < id && p.steps[base].block != p.steps[id].block
                }
                _ => true,
            });
            for &id in &group {
                view[id] = true;
                if let Some(&from) = p.steps[id].instruction.inputs().first() {
                    backing[id] = from;
                } else if common {
                    backing[id] = base;
                }
            }
        }
    }
    // Slice and alias operands are defined earlier. An ambiguous join
    // remains its own root and protects each incoming array below.
    for i in 0..backing.len() {
        debug_assert!(backing[i] <= i);
        backing[i] = backing[backing[i]];
    }
    (view, backing)
}

impl Buffers {
    pub fn analyze(p: &Checked) -> Self {
        let container = |id: usize| matches!(p.steps[id].ty, Ty::Vector(_) | Ty::Hash(_));
        let (view, backing) = views(p);
        let mut writes = vec![];
        let mut set_uses = std::collections::HashMap::new();
        for (i, step) in p.steps.iter().enumerate() {
            if step.analysis_only {
                continue;
            }
            if matches!(
                step.instruction,
                Instruction::Apply(Hash(HashOp::SetInsert | HashOp::SetRemove), _)
            ) {
                set_uses.insert(i, 0usize);
                writes.push(i);
                continue;
            }
            if !container(i) {
                continue;
            }
            match &step.instruction {
                Instruction::Apply(
                    Append
                    | ExtendPrefix
                    | ReserveHint
                    | SetElement
                    | StoreElement
                    | SetRange
                    | Hash(HashOp::Put | HashOp::Ensure | HashOp::Replace | HashOp::Remove),
                    _,
                ) => writes.push(i),
                // Vec::pop takes the owned prefix. A borrowed view can have
                // a nonzero offset and must never shorten its backing array.
                Instruction::Apply(Slice, args)
                    if !view[i]
                        && !view[args[0]]
                        && matches!(p.steps[args[0]].ty, Ty::Vector(_))
                        && matches!(
                            p.steps[args[1]].instruction,
                            Instruction::Literal(Value::I64(0))
                        ) =>
                {
                    writes.push(i);
                }
                _ => (),
            }
        }
        let mut reuse = vec![false; p.steps.len()];
        if writes.is_empty() || p.blocks.iter().any(|b| b.end.is_none()) {
            return Self { view, reuse };
        }

        // Set updates return (changed, next). Reading changed cannot
        // share the Set. Count every other use, including escaping pairs.
        if !set_uses.is_empty() {
            let inputs = p.steps.iter()
                .filter(|s| !s.analysis_only && !matches!(&s.instruction, Instruction::Apply(Field(name), _) if name == "0"))
                .flat_map(|s| s.instruction.inputs());
            let edges = p.blocks.iter().flat_map(|b| match &b.end {
                Some(Terminator::Jump { args, .. }) => args.as_slice(),
                _ => &[],
            });
            for id in inputs.chain(edges).chain(&p.outputs) {
                if let Some(count) = set_uses.get_mut(id) {
                    *count += 1;
                }
            }
        }

        // A view keeps its array live up to the last actual read, including
        // reads through aliases, nested views and range replacements. Stop
        // at joins, whose backing arrays are protected on each incoming edge.
        let mut reads = std::collections::HashMap::new();
        for (i, step) in p.steps.iter().enumerate().filter(|(_, s)| !s.analysis_only) {
            let Instruction::Apply(op, args) = &step.instruction else {
                continue;
            };
            if args.iter().any(|&a| view[a]) {
                let inputs = args.iter().map(|&id| backing[id]).collect();
                reads.insert(i, Instruction::Apply(op.clone(), inputs));
            } else if matches!(op, Print | Hash(HashOp::Rebind)) && container(i) {
                // These operations return the same underlying storage.
                reads.insert(i, Instruction::Alias(args[0]));
            }
        }
        let instruction = |i: usize| reads.get(&i).unwrap_or(&p.steps[i].instruction);
        let last = LastUses::analyze(
            p,
            |i| (!p.steps[i].analysis_only).then(|| instruction(i)),
            &Default::default(),
        );
        // A consumer after a loop (e.g. creating two iterators over its
        // result) cannot observe earlier iterations. Keep the protection
        // for writes and ownership transfers after the loop exit.
        #[derive(Clone, Copy, PartialEq)]
        enum Sharing {
            Unique,
            AfterLoop,
            Shared,
        }
        use Sharing::*;
        let mut cycle = vec![None; p.blocks.len()];
        for (id, blocks) in graph::cycles(&p.blocks).into_iter().enumerate() {
            for b in blocks {
                cycle[b] = Some(id);
            }
        }
        let outside = |from: usize, block: usize| {
            let origin = cycle[p.steps[from].block];
            origin.is_some() && origin != cycle[block]
        };
        let escape = |sharing: &mut [Sharing], from, block| {
            if !outside(from, block) {
                sharing[from] = Shared;
            } else if sharing[from] == Unique {
                sharing[from] = AfterLoop;
            }
        };
        let mut sharing = vec![Unique; p.steps.len()];
        let mut moves = vec![Vec::new(); p.steps.len()];
        let mut transfer = |sharing: &mut [Sharing], from: usize, to: usize, block, unique| {
            if unique {
                moves[from].push(to);
            } else {
                escape(sharing, from, block);
                sharing[to] = Shared;
            }
        };
        for (i, step) in p.steps.iter().enumerate().filter(|(_, s)| !s.analysis_only) {
            if container(i) {
                match instruction(i) {
                    Instruction::Alias(input) => {
                        transfer(&mut sharing, *input, i, step.block, last.step(i, *input));
                        continue;
                    }
                    Instruction::BlockArgument(_) if step.block != 0 => (),
                    // These either make fresh storage or take the sole owner.
                    Instruction::Literal(_)
                    | Instruction::Apply(
                        Vector
                        | Indices
                        | Filled(_)
                        | Repeat
                        | EmptyPrefix
                        | Append
                        | ExtendPrefix
                        | ReserveHint
                        | CopyBytes
                        | SetElement
                        | StoreElement
                        | SetRange
                        | Hash(
                            HashOp::New(_)
                            | HashOp::Put
                            | HashOp::Ensure
                            | HashOp::Replace
                            | HashOp::Remove
                            | HashOp::Entries
                            | HashOp::Keys,
                        ),
                        _,
                    ) => (),
                    Instruction::Apply(Slice, _) if !view[i] => (),
                    // This projection takes sole ownership of the updated Set.
                    Instruction::Apply(Field(name), args)
                        if name == "1"
                            && step.block == p.steps[args[0]].block
                            && set_uses.get(&args[0]) == Some(&1) =>
                    {
                        ()
                    }
                    // Includes entry parameters (notably retained REPL slots),
                    // fields, projections, and values from foreign calls.
                    _ => sharing[i] = Shared,
                }
            }
            for (slot, &arg) in step.instruction.inputs().iter().enumerate() {
                if !container(arg) {
                    continue;
                }
                let read = match &step.instruction {
                    Instruction::Apply(
                        Length | Index | Indices | Slice | SliceFirst(_) | SliceSlot(_) | FromUtf8
                        | SetRange | Eq | Ne | Lt | Le | Gt | Ge | AssertEq | AssertNe,
                        _,
                    ) => true,
                    // A final insert transfers the completed value. It does
                    // not share the accumulator on earlier loop iterations.
                    Instruction::Apply(Hash(_), _) => slot == 0 || slot == 2 && last.step(i, arg),
                    Instruction::Apply(
                        Append | ExtendPrefix | ReserveHint | SetElement | StoreElement,
                        _,
                    ) => slot == 0,
                    _ => false,
                };
                if !read {
                    escape(&mut sharing, arg, step.block);
                }
            }
        }
        for (b, block) in p.blocks.iter().enumerate() {
            if let Some(Terminator::Jump { to, args }) = &block.end {
                for (&from, &dest) in args.iter().zip(&p.blocks[*to].arguments) {
                    if view[from] && view[backing[dest]] {
                        // The next iteration may retain this snapshot after
                        // its original array has moved to another parameter.
                        sharing[backing[from]] = Shared;
                    } else if container(from) && !view[from] && !last.unused_param(dest) {
                        transfer(&mut sharing, from, dest, b, last.edge(b, from));
                    }
                }
            }
        }
        // One shared predecessor makes the join shared, including loop
        // headers whose other predecessor always supplies a fresh array.
        let mut work = sharing
            .iter()
            .enumerate()
            .filter_map(|(i, &s)| (s != Unique).then_some(i))
            .collect::<Vec<_>>();
        while let Some(from) = work.pop() {
            for &to in &moves[from] {
                if sharing[from] == AfterLoop && !outside(from, p.steps[to].block) {
                    continue;
                }
                if std::mem::replace(&mut sharing[to], Shared) != Shared {
                    work.push(to);
                }
            }
        }
        for i in writes {
            let input = p.steps[i].instruction.inputs()[0];
            let exclusive = match sharing[input] {
                Unique => true,
                AfterLoop => !outside(input, p.steps[i].block),
                Shared => false,
            };
            reuse[i] = exclusive && last.step(i, input);
        }
        Self { view, reuse }
    }
}
