//! Forward reads of an immutable field to its SSA owner. Loop-carried
//! records then carry only their changing state, such as a slice cursor's index.
use super::columns::scalar_vector;
use crate::{
    check::{Checked, Instruction, Terminator},
    rewrites::Rewrites,
    value::{Field, Operator, Ty},
};
use std::collections::{HashMap, HashSet};
use std::ops::Range;

fn fields(ty: &Ty) -> &[Field] {
    match ty {
        Ty::Struct(s) if s.is_tuple() || (!s.named_layout() && s.0.module != "<builtin>" && s.rust_path().is_none()) => {
            &s.0.fields
        }
        Ty::Closure(c) => &c.0.captures,
        _ => &[],
    }
}

fn tracked(ty: &Ty) -> bool {
    scalar_vector(ty) || matches!(ty, Ty::String | Ty::Regex)
}

fn leaf_count(ty: &Ty) -> usize {
    if tracked(ty) {
        1
    } else {
        fields(ty).iter().map(|f| leaf_count(&f.ty)).sum()
    }
}

// One node per tracked field, including fields nested in other records.
// Copies, projections and CFG edges must agree on the same backing value.
#[derive(Default)]
struct Leaf {
    value: usize,
    links: Vec<usize>,
    seed: Option<(usize, usize)>, // (owner, block that captured it)
    opaque: bool,
}

#[derive(Default)]
pub(super) struct Views {
    pub fields: HashMap<usize, HashSet<usize>>,
    types: HashMap<usize, String>,
}

impl Views {
    pub fn local_type(&self, id: usize) -> Option<&str> {
        self.types.get(&id).map(String::as_str)
    }
}

fn local_type(
    ty: &Ty,
    owners: &[Option<usize>],
    ordinary: &impl Fn(&Ty) -> Option<String>,
) -> Option<String> {
    if owners.iter().all(Option::is_none) {
        return ordinary(ty);
    }
    if tracked(ty) {
        return Some("()".into());
    }
    let mut at = 0;
    let mut items = Vec::new();
    for f in fields(ty) {
        let next = at + leaf_count(&f.ty);
        items.push(local_type(&f.ty, &owners[at..next], ordinary)?);
        at = next;
    }
    Some(super::host::tuple(items))
}

fn projection(p: &Checked, op: &Instruction, values: &[Range<usize>]) -> Option<usize> {
    let Instruction::Apply(op, args) = op else {
        return None;
    };
    let (base, index) = match op {
        Operator::Field(name) => {
            let base = args[0];
            (
                base,
                fields(&p.steps[base].ty)
                    .iter()
                    .position(|f| &f.name == name)?,
            )
        }
        Operator::Capture(i) => (args[0], *i),
        _ => return None,
    };
    let prior = fields(&p.steps[base].ty).get(..index)?;
    Some(values[base].start + prior.iter().map(|f| leaf_count(&f.ty)).sum::<usize>())
}

fn connect(leaves: &mut [Leaf], left: Range<usize>, right: Range<usize>) {
    for (a, b) in left.zip(right) {
        leaves[a].links.push(b);
        leaves[b].links.push(a);
    }
}

pub(super) fn analyze(
    p: &Checked,
    rw: &mut Rewrites,
    ordinary: impl Fn(&Ty) -> Option<String>,
) -> Views {
    use Instruction::{Alias, Apply, BlockArgument};
    use Operator::{Capture, Closure, Construct, Field, Index, Length};

    if !p.steps.iter().any(|step| {
        matches!(&step.instruction,
        Apply(Construct(_) | Closure(_), args) if args.iter().any(|&arg| tracked(&p.steps[arg].ty)))
    }) {
        return Views::default();
    }
    let instruction = |id: usize| rw.instructions.get(&id).unwrap_or(&p.steps[id].instruction);
    let mut leaves = Vec::<Leaf>::new();
    let mut values = Vec::<Range<usize>>::with_capacity(p.steps.len());
    let mut packed = Vec::new();
    let mut reads = Vec::new();
    for (id, step) in p.steps.iter().enumerate() {
        let start = leaves.len();
        let op = instruction(id);
        let projection = projection(p, op, &values);
        // Allocations and standalone block parameters remain owners. A field
        // projection or SSA alias can instead read its original value.
        let count = if step.analysis_only {
            0
        } else if tracked(&step.ty) {
            usize::from(projection.is_some() || matches!(op, Alias(_)))
        } else {
            leaf_count(&step.ty)
        };
        leaves.resize_with(start + count, || Leaf {
            value: id,
            ..Leaf::default()
        });
        let output = start..leaves.len();
        values.push(output.clone());
        if step.analysis_only {
            continue;
        }
        match op {
            Alias(arg) => {
                if tracked(&step.ty) && values[*arg].is_empty() {
                    leaves[start].seed = Some((*arg, step.block));
                }
                connect(&mut leaves, output, values[*arg].clone());
            }
            Apply(Construct(_) | Closure(_), args) if !fields(&step.ty).is_empty() => {
                let mut at = start;
                for (i, &arg) in args.iter().enumerate() {
                    let width = leaf_count(&p.steps[arg].ty);
                    if tracked(&p.steps[arg].ty) {
                        packed.push((at, id, i));
                        if values[arg].is_empty() {
                            leaves[at].seed = Some((arg, step.block));
                        }
                    }
                    connect(&mut leaves, at..at + width, values[arg].clone());
                    at += width;
                }
            }
            Apply(Field(_) | Capture(_), _) if let Some(first) = projection => {
                let width = output.len();
                connect(&mut leaves, output, first..first + width);
            }
            BlockArgument(_) if step.block != 0 => {}
            Apply(Length | Index, args) if scalar_vector(&p.steps[args[0]].ty) => {
                if !values[args[0]].is_empty() {
                    reads.push((id, 0, values[args[0]].start));
                }
                for &arg in &args[1..] {
                    for i in values[arg].clone() {
                        leaves[i].opaque = true;
                    }
                }
            }
            Apply(Operator::Nchar | Operator::Regex(_), args) => {
                for (index, &arg) in args.iter().enumerate() {
                    if !values[arg].is_empty() {
                        reads.push((id, index, values[arg].start));
                    }
                }
            }
            _ => {
                for i in output.chain(op.inputs().iter().flat_map(|&arg| values[arg].clone())) {
                    leaves[i].opaque = true;
                }
            }
        }
    }
    if packed.is_empty() {
        return Views::default();
    }
    let mut predecessors = vec![vec![]; p.blocks.len()];
    for (block, b) in p.blocks.iter().enumerate() {
        match &b.end {
            Some(Terminator::Jump { to, args }) => {
                if let Some(c) = b.chunks_loop {
                    // The native chunk loop can also read the cursor directly.
                    for id in [c.source, *args.last().expect("checked chunk cursor")] {
                        for i in values[id].clone() {
                            leaves[i].opaque = true;
                        }
                    }
                }
                predecessors[*to].push(block);
                for (&from, &dest) in args.iter().zip(&p.blocks[*to].arguments) {
                    if tracked(&p.steps[from].ty) {
                        // A value passed independently of its record is a snapshot.
                        for i in values[from].clone() {
                            leaves[i].opaque = true;
                        }
                    } else {
                        connect(&mut leaves, values[from].clone(), values[dest].clone());
                    }
                }
            }
            Some(Terminator::Branch { yes, no, .. }) => {
                predecessors[*yes].push(block);
                predecessors[*no].push(block);
            }
            Some(Terminator::Panic(message)) => {
                for i in values[*message].clone() {
                    leaves[i].opaque = true;
                }
            }
            _ => {}
        }
    }
    for &out in &p.outputs {
        for i in values[out].clone() {
            leaves[i].opaque = true;
        }
    }
    let owners = backing_owners(&leaves, p, &predecessors);
    let mut views = Views::default();
    for (id, range) in values.into_iter().enumerate() {
        let roots = &owners[range];
        if roots.iter().any(Option::is_some) {
            let Some(ty) = local_type(&p.steps[id].ty, roots, &ordinary) else {
                return Views::default();
            };
            views.types.insert(id, ty);
        }
    }
    for (leaf, id, field) in packed {
        if owners[leaf].is_some() {
            views.fields.entry(id).or_default().insert(field);
        }
    }
    for (id, index, leaf) in reads {
        if let Some(owner) = owners[leaf]
            && let Apply(op, args) = rw.instructions.get(&id).unwrap_or(&p.steps[id].instruction)
        {
            let mut args = args.clone();
            args[index] = owner;
            rw.instructions.insert(id, Apply(op.clone(), args));
        }
    }
    views
}

fn backing_owners(leaves: &[Leaf], p: &Checked, predecessors: &[Vec<usize>]) -> Vec<Option<usize>> {
    let mut seen = vec![false; leaves.len()];
    let mut owners = vec![None; leaves.len()];
    let mut reentry = HashMap::new();
    let mut bypass = HashMap::new();
    for first in 0..leaves.len() {
        if std::mem::replace(&mut seen[first], true) {
            continue;
        }
        let mut group = vec![first];
        let mut next = 0;
        while next < group.len() {
            for &other in &leaves[group[next]].links {
                if !std::mem::replace(&mut seen[other], true) {
                    group.push(other);
                }
            }
            next += 1;
        }
        let seeds = || group.iter().filter_map(|&i| leaves[i].seed);
        let Some((owner, _)) = seeds().next() else {
            continue;
        };
        if group.iter().any(|&i| leaves[i].opaque) || seeds().any(|(id, _)| id != owner) {
            continue;
        }
        // An SSA definition inside an outer loop can acquire a different
        // value on re-entry. Keep the captured snapshot if that can happen.
        let block = p.steps[owner].block;
        let prior = reentry.entry(block).or_insert_with(|| {
            let mut prior = HashSet::new();
            let mut work = predecessors[block].clone();
            while let Some(b) = work.pop() {
                if prior.insert(b) {
                    work.extend_from_slice(&predecessors[b]);
                }
            }
            prior
        });
        if seeds().any(|(_, captured)| prior.contains(&captured)) {
            // Within an outer iteration the owner may change on the next visit.
            // The owner must strictly dominate each carrier's definition.
            // A loop parameter carrying an older snapshot fails this test.
            let outside = bypass.entry(block).or_insert_with(|| {
                let mut seen = HashSet::new();
                let mut work = vec![0];
                while let Some(b) = work.pop() {
                    if b == block || !seen.insert(b) {
                        continue;
                    }
                    match p.blocks[b].end {
                        Some(Terminator::Jump { to, .. }) => work.push(to),
                        Some(Terminator::Branch { yes, no, .. }) => work.extend([yes, no]),
                        _ => {}
                    }
                }
                seen
            });
            if group.iter().any(|&i| {
                let id = leaves[i].value;
                let step = &p.steps[id];
                outside.contains(&step.block)
                    || step.block == block
                        && (id <= owner
                            || matches!(step.instruction, Instruction::BlockArgument(_)))
            }) {
                continue;
            }
        }
        for i in group {
            owners[i] = Some(owner);
        }
    }
    owners
}
