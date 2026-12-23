use super::{chunks::Chunk, slice_loop::SliceLoop};
use crate::{
    check::{
        Block, Instruction, Step, Terminator,
        graph::{entry_once, successors, visit},
    },
    storage::live::VecMoves,
    value::{Operator, Value},
};
use std::{collections::HashMap, fmt::Write};

enum Part {
    Forward(usize),
    Loop(usize),
    Body(usize),
    End,
}

/// Forward edges leave a labelled Rust block. Back edges restart a Rust loop.
/// The flat form also represents control flow with multiple entries to a cycle.
#[derive(Clone, Copy)]
pub(super) enum Edges<'a> {
    Direct(&'a [usize]),
    Flat,
    Fallthrough,
}

impl Edges<'_> {
    fn jump(self, to: usize) -> String {
        match self {
            Self::Direct(loops) if loops.contains(&to) => format!("continue 'l{to};"),
            Self::Direct(_) => format!("break 'b{to};"),
            Self::Flat => format!("block = {to};"),
            Self::Fallthrough => unreachable!("a straight-line block falls through"),
        }
    }

    pub(super) fn write_jump(self, rust: &mut String, indent: &str, to: usize) {
        if !matches!(self, Self::Fallthrough) {
            writeln!(rust, "{indent}{}", self.jump(to)).unwrap();
        }
    }

    pub fn branch(self, condition: &str, yes: usize, no: usize) -> String {
        match self {
            Self::Direct(_) => format!(
                "if {condition} {{ {} }} else {{ {} }}",
                self.jump(yes),
                self.jump(no)
            ),
            Self::Flat => format!("block = if {condition} {{ {yes} }} else {{ {no} }};"),
            Self::Fallthrough => unreachable!("a straight-line block has no branch"),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Values<'a>(
    pub &'a [Step],
    pub &'a VecMoves,
    pub &'a [bool],
    pub &'a std::collections::BTreeMap<usize, String>,
);

impl Values<'_> {
    pub(super) fn take(self, site: usize, input: usize) -> Option<String> {
        self.1.step(site, input).then(|| super::host::take(input))
    }

    fn name(self, id: usize) -> String {
        format!("_value{id}")
    }

    fn assign(self, rust: &mut String, indent: &str, block: usize, dest: &[usize], args: &[usize]) {
        let Self(steps, moves, static_inputs, views) = self;
        // A loop may conservatively carry an unchanged owner. Reassigning its
        // Rust local to its own clone adds a retain/release on every iteration.
        let keep = |dest, source| {
            dest != source && moves.owner(dest).is_none() && !moves.unused_param(dest)
        };
        let kept;
        let (dest, args) = if dest.iter().zip(args).any(|(&d, &s)| !keep(d, s)) {
            kept = dest
                .iter()
                .copied()
                .zip(args.iter().copied())
                .filter(|&(d, s)| keep(d, s))
                .unzip::<_, _, Vec<_>, Vec<_>>();
            (kept.0.as_slice(), kept.1.as_slice())
        } else {
            (dest, args)
        };
        let target = |id: usize| {
            if static_inputs[id] {
                format!("_static{id}")
            } else {
                self.name(id)
            }
        };
        let read = |dest: usize, id| {
            if static_inputs[dest] {
                return format!("_static{id}");
            }
            if views.contains_key(&id) {
                if steps[id].ty == crate::value::Ty::String {
                    return format!("_value{id}.to_owned()");
                }
                if matches!(steps[id].ty, crate::value::Ty::Enum(_)) {
                    return format!("_value{id}.map(str::to_owned)");
                }
            }
            moves
                .edge(block, id)
                .then(|| super::host::take(id))
                .unwrap_or_else(|| super::host::value(steps, id))
        };
        // A backedge can swap two locals. Evaluate all sources before writing.
        match (dest, args) {
            ([], []) => (),
            ([d], [s]) => writeln!(rust, "{indent}{} = {};", target(*d), read(*d, *s)).unwrap(),
            _ => {
                let targets = dest
                    .iter()
                    .map(|&id| target(id))
                    .collect::<Vec<_>>()
                    .join(", ");
                let src = args
                    .iter()
                    .zip(dest)
                    .map(|(&id, &d)| read(d, id))
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(rust, "{indent}({targets},) = ({src},);").unwrap();
            }
        }
    }
}

pub(super) fn panic_arguments(step: &Step, steps: &[Step]) -> Option<String> {
    match &step.instruction {
        Instruction::Literal(Value::String(_)) => Some(String::new()),
        Instruction::Apply(Operator::Format(plan), ids) => {
            let mut args = format!("{:?}", plan.template());
            for (spec, &id) in plan.specs().zip(ids) {
                if spec.diagnostic_value(&steps[id].ty) {
                    // The host emitter knows how the aggregate is stored.
                    return None;
                }
                write!(args, ", _value{id}").unwrap();
            }
            Some(args)
        }
        _ => None,
    }
}

#[derive(Clone, Copy, Default)]
pub(super) enum LoopItem {
    #[default]
    None,
    Element(usize),
    Chunk {
        item: usize,
        full_width: Option<usize>,
    },
}

pub(super) struct Loops {
    pub scans: HashMap<usize, SliceLoop>,
    pub chunks: HashMap<usize, Chunk>,
}

impl Loops {
    fn region(&self, id: usize, block: &Block) -> Option<crate::check::RangeLoop> {
        block
            .range_loop
            .or_else(|| self.chunks.get(&id).map(|c| c.cursor.region))
    }
}

pub(super) fn write<E>(
    rust: &mut String,
    blocks: &[Block],
    values: Values<'_>,
    loops: &Loops,
    result: &str,
    testing: bool,
    mut steps: impl FnMut(&mut String, usize, &str, LoopItem) -> Result<(), E>,
) -> Result<(), E> {
    walk(rust, blocks, loops, |rust, id, indent, edges| {
        if let Some(scan) = loops.scans.get(&id) {
            let Some(Terminator::Jump { args, .. }) = &blocks[scan.body].end else {
                unreachable!()
            };
            writeln!(
                rust,
                "{indent}for element in _value{}.iter_from(_value{}) {{",
                scan.view, scan.index
            )
            .unwrap();
            let inside = format!("{indent}    ");
            steps(rust, scan.body, &inside, LoopItem::Element(scan.item))?;
            values.assign(rust, &inside, scan.body, &blocks[id].arguments, args);
            writeln!(rust, "{indent}}}").unwrap();
            edges.write_jump(rust, indent, scan.exit);
            return Ok(());
        }
        steps(rust, id, indent, LoopItem::None)?;
        match blocks[id].end.as_ref().expect("checked block terminator") {
            Terminator::Return => writeln!(rust, "{indent}return Ok({result});").unwrap(),
            Terminator::Panic(message) => {
                let step = &values.0[*message];
                if testing {
                    let location = step.artifact_location();
                    writeln!(rust, "{indent}__airr_record_panic({location:?});").unwrap();
                }
                let args = panic_arguments(step, values.0)
                    .unwrap_or_else(|| format!("{:?}, {}", "{}", values.name(*message)));
                writeln!(rust, "{indent}panic!({args})").unwrap();
            }
            Terminator::Branch { condition, yes, no } => {
                let test = values.name(*condition);
                writeln!(rust, "{indent}{}", edges.branch(&test, *yes, *no)).unwrap();
            }
            Terminator::Jump { to, args } => {
                let params = &blocks[*to].arguments;
                if let Some(range) = loops.region(id, &blocks[id]) {
                    let Some(Terminator::Jump { args: next, .. }) = &blocks[range.body].end else {
                        unreachable!("checked iterator body returns to its header");
                    };
                    let (cursor, carried) = args.split_last().expect("checked iterator cursor");
                    let params = &params[..carried.len()];
                    values.assign(rust, indent, id, params, carried);
                    let item = values.name(range.item);
                    let cursor_field = |index| {
                        let field = super::host::cursor_field(&values.0[*cursor].ty, index);
                        format!("{}.{field}", values.name(*cursor))
                    };
                    let inside = format!("{indent}    ");
                    let mut body = |rust: &mut String, binding| {
                        steps(rust, range.body, &inside, binding)?;
                        values.assign(rust, &inside, range.body, params, &next[..carried.len()]);
                        writeln!(rust, "{indent}}}").unwrap();
                        Ok::<(), E>(())
                    };
                    if let Some(chunk) = loops.chunks.get(&id) {
                        chunk.write(
                            rust,
                            indent,
                            cursor_field,
                            &item,
                            &values.0[chunk.cursor.width],
                            body,
                        )?;
                    } else {
                        writeln!(rust, "{indent}for {item} in {}..{} {{", cursor_field(0), cursor_field(1)).unwrap();
                        body(rust, LoopItem::None)?;
                    }
                    edges.write_jump(rust, indent, range.exit);
                } else {
                    values.assign(rust, indent, id, params, args);
                    edges.write_jump(rust, indent, *to);
                }
            }
        }
        Ok(())
    })
}

fn walk<E>(
    rust: &mut String,
    blocks: &[Block],
    loops: &Loops,
    mut emit: impl FnMut(&mut String, usize, &str, Edges<'_>) -> Result<(), E>,
) -> Result<(), E> {
    if blocks.len() == 1 && matches!(blocks[0].end, Some(Terminator::Return)) {
        return emit(rust, 0, "    ", Edges::Direct(&[]));
    }
    let successors: Vec<Vec<usize>> = blocks
        .iter()
        .enumerate()
        .map(|(id, b)| {
            if let Some(scan) = loops.scans.get(&id) {
                return vec![scan.exit];
            }
            if let Some(range) = loops.region(id, b) {
                return vec![range.exit];
            }
            successors(b)
        })
        .collect();
    // Folding a range can leave only sequential blocks. Emit them in one scope.
    let mut at = 0;
    let mut chain = Vec::new();
    while chain.len() < blocks.len() {
        chain.push(at);
        match successors[at].as_slice() {
            [next] => at = *next,
            [] => {
                for id in chain {
                    emit(rust, id, "    ", Edges::Fallthrough)?;
                }
                return Ok(());
            }
            _ => break,
        }
    }
    if let Some(parts) = layout(&successors) {
        let mut scopes = vec![];
        let mut loops = vec![];
        for part in parts {
            let indent = "    ".repeat(1 + scopes.len());
            match part {
                Part::Body(id) => emit(rust, id, &indent, Edges::Direct(&loops))?,
                Part::Forward(id) => {
                    writeln!(rust, "{indent}'b{id}: {{").unwrap();
                    scopes.push(false);
                }
                Part::Loop(id) => {
                    writeln!(rust, "{indent}'l{id}: loop {{").unwrap();
                    loops.push(id);
                    scopes.push(true);
                }
                Part::End => {
                    if scopes.pop().unwrap() {
                        loops.pop();
                    }
                    writeln!(rust, "{}}}", &indent[4..]).unwrap();
                }
            }
        }
        return Ok(());
    }
    // Keep an entry that executes only once outside the dispatch loop. Locals
    // borrowing its backing vectors then live across all subsequent blocks.
    let entry_once = entry_once(blocks);
    rust.push_str("    let mut block = 0usize;\n");
    if entry_once {
        emit(rust, 0, "    ", Edges::Flat)?;
    }
    rust.push_str("    loop {\n        match block {\n");
    let mut reachable = vec![false; blocks.len()];
    let mut pending = vec![0];
    while let Some(id) = pending.pop() {
        if !std::mem::replace(&mut reachable[id], true) {
            pending.extend(&successors[id]);
        }
    }
    for id in (usize::from(entry_once)..blocks.len()).filter(|&id| reachable[id]) {
        writeln!(rust, "            {id} => {{").unwrap();
        emit(rust, id, "                ", Edges::Flat)?;
        rust.push_str("            }\n");
    }
    rust.push_str("            _ => unreachable!(),\n        }\n    }\n");
    Ok(())
}

fn layout(edges: &[Vec<usize>]) -> Option<Vec<Part>> {
    let mut reachable = vec![];
    visit(0, edges, &mut vec![true; edges.len()], &mut reachable);
    let mut preds = vec![vec![]; edges.len()];
    for &from in &reachable {
        for &to in &edges[from] {
            preds[to].push(from);
        }
    }
    let mut parts = vec![];
    region(edges, &preds, &reachable, None, 0, &mut parts)?;
    Some(parts)
}

// Order strongly connected components so every edge between them goes
// forward. Removing a loop header exposes nested loops in its body.
fn region(
    edges: &[Vec<usize>],
    preds: &[Vec<usize>],
    nodes: &[usize],
    header: Option<usize>,
    mut depth: usize,
    parts: &mut Vec<Part>,
) -> Option<()> {
    // Bound the actual nesting seen by rustc (and by the recursive loop walk).
    const MAX_DEPTH: usize = 64;
    if depth > MAX_DEPTH {
        return None;
    }
    let mut pending = vec![false; edges.len()];
    for &id in nodes {
        pending[id] = Some(id) != header;
    }
    let mut remaining = pending.clone();
    let mut order = vec![];
    for &id in nodes {
        visit(id, edges, &mut pending, &mut order);
    }
    let mut components = vec![];
    let mut component_of = vec![usize::MAX; edges.len()];
    if let Some(id) = header {
        component_of[id] = 0;
        components.push((id, vec![id]));
    }
    for id in order.into_iter().rev() {
        if !remaining[id] {
            continue;
        }
        let mut members = vec![];
        visit(id, preds, &mut remaining, &mut members);
        let index = components.len();
        for &member in &members {
            component_of[member] = index;
        }
        // An edge entering the middle of a cycle cannot jump into a Rust loop.
        let mut entries = members
            .iter()
            .copied()
            .filter(|&v| v == 0 || preds[v].iter().any(|&p| component_of[p] != index));
        let entry = entries.next()?;
        if entries.next().is_some() {
            return None;
        }
        components.push((entry, members));
    }
    // A forward label need only enclose its incoming edges. If two label
    // intervals cross, open the later destination around the earlier one.
    // Completed, disjoint diamonds can then sit side by side in a long loop.
    let mut open = vec![vec![]; components.len()];
    let mut intervals = Vec::<(usize, usize)>::new();
    for (end, (entry, _)) in components.iter().enumerate().skip(1) {
        let mut start = preds[*entry]
            .iter()
            .map(|&p| component_of[p])
            .filter(|&p| p < end)
            .min()?;
        while let Some(&(lo, hi)) = intervals.last() {
            if hi <= start {
                break;
            }
            start = start.min(lo);
            intervals.pop();
        }
        intervals.push((start, end));
        open[start].push(*entry);
    }
    for (i, (id, members)) in components.into_iter().enumerate() {
        if i > 0 {
            parts.push(Part::End);
            depth -= 1;
        }
        depth += open[i].len();
        if depth > MAX_DEPTH {
            return None;
        }
        parts.extend(open[i].iter().rev().map(|&entry| Part::Forward(entry)));
        if header != Some(id) && (members.len() > 1 || edges[id].contains(&id)) {
            parts.push(Part::Loop(id));
            region(edges, preds, &members, Some(id), depth + 1, parts)?;
            parts.push(Part::End);
        } else {
            parts.push(Part::Body(id));
        }
    }
    Some(())
}
