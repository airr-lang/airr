//! Recover branches and loops without duplicating a shared block or
//! reordering its side effects.
use super::{Checked, Emit, Instruction, Locals, Terminator, Ty};
use crate::check::graph::successors;

// Skip only jumps that forward the call's result unchanged. Any other
// instruction, including cleanup and postconditions, needs the original frame.
pub(super) fn tail_calls(
    p: &Checked,
    index: usize,
    blocks: &[Vec<(usize, String)>],
) -> Option<std::collections::BTreeSet<usize>> {
    use crate::{check::Instruction, value::Operator};
    let mut tail = std::collections::BTreeSet::new();
    for (mut block, code) in blocks.iter().enumerate() {
        let Some(&(id, _)) = code.last() else {
            continue;
        };
        let Instruction::Apply(Operator::Call(call), _) = &p.steps[id].instruction else {
            continue;
        };
        if call.index != index {
            continue;
        }
        let mut result = id;
        while let Some(Terminator::Jump { to, args }) = &p.blocks[block].end {
            if *to <= block || !blocks[*to].is_empty() || args.as_slice() != [result] {
                break;
            }
            block = *to;
            result = p.blocks[block].arguments[0];
        }
        if matches!(p.blocks[block].end, Some(Terminator::Return)) && p.outputs == [result] {
            tail.insert(id);
        }
    }
    (!tail.is_empty()).then_some(tail)
}

pub(super) enum Part {
    Block(usize),
    While(usize),
    RangeBody(usize),
    Else,
    End,
}

// A synchronous script can live at module scope if it falls through to
// its only return. Keep host expressions isolated from user bindings.
pub(super) fn top_level(p: &Checked, plan: &[Part]) -> bool {
    p.functions.is_empty()
        && !super::suspends(p)
        && !p
            .steps
            .iter()
            .any(|s| matches!(s.instruction, Instruction::TsCall(..)))
        && matches!(plan.last(), Some(Part::Block(i)) if matches!(p.blocks[*i].end, Some(Terminator::Return)))
        && p.blocks
            .iter()
            .filter(|b| matches!(b.end, Some(Terminator::Return)))
            .count()
            == 1
}

// Return directly from each arm only if the final block just forwards
// its argument. Even one cleanup instruction requires the original join.
pub(super) fn return_join(p: &Checked, locals: &Locals) -> Option<usize> {
    let &[output] = p.outputs.as_slice() else {
        return None;
    };
    let i = p.steps[output].block;
    (i != 0
        && p.blocks[i].arguments == [output]
        && matches!(p.blocks[i].end, Some(Terminator::Return))
        && !p.steps.iter().enumerate().any(|(id, s)| {
            s.block == i && id != output && !s.analysis_only && locals.emit[id] != Emit::Skip
        }))
    .then_some(i)
}

#[derive(Clone, Default)]
struct Block {
    incoming: usize,
    back: usize,
    statements: bool,
    range_header: Option<usize>,
}

pub(super) fn structured(p: &Checked, locals: &mut Locals) -> Option<Vec<Part>> {
    if p.blocks.len() == 1
        && matches!(
            p.blocks[0].end,
            Some(Terminator::Return | Terminator::Panic(_))
        )
    {
        return Some(vec![Part::Block(0)]);
    }
    let mut blocks = vec![Block::default(); p.blocks.len()];
    for (i, b) in p.blocks.iter().enumerate() {
        if let Some(range) = b.range_loop {
            for block in &mut blocks[range.header..range.body] {
                block.range_header = Some(range.header);
            }
        }
        for next in successors(b) {
            if next <= i {
                if !matches!(b.end, Some(Terminator::Jump { .. })) || next == 0 {
                    return None;
                }
                blocks[next].back += 1;
            }
            blocks[next].incoming += 1;
        }
    }
    for (id, s) in p.steps.iter().enumerate() {
        if !s.analysis_only
            && s.ty != Ty::Type
            && !matches!(locals.emit[id], Emit::Skip | Emit::Inline)
            && !matches!(s.instruction, Instruction::BlockArgument(_))
        {
            blocks[s.block].statements = true;
        }
    }
    let mut plan = Vec::new();
    region(p, 0, &blocks, 0, &mut plan).filter(|&(end, _)| end == p.blocks.len())?;
    // Commit local rewrites only after the entire layout succeeded.
    for part in &plan {
        if let Part::Block(i) = *part
            && let Some(Terminator::Jump { to, args }) = &p.blocks[i].end
            && *to > i
            && blocks[*to].back > 0
        {
            let mut initial = args.as_slice();
            if let Some(range) = p.blocks[i].range_loop {
                let (&cursor, carried) = initial.split_last().expect("checked range cursor");
                initial = carried;
                locals.emit[range.item] = Emit::Skip;
                if range_fields(p, locals, cursor).is_some() {
                    locals.emit[cursor] = Emit::Skip;
                }
            }
            for (&src, &dst) in initial.iter().zip(&p.blocks[*to].arguments) {
                // A loop may update the original binding only if no snapshot
                // of that SSA value survives the initial transfer.
                if locals.uses[src] == 1
                    && p.steps[src].block == i
                    && p.steps[src].binding_name.is_some()
                    && locals.emit[src] == Emit::Value
                    && !matches!(p.steps[src].instruction, Instruction::BlockArgument(_))
                {
                    locals.emit[src] = Emit::Mutable;
                    locals.emit[dst] = Emit::Skip;
                    locals.names[dst] = locals.names[src].clone();
                }
            }
        }
    }
    // A checked RangeLoop consumes the standard iterator internally. Keep
    // its carried values, excluding the cursor replaced by the for counter.
    for (id, s) in p.steps.iter().enumerate() {
        if let Some(header) = blocks[s.block].range_header {
            let carried = s.block == header
                && matches!(s.instruction, Instruction::BlockArgument(_))
                && p.blocks[header].arguments.last() != Some(&id);
            if !carried {
                locals.emit[id] = Emit::Skip;
            }
        }
    }
    Some(plan)
}

pub(super) fn range_fields(p: &Checked, locals: &Locals, id: usize) -> Option<[usize; 2]> {
    if locals.uses[id] == 1
        && p.steps[id].binding_name.is_none()
        && let Instruction::Apply(crate::value::Operator::Construct(_), args) =
            &p.steps[id].instruction
        && let &[lo, hi] = args.as_slice()
    {
        return Some([lo, hi]);
    }
    None
}

// Return the next shared block and the number of its incoming edges consumed.
fn region(
    p: &Checked,
    mut i: usize,
    blocks: &[Block],
    depth: usize,
    out: &mut Vec<Part>,
) -> Option<(usize, usize)> {
    if depth > 64 {
        return None;
    }
    while i < p.blocks.len() {
        out.push(Part::Block(i));
        match p.blocks[i].end.as_ref()? {
            Terminator::Return | Terminator::Panic(_) => return Some((p.blocks.len(), 0)),
            Terminator::Jump { to, .. } => {
                if let Some(range) = p.blocks[i].range_loop {
                    out.push(Part::RangeBody(range.body));
                    out.push(Part::End);
                    i = range.exit;
                    continue;
                }
                let header = &blocks[*to];
                if *to > i && header.back > 0 && header.incoming == header.back + 1 {
                    // Everything that computes the test must fit inside the
                    // condition so it runs again on every iteration.
                    let Terminator::Branch { yes, no, .. } = p.blocks[*to].end.as_ref()? else {
                        return None;
                    };
                    if header.statements || blocks[*yes].incoming != 1 || blocks[*no].incoming != 1
                    {
                        return None;
                    }
                    out.push(Part::While(*to));
                    let (end, used) = region(p, *yes, blocks, depth + 1, out)?;
                    if end != *to || used != header.back {
                        return None;
                    }
                    out.push(Part::End);
                    i = *no;
                    continue;
                }
                if header.incoming > 1 || *to <= i {
                    return Some((*to, 1));
                }
                i = *to;
            }
            Terminator::Branch { yes, no, .. } => {
                if blocks[*yes].incoming != 1 || blocks[*no].incoming != 1 {
                    return None;
                }
                let (a, left) = region(p, *yes, blocks, depth + 1, out)?;
                let before_else = out.len();
                out.push(Part::Else);
                let (b, right) = region(p, *no, blocks, depth + 1, out)?;
                if out.len() == before_else + 2
                    && !blocks[*no].statements
                    && matches!(&p.blocks[*no].end, Some(Terminator::Jump {args, ..}) if args.is_empty())
                {
                    out.truncate(before_else);
                }
                out.push(Part::End);
                // The enclosing branch may also target this join. Its
                // continuation would otherwise be emitted in both arms.
                if a != b {
                    return None;
                }
                if a < p.blocks.len() && (blocks[a].incoming > left + right || blocks[a].back > 0) {
                    return Some((a, left + right));
                }
                i = a;
            }
        }
    }
    Some((i, 0))
}
