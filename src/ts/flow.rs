//! Recover nested if/else statements when each pair of arms has a common
//! continuation. Never duplicate a shared block or reorder its side effects.
use super::{Checked, Terminator};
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
    Else,
    End,
}

pub(super) fn structured(p: &Checked) -> Option<Vec<Part>> {
    let mut incoming = vec![0; p.blocks.len()];
    for (i, b) in p.blocks.iter().enumerate() {
        for next in successors(b) {
            if next <= i {
                return None;
            }
            incoming[next] += 1;
        }
    }
    let mut plan = Vec::new();
    region(p, 0, &incoming, 0, &mut plan).filter(|&(end, _)| end == p.blocks.len())?;
    Some(plan)
}

// Return the next shared block and the number of its incoming edges consumed.
fn region(
    p: &Checked,
    mut i: usize,
    incoming: &[usize],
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
                if incoming[*to] > 1 {
                    return Some((*to, 1));
                }
                i = *to;
            }
            Terminator::Branch { yes, no, .. } => {
                if incoming[*yes] != 1 || incoming[*no] != 1 {
                    return None;
                }
                let (a, left) = region(p, *yes, incoming, depth + 1, out)?;
                out.push(Part::Else);
                let (b, right) = region(p, *no, incoming, depth + 1, out)?;
                out.push(Part::End);
                // The enclosing branch may also target this join. Its
                // continuation would otherwise be emitted in both arms.
                if a != b {
                    return None;
                }
                if a < p.blocks.len() && incoming[a] > left + right {
                    return Some((a, left + right));
                }
                i = a;
            }
        }
    }
    Some((i, 0))
}
