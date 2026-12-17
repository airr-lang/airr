//! Traversal of the checked control-flow graph, before backend-specific loop folding.
use super::{Block, Terminator};

pub(crate) fn entry_once(blocks: &[Block]) -> bool {
    !blocks.iter().any(|b| match b.end {
        Some(Terminator::Jump { to, .. }) => to == 0,
        Some(Terminator::Branch { yes, no, .. }) => yes == 0 || no == 0,
        _ => false,
    })
}

pub(crate) fn successors(b: &Block) -> Vec<usize> {
    match b.end {
        Some(Terminator::Jump { to, .. }) => vec![to],
        Some(Terminator::Branch { yes, no, .. }) => vec![yes, no],
        _ => vec![],
    }
}

/// Outermost cyclic components of the original CFG. Include nested loops
/// and both sides of branches, excluding unreachable blocks.
pub(crate) fn cycles(blocks: &[Block]) -> Vec<Vec<usize>> {
    let edges: Vec<_> = blocks.iter().map(successors).collect();
    let mut order = vec![];
    visit(0, &edges, &mut vec![true; blocks.len()], &mut order);
    let mut preds = vec![vec![]; blocks.len()];
    let mut pending = vec![false; blocks.len()];
    for &from in &order {
        pending[from] = true;
        for &to in &edges[from] {
            preds[to].push(from);
        }
    }
    let mut cycles = vec![];
    for id in order.into_iter().rev() {
        if pending[id] {
            let mut members = vec![];
            visit(id, &preds, &mut pending, &mut members);
            if members.len() > 1 || edges[id].contains(&id) {
                cycles.push(members);
            }
        }
    }
    cycles
}

pub(crate) fn visit(id: usize, edges: &[Vec<usize>], pending: &mut [bool], order: &mut Vec<usize>) {
    if !std::mem::take(&mut pending[id]) {
        return;
    }
    let mut stack = vec![(id, edges[id].iter())];
    while let Some((id, next)) = stack.last_mut() {
        if let Some(&to) = next.next() {
            if std::mem::take(&mut pending[to]) {
                stack.push((to, edges[to].iter()));
            }
        } else {
            order.push(*id);
            stack.pop();
        }
    }
}
