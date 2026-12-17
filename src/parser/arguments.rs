//! Recover the arguments of a direct call before evaluating any of them.
//! Erased arguments must never enter the ordinary expression stack.
use super::{Access, Expr, Position};

type Nodes<'s, 'a> = &'s [(Expr<'a>, Position)];

pub(crate) struct DirectCall<'s, 'a> {
    pub name: &'s str,
    pub len: usize,
    pub args: Vec<(Option<&'a str>, Nodes<'s, 'a>)>,
}

impl<'s, 'a> DirectCall<'s, 'a> {
    pub fn prefix(nodes: Nodes<'s, 'a>) -> Option<Self> {
        let (
            Expr::Callee {
                name,
                dotted: false,
            },
            start,
        ) = nodes.first()?
        else {
            return None;
        };
        // Nested evidence usually spans its entire argument slice. Looking
        // at the last node first avoids scanning the tail at every step.
        let matches_call = |(op, pos): &(Expr<'a>, Position)| {
            pos == start && matches!(op, Expr::Call { name: path, .. } if path == name)
        };
        let end = if matches_call(nodes.last()?) {
            nodes.len() - 1
        } else {
            nodes.iter().position(matches_call)?
        };
        let Expr::Call {
            arguments, types, ..
        } = &nodes[end].0
        else {
            return None;
        };
        if !types.is_empty() {
            return None;
        }
        let mut cursor = end;
        let mut args = Vec::with_capacity(arguments.len());
        for arg in arguments.iter().rev() {
            if arg.access != Access::Read {
                return None;
            }
            let last = cursor.checked_sub(1)?;
            let Expr::ArgumentValue(len) = nodes[last].0 else {
                return None;
            };
            if len == 0 {
                return None;
            }
            cursor = last.checked_sub(len)?;
            args.push((arg.label, &nodes[cursor..last]));
        }
        args.reverse();
        (cursor == 1).then_some(Self {
            name,
            args,
            len: end + 1,
        })
    }

    pub fn exact(nodes: Nodes<'s, 'a>) -> Option<Self> {
        Self::prefix(nodes).filter(|call| call.len == nodes.len())
    }

    pub fn single(&self) -> Option<Nodes<'s, 'a>> {
        match self.args.as_slice() {
            [(None, value)] => Some(*value),
            _ => None,
        }
    }
}
