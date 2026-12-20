use super::{Step, checked_index, take};
use crate::storage::Access;

pub(super) fn expression(steps: &[Step], id: usize, access: Access) -> String {
    let read = |step: usize, v, i| {
        checked_index(
            &steps[step],
            "vector",
            v,
            i,
            &format!("_value{v}.as_slice().get(_value{i} as usize)"),
        )
    };
    match access {
        Access::Borrow { vector, index } => read(id, vector, index),
        Access::Field { record, field } => {
            let field = match &steps[record].ty {
                super::Ty::Struct(s) => super::aggregates::field(s, field),
                _ => field.to_string(),
            };
            format!("_value{record}.{field}")
        }
        Access::Swap {
            vector,
            reads: [(a, i), (b, j)],
            shared,
        } => {
            // Check both bounds in source order, even when i == j.
            // Only the successful path consumes the input.
            let left = read(a, vector, i);
            let right = read(b, vector, j);
            let owner = take(vector);
            let (buffer, output) = if shared {
                (
                    format!("{owner}.into_vec()"),
                    "airr_std::SharedVector::from_vec(items)",
                )
            } else {
                (owner, "items")
            };
            format!(
                "{{ {left}; {right}; let mut items = {buffer}; items.swap(_value{i} as usize, _value{j} as usize); {output} }}"
            )
        }
    }
}
