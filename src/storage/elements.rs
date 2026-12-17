//! Plan temporary element borrows and swaps without cloning a whole record.
//! Only ordinary AirR data is eligible. A native Clone or Drop may be observable.
use super::{
    Checked, Instruction, Operator, Rewrites, Terminator, Ty, VecMoves, VectorStorage,
    scalar_vector,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy)]
pub(crate) enum Access {
    Borrow {
        vector: usize,
        index: usize,
    },
    Field {
        record: usize,
        field: usize,
    },
    Swap {
        vector: usize,
        // (load step, index operand) in evaluation order.
        reads: [(usize, usize); 2],
        shared: bool,
    },
}

#[derive(Default)]
pub(crate) struct Elements {
    pub omitted: HashSet<usize>,
    pub accesses: HashMap<usize, Access>,
}

impl Elements {
    pub fn borrowed(&self, id: usize) -> bool {
        matches!(self.accesses.get(&id), Some(Access::Borrow { .. }))
    }

    pub(super) fn swap_source(&self, id: usize) -> Option<&usize> {
        match self.accesses.get(&id) {
            Some(Access::Swap { vector, .. }) => Some(vector),
            _ => None,
        }
    }
}

pub(super) fn scalar(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::I64 | Ty::Usize | Ty::U8 | Ty::Bool | Ty::F64 | Ty::Char | Ty::RustNumber(_)
    )
}

pub(super) fn plain_record(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if (s.is_tuple() || s.0.module != "<builtin>")
        && s.rust_path().is_none() && s.opaque_path().is_none()
        && s.0.fields.iter().all(|f| scalar(&f.ty) || f.ty == Ty::String))
}

pub(super) fn analyze(
    program: &Checked,
    rewrites: &Rewrites,
    moves: &VecMoves,
    live: &[bool],
    outer: &[bool],
    storage: VectorStorage,
) -> Elements {
    use Operator::*;
    let steps = &program.steps;
    let mut result = Elements::default();
    let op = |id: usize| {
        rewrites
            .instructions
            .get(&id)
            .unwrap_or(&steps[id].instruction)
    };
    let active = |id: usize| live[id] && !steps[id].analysis_only;
    if !(0..steps.len()).any(|i| active(i) && matches!(op(i), Instruction::Apply(Index, _))) {
        return result;
    }
    // Include all escaping uses. A predecessor or an output may observe
    // the first write even when it has just one in-block consumer.
    let mut uses = vec![0u8; steps.len()];
    let mut consume = |args: &[usize]| {
        for &arg in args {
            uses[arg] = uses[arg].saturating_add(1);
        }
    };
    consume(&program.outputs);
    for b in &program.blocks {
        match &b.end {
            Some(Terminator::Jump { args, .. }) => consume(args),
            Some(Terminator::Branch { condition, .. } | Terminator::Panic(condition)) => {
                consume(std::slice::from_ref(condition))
            }
            _ => (),
        }
    }
    for id in (0..steps.len()).filter(|&id| active(id)) {
        consume(op(id).inputs());
    }
    let private = |id: usize| uses[id] == 1 && !outer[id] && active(id);
    let load = |id: usize| {
        let Instruction::Apply(Index, args) = op(id) else {
            return None;
        };
        let [v, i] = args[..] else { return None };
        (private(id) && matches!(steps[v].ty, Ty::Vector(_)) && steps[i].ty == Ty::I64)
            .then_some((v, i))
    };
    let mut read_start = 0;
    for id in (0..steps.len()).filter(|&id| active(id)) {
        if !matches!(op(id), Instruction::Apply(Index | Field(_), _)) {
            read_start = id + 1;
        }
        // A projection may be separated from its load by other reads of
        // the two operands. Do not extend a borrow across an update.
        if let Instruction::Apply(Field(name), args) = op(id)
            && let [r] = args[..]
            && r < id
            && steps[r].block == steps[id].block
            && scalar(&steps[id].ty)
            && plain_record(&steps[r].ty)
            && let Some((v, i)) = load(r)
            && r >= read_start
            && let Ty::Struct(layout) = &steps[r].ty
            && let Some(field) = layout.0.fields.iter().position(|f| &f.name == name)
        {
            result.accesses.insert(
                r,
                Access::Borrow {
                    vector: v,
                    index: i,
                },
            );
            result
                .accesses
                .insert(id, Access::Field { record: r, field });
        }

        // Two loads of the same version followed by exactly the crossed
        // stores. Last-use analysis must transfer the original buffer.
        let Instruction::Apply(SetElement | StoreElement, second) = op(id) else {
            continue;
        };
        let [first, j, a] = second[..] else { continue };
        if id < 3 || first != id - 1 || a != id - 3 || !private(first) {
            continue;
        }
        let Instruction::Apply(SetElement | StoreElement, first_args) = op(first) else {
            continue;
        };
        let [v, i, b] = first_args[..] else { continue };
        if b != id - 2
            || load(a) != Some((v, i))
            || load(b) != Some((v, j))
            || !(a..=id).all(|k| steps[k].block == steps[id].block && moves.owner(k).is_none())
            || !super::borrowable_element(&steps[a].ty)
            || scalar_vector(&steps[v].ty) && storage == VectorStorage::FixedView
        {
            continue;
        }
        if !moves.step(first, v) {
            continue;
        }
        let shared = !scalar_vector(&steps[v].ty) || storage == VectorStorage::SharedView;
        result.omitted.extend([a, b, first]);
        result.accesses.insert(
            id,
            Access::Swap {
                vector: v,
                reads: [(a, i), (b, j)],
                shared,
            },
        );
    }
    result
}
