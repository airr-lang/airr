use super::{Checked, Instruction, Operator, Terminator};
use crate::value::HashOp;
use std::collections::HashMap;

struct EntryUpdate {
    map: usize,
    key: usize,
    default: usize,
    reads: Vec<usize>,
    store: Option<(usize, usize)>,
}

/// An immediately updated entry needs only its old value and the final map.
/// Keep the intermediate version when it can be saved, borrowed or passed on.
pub(super) fn specialize(
    program: &Checked,
    rewrites: &mut HashMap<usize, Instruction>,
    map_lengths: &mut HashMap<usize, usize>,
) -> HashMap<usize, super::WordAccess> {
    use HashOp::{Ensure, GetOrDefault, Put, Replace, SlotValue};
    use Instruction::{Alias, Apply};
    use Operator::Hash;

    if !program
        .steps
        .iter()
        .any(|step| matches!(step.instruction, Apply(Hash(Ensure | SlotValue), _)))
    {
        return HashMap::new();
    }
    let mut pending = HashMap::<usize, EntryUpdate>::new();
    for (id, step) in program.steps.iter().enumerate() {
        let args = match &step.instruction {
            Apply(_, args) => args.as_slice(),
            Alias(input) => std::slice::from_ref(input),
            _ => continue,
        };
        for &input in args {
            let Some(entry) = pending.get_mut(&input) else {
                continue;
            };
            if program.steps[input].block == step.block
                && entry.store.is_none()
                && args.starts_with(&[input, entry.key])
            {
                match &step.instruction {
                    Apply(Hash(SlotValue), _) => {
                        entry.reads.push(id);
                        continue;
                    }
                    Apply(Hash(Replace), _) => {
                        entry.store = Some((id, args[2]));
                        continue;
                    }
                    _ => {}
                }
            }
            pending.remove(&input);
        }
        match &step.instruction {
            Apply(Hash(Ensure), _) if !program.steps[args[2]].ty.owns_resources() => {
                pending.insert(
                    id,
                    EntryUpdate {
                        map: args[0],
                        key: args[1],
                        default: args[2],
                        reads: vec![],
                        store: None,
                    },
                );
            }
            Apply(Hash(SlotValue), _) => {
                if let Apply(Hash(Put | Replace), store) = &program.steps[args[0]].instruction
                    && store[1] == args[1]
                {
                    rewrites.insert(id, Alias(store[2]));
                }
            }
            _ => {}
        }
    }
    for block in &program.blocks {
        if let Some(Terminator::Jump { args, .. }) = &block.end {
            for arg in args {
                pending.remove(arg);
            }
        }
    }
    for output in &program.outputs {
        pending.remove(output);
    }
    let mut pairs = Vec::new();
    for (id, entry) in pending {
        let Some((store, value)) = entry.store else {
            continue;
        };
        rewrites.insert(id, Alias(entry.map));
        if let Some((&first, rest)) = entry.reads.split_first() {
            pairs.push((entry.map, first, store));
            rewrites.insert(
                first,
                Apply(
                    Hash(GetOrDefault),
                    vec![entry.map, entry.key, entry.default],
                ),
            );
            for &read in rest {
                rewrites.insert(read, Alias(first));
            }
        }
        rewrites.insert(store, Apply(Hash(Put), vec![entry.map, entry.key, value]));
    }
    super::word_maps::plan(program, rewrites, &pairs, map_lengths)
}
