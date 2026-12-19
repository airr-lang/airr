//! Storage verification needs these plans before lowering to a native IR.
use crate::{
    check::{Checked, Instruction, Terminator},
    value::Operator,
};
use std::collections::HashMap;

#[path = "dialect/compaction.rs"]
mod compaction;
#[path = "dialect/element_writes.rs"]
mod element_writes;
#[path = "dialect/hash_entries.rs"]
mod hash_entries;
#[path = "dialect/word_maps.rs"]
mod word_maps;
pub(crate) use word_maps::{WordAccess, WordOp};

pub(crate) struct Rewrites {
    pub instructions: HashMap<usize, Instruction>,
    pub word_maps: HashMap<usize, WordAccess>,
    pub map_lengths: HashMap<usize, usize>,
}

impl Rewrites {
    pub fn analyze(program: &Checked) -> Self {
        let mut instructions = compaction::rewrites(program);
        element_writes::specialize(program, &mut instructions);
        let pairs = hash_entries::specialize(program, &mut instructions);
        let mut map_lengths = HashMap::new();
        let word_maps = word_maps::plan(program, &instructions, &pairs, &mut map_lengths);
        Self {
            instructions,
            word_maps,
            map_lengths,
        }
    }
}
