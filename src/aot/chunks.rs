use super::flow::LoopItem;
use crate::{
    check::{Checked, ChunksLoop, Instruction, Step, Terminator},
    rewrites::Rewrites,
    value::{Operator, Ty, Value},
};
use std::{collections::HashMap, fmt::Write};

pub(super) struct Chunk {
    pub cursor: ChunksLoop,
    pub direct: bool,
    cells: bool,
}

impl Chunk {
    pub fn write<E>(
        &self,
        rust: &mut String,
        indent: &str,
        cursor: &str,
        item: &str,
        width: &Step,
        mut body: impl FnMut(&mut String, LoopItem) -> Result<(), E>,
    ) -> Result<(), E> {
        let c = self.cursor;
        let (source, size, offset) = if self.direct {
            (
                format!("_value{}", c.source),
                format!("_value{}", c.width),
                format!("_value{}", c.offset),
            )
        } else {
            (
                format!("{cursor}.0"),
                format!("{cursor}.1"),
                format!("{cursor}.2"),
            )
        };
        let method = if self.cells { "as_cells" } else { "as_slice" };
        writeln!(
            rust,
            "{indent}let input = {source}.{method}().get({offset} as usize..).unwrap_or_default();"
        )
        .unwrap();
        let bind = |full_width| LoopItem::Chunk {
            item: c.region.item,
            full_width,
        };
        if let Instruction::Literal(Value::I64(width)) = width.instruction
            && let Ok(width @ 1..) = usize::try_from(width)
        {
            writeln!(
                rust,
                "{indent}let mut chunks = input.chunks_exact({width});"
            )
            .unwrap();
            writeln!(rust, "{indent}for {item} in chunks.by_ref() {{").unwrap();
            body(rust, bind(Some(width)))?;
            writeln!(rust, "{indent}let {item} = chunks.remainder();").unwrap();
            writeln!(rust, "{indent}if !{item}.is_empty() {{").unwrap();
        } else {
            writeln!(
                rust,
                "{indent}for {item} in input.chunks({size} as usize) {{"
            )
            .unwrap();
        }
        body(rust, bind(None))
    }
}

/// Borrow a chunk only while its body reads it. Escaping chunks and bodies
/// that could change the backing storage keep their checked iterator CFG.
pub(super) fn analyze(
    program: &Checked,
    rewrites: &Rewrites,
    live: &mut [bool],
    cells: bool,
) -> HashMap<usize, Chunk> {
    let mut candidates: HashMap<_, _> = program
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(id, b)| Some((id, b.chunks_loop?)))
        .filter(|(_, c)| super::columns::scalar_vector(&program.steps[c.source].ty))
        .collect();
    if candidates.is_empty() {
        return HashMap::new();
    }
    let mut uses = vec![0; live.len()];
    // A rewrite may forward an iterator temporary to a later block. Keep
    // the checked loop if removing next() would also remove that definition.
    let mut hidden = vec![None; live.len()];
    let mut items = HashMap::new();
    let mut bodies = HashMap::new();
    for (&id, c) in &candidates {
        let first = *program.blocks[c.region.header].arguments.last().unwrap();
        hidden[first..c.region.item].fill(Some(id));
        items.insert(c.region.item, (id, c.region.body));
        bodies.insert(c.region.body, id);
    }
    for (id, s) in program
        .steps
        .iter()
        .enumerate()
        .filter(|(i, s)| live[*i] && !s.analysis_only)
    {
        let op = rewrites.instructions.get(&id).unwrap_or(&s.instruction);
        for &arg in op.inputs() {
            uses[arg] += 1;
            if let Some(pre) = hidden[arg]
                && let Some(c) = candidates.get(&pre)
                && !(c.region.header..c.region.body).contains(&s.block)
                && id != c.region.item
            {
                candidates.remove(&pre);
            }
            if let Some(&(pre, body)) = items.get(&arg) {
                let read = match op {
                    Instruction::Apply(Operator::Length, _) => true,
                    Instruction::Apply(Operator::Index, args) => {
                        args[0] == arg && program.steps[args[1]].ty == Ty::I64
                    }
                    _ => false,
                };
                if s.block != body || !read {
                    candidates.remove(&pre);
                }
            }
        }
        if let Some(pre) = bodies.get(&s.block)
            && matches!(
                op,
                Instruction::RustCall(..)
                    | Instruction::Apply(
                        Operator::Call(_)
                            | Operator::Thread(_)
                            | Operator::StoreElement
                            | Operator::ExtendPrefix
                            | Operator::Append
                            | Operator::ReserveHint,
                        _
                    )
            )
        {
            candidates.remove(pre);
        }
    }
    for (block, b) in program.blocks.iter().enumerate() {
        let args: &[usize] = match &b.end {
            Some(Terminator::Jump { args, .. }) => args,
            Some(Terminator::Return) => &program.outputs,
            Some(Terminator::Branch { condition, .. }) | Some(Terminator::Panic(condition)) => {
                std::slice::from_ref(condition)
            }
            None => continue,
        };
        for (i, a) in args.iter().enumerate() {
            uses[*a] += 1;
            if let Some(pre) = hidden[*a]
                && let Some(c) = candidates.get(&pre)
                && !(c.region.header..c.region.body).contains(&block)
                && !(block == c.region.body && i + 1 == args.len())
            {
                candidates.remove(&pre);
            }
            if let Some((pre, _)) = items.get(a) {
                candidates.remove(pre);
            }
        }
    }
    let mut found = HashMap::new();
    for (pre, cursor) in candidates {
        let Some(Terminator::Jump { args, .. }) = &program.blocks[pre].end else {
            continue;
        };
        let mut def = *args.last().unwrap();
        let mut descriptors = Vec::new();
        // An immediately consumed constructor and its aliases need no owner.
        // Keep the original cursor when the program saves another copy.
        let direct = loop {
            if program.steps[def].block != pre || uses[def] != 1 {
                break false;
            }
            descriptors.push(def);
            match rewrites
                .instructions
                .get(&def)
                .unwrap_or(&program.steps[def].instruction)
            {
                Instruction::Alias(input) => def = *input,
                Instruction::Apply(Operator::Construct(_), args) => {
                    break args == &[cursor.source, cursor.width, cursor.offset];
                }
                _ => break false,
            }
        };
        if direct {
            for id in descriptors {
                live[id] = false;
            }
        }
        let header = &program.blocks[cursor.region.header];
        live[*header.arguments.last().unwrap()..=cursor.region.item].fill(false);
        found.insert(
            pre,
            Chunk {
                cursor,
                direct,
                cells,
            },
        );
    }
    found
}
