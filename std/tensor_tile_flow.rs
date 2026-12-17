//! Lexical scope of the structured operations in a flat Tile program.
//! The device type checker and each numeric formula walk their own edges.
use super::{Error, TileMath, TileStep, TileType, invalid};
use std::fmt::Write;

#[derive(Default)]
pub struct TileScope {
    visible: Vec<bool>,
    region: Option<(usize, TileMath)>,
    limit: bool,
}

impl TileScope {
    pub fn new(reads: usize) -> Self {
        Self {
            visible: vec![true; reads],
            region: None,
            limit: false,
        }
    }

    pub fn step(&mut self, op: Option<TileMath>, args: &[usize]) -> Result<(), Error> {
        use TileMath::*;
        let id = self.visible.len();
        let bad = || invalid("invalid Tile control flow or region operand");
        let visible = |i: usize| self.visible.get(i) == Some(&true);
        let Some(op) = op else {
            if !args.iter().copied().all(visible) {
                return Err(bad());
            }
            self.visible.push(true);
            return Ok(());
        };
        if op == Limit {
            if self.limit || self.region.is_some() {
                return Err(bad());
            }
            self.limit = true;
        } else if op.needs_limit() && !self.limit {
            return Err(bad());
        }
        let mut value = true;
        match (op, args, self.region) {
            (For(lo, hi), &[init], None)
                if visible(init)
                    && lo.unsigned_abs() <= 1 << 24
                    && hi.is_none_or(|n| n.unsigned_abs() <= 1 << 24) =>
            {
                self.region = Some((id, op));
            }
            (Iteration, &[start], Some((open, For(..)))) if start == open => {}
            (IfBlock(axis, _), [], None) if axis < 2 => {
                self.region = Some((id, op));
                value = false;
            }
            (Next | Else | EndIf, &[start, result], Some((open, prior)))
                if start == open
                    && visible(result)
                    && matches!(
                        (prior, op),
                        (For(..), Next) | (IfBlock(..), Else) | (Else, EndIf)
                    ) =>
            {
                // Both the loop parameter and the temporaries in an arm
                // cease to exist. Only the explicit result may escape.
                self.visible[open..].fill(false);
                value = op != Else;
                self.region = (op == Else).then_some((id, op));
            }
            (For(..) | Iteration | Next | IfBlock(..) | Else | EndIf, _, _) => return Err(bad()),
            _ if !args.iter().copied().all(visible) => return Err(bad()),
            _ => {}
        }
        self.visible.push(value);
        Ok(())
    }

    pub fn finish(&self, results: &[usize]) -> Result<(), Error> {
        if self.region.is_some()
            || !results
                .iter()
                .all(|&id| self.visible.get(id) == Some(&true))
        {
            return Err(invalid(
                "unclosed Tile region or local result outside its scope",
            ));
        }
        Ok(())
    }
}

// Types and region references were checked by tile_types. An MLIR result
// must be named at the opening brace, before its defining yield in the graph.
pub(super) fn exits(reads: usize, nodes: &[TileStep<'_>]) -> Vec<usize> {
    let mut exits = vec![0; reads + nodes.len()];
    for (i, step) in nodes.iter().enumerate() {
        let open = match step.op {
            TileMath::Next => step.inputs[0],
            TileMath::EndIf => nodes[step.inputs[0] - reads].inputs[0],
            _ => continue,
        };
        exits[open] = reads + i;
    }
    exits
}

pub(super) fn emit(
    ir: &mut String,
    types: &[TileType],
    step: &TileStep<'_>,
    id: usize,
    exit: usize,
) {
    use TileMath::*;
    let ty = types[id].ty();
    let limit = |ir: &mut String, n: Option<i64>| {
        if let Some(n) = n {
            writeln!(ir, "    %bound{id} = constant <i64: {n}> : tile<i64>").unwrap();
            format!("%bound{id}")
        } else {
            "%bound".to_owned()
        }
    };
    match step.op {
        For(start, end) => {
            let end = limit(ir, end.map(i64::from));
            let init = step.inputs[0];
            writeln!(ir,"    %start{id} = constant <i64: {start}> : tile<i64>
    %step{id} = constant <i64: 1> : tile<i64>
    %v{exit} = for %i{id} in (%start{id} to {end}, step %step{id}) : tile<i64> iter_values(%v{id} = %v{init}) -> ({ty}) {{").unwrap();
        }
        Iteration => {
            let open = step.inputs[0];
            writeln!(ir,"    %iter{id} = itof %i{open} signed rounding<nearest_even> : tile<i64> -> tile<f32>
    %v{id} = reshape %iter{id} : tile<f32> -> {ty}").unwrap();
        }
        IfBlock(axis, n) => {
            let end = limit(ir, n);
            let coord = ["x", "y"][axis];
            let out = types[exit].ty();
            writeln!(
                ir,
                "    %cond{id} = cmpi less_than %{coord}, {end}, signed : tile<i64> -> tile<i1>
    %v{exit} = if %cond{id} -> ({out}) {{"
            )
            .unwrap();
        }
        Next | Else | EndIf => {
            let end = if step.op == Else { "} else {" } else { "}" };
            let op = if step.op == Next { "continue" } else { "yield" };
            writeln!(ir, "    {op} %v{} : {ty}\n    {end}", step.inputs[1]).unwrap();
        }
        _ => unreachable!(),
    }
}
