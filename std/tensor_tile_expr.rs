//! Typed, block-local SSA. Values 0..reads are aligned input blocks.
//! A reduction keeps one lane on its axis. Broadcasting is explicit in the
//! emitted IR, and never changes the logical domain of a read or a write.
use super::{Error, FoldStep, TileFold, TileReduction};
use std::fmt::Write;

#[path = "tensor_tile_flow.rs"]
mod flow;
#[path = "tensor_tile_pairs.rs"]
mod pairs;
pub use flow::TileScope;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TileMath {
    Bits(u32),
    Limit,
    For(i32, Option<i32>),
    Iteration,
    Next,
    IfBlock(usize, Option<i64>),
    Else,
    EndIf,
    Add,
    Sub,
    Mul,
    Div,
    Neg,
    Abs,
    Ceil,
    Floor,
    Min,
    Max,
    Exp,
    Exp2,
    Log,
    Log2,
    Sqrt,
    Rsqrt,
    Sin,
    Cos,
    Tanh,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    Where,
    And,
    Or,
    Not,
    Valid,
    Prefix(usize, usize),
    Scan(usize, bool),
    Coord(usize),
    Keep(usize),
    RoundBF16,
    RoundFP16,
    RoundE4M3FN,
    RoundE5M2,
    RoundE2M1FN,
    Widen,
    Extract(usize, usize, usize, usize),
    Cat(usize),
    Reshape(usize, usize),
    Transpose,
    Sum(usize),
    Maximum(usize),
    Mean(usize),
}

#[derive(Clone, Copy, Debug)]
pub struct TileStep<'a> {
    pub op: TileMath,
    pub inputs: &'a [usize],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TileElement {
    F32,
    Mask,
    BF16,
    FP16,
    E4M3FN,
    E5M2,
    E2M1FN,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TileType {
    pub shape: [usize; 2],
    pub element: TileElement,
}

impl TileElement {
    fn name(self) -> &'static str {
        match self {
            TileElement::F32 => "f32",
            TileElement::Mask => "i1",
            TileElement::BF16 => "bf16",
            TileElement::FP16 => "f16",
            TileElement::E4M3FN => "f8E4M3FN",
            TileElement::E5M2 => "f8E5M2",
            TileElement::E2M1FN => "f4E2M1FN",
        }
    }
}

impl TileType {
    fn ty(self) -> String {
        let [h, w] = self.shape;
        format!("tile<{h}x{w}x{}>", self.element.name())
    }
}

fn invalid(s: &str) -> Error {
    Error::Shape(s.into())
}

impl TileMath {
    pub fn needs_limit(self) -> bool {
        matches!(
            self,
            Self::Limit | Self::For(_, None) | Self::IfBlock(_, None)
        )
    }

    pub fn fold(self) -> Option<(TileFold, usize)> {
        match self {
            Self::Sum(axis) => Some((TileFold::Sum, axis)),
            Self::Maximum(axis) => Some((TileFold::Max, axis)),
            Self::Mean(axis) => Some((TileFold::Mean, axis)),
            _ => None,
        }
    }

    fn result(
        self,
        args: &[TileType],
        block: [usize; 2],
        logical: [usize; 2],
    ) -> Result<TileType, Error> {
        use TileElement::*;
        use TileMath::*;
        // Only move lanes on complete axes. A partial batch of rows is
        // still valid when splitting a full head along the column axis.
        let complete = |axis: usize| logical[axis].is_multiple_of(block[axis]);
        let remap = |changed: [bool; 2]| {
            if (0..2).any(|axis| changed[axis] && !complete(axis)) {
                return Err(invalid(
                    "Tile rearrangement requires complete blocks on each remapped axis",
                ));
            }
            Ok(())
        };
        match (self, args) {
            (For(..), &[a]) | (Else, &[_, a]) if a.element == F32 => return Ok(a),
            (Iteration, &[_]) => {
                return Ok(TileType {
                    shape: [1, 1],
                    element: F32,
                });
            }
            (IfBlock(..), &[]) => {
                return Ok(TileType {
                    shape: [1, 1],
                    element: Mask,
                });
            }
            (Next | EndIf, &[a, b]) => {
                if a != b {
                    return Err(invalid(
                        "Tile loop or branch must preserve shape and element type",
                    ));
                }
                return Ok(a);
            }
            (Extract(i, j, h, w), &[src]) => {
                check_block([h, w])?;
                let [a, b] = src.shape;
                if i >= a / h || j >= b / w {
                    return Err(invalid("Tile extract index outside source block"));
                }
                remap([a != h, b != w])?;
                return Ok(TileType {
                    shape: [h, w],
                    ..src
                });
            }
            (Cat(axis), &[mut a, b]) => {
                if axis >= 2 || a != b {
                    return Err(invalid(
                        "Tile cat requires identical shapes and element types and axis 0 or 1",
                    ));
                }
                remap([axis == 0, axis == 1])?;
                a.shape[axis] *= 2;
                check_block(a.shape)?;
                return Ok(a);
            }
            (Reshape(h, w), &[src]) => {
                check_block([h, w])?;
                if src.shape[0] * src.shape[1] != h * w {
                    return Err(invalid("Tile reshape must preserve the element count"));
                }
                remap([src.shape != [h, w]; 2])?;
                return Ok(TileType {
                    shape: [h, w],
                    ..src
                });
            }
            (Transpose, &[src]) => {
                remap([true, true])?;
                return Ok(TileType {
                    shape: [src.shape[1], src.shape[0]],
                    ..src
                });
            }
            _ => {}
        }
        let mut shape = [1, 1];
        for arg in args {
            for (dim, n) in shape.iter_mut().zip(arg.shape) {
                if *dim != 1 && n != 1 && *dim != n {
                    return Err(invalid("incompatible Tile broadcast dimensions"));
                }
                *dim = (*dim).max(n);
            }
        }
        check_block(shape)?;
        let kinds: Vec<_> = args.iter().map(|t| t.element).collect();
        let element = match (self, kinds.as_slice()) {
            (Bits(_) | Limit, []) => F32,
            (Add | Sub | Mul | Div | Min | Max, [F32, F32]) => F32,
            (
                Neg | Abs | Ceil | Floor | Exp | Exp2 | Log | Log2 | Sqrt | Rsqrt | Sin | Cos
                | Tanh,
                [F32],
            ) => F32,
            (Lt | Le | Gt | Ge | Eq | Ne, [F32, F32]) => Mask,
            (Where, [Mask, F32, F32]) => F32,
            (And | Or, [Mask, Mask]) | (Not, [Mask]) => Mask,
            (Valid, [_]) if shape == block => Mask,
            (Coord(axis), [_]) if shape == block && axis < 2 => {
                // Rounding up to a power-of-two block width (<= 2^20)
                // cannot cross this limit, even for padded coordinates.
                if logical[axis] > 1 << 24 {
                    return Err(invalid(
                        "tile.coord requires an axis of at most 2^24 elements",
                    ));
                }
                F32
            }
            (Keep(n), [F32]) if shape == block && n as u64 <= 1u64 << 32 => Mask,
            // A preceding keepdims reduction can collapse the other axis.
            (Scan(axis, _), [F32])
                if axis < 2
                    && shape[axis] == block[axis]
                    && (shape == block || shape[1 - axis] == 1) =>
            {
                F32
            }
            (Prefix(axis, end), [F32]) if shape == block && axis < 2 && end <= logical[axis] => {
                Mask
            }
            (RoundBF16, [F32]) => BF16,
            (RoundFP16, [F32]) => FP16,
            (RoundE4M3FN, [F32]) => E4M3FN,
            (RoundE5M2, [F32]) => E5M2,
            (RoundE2M1FN, [F32]) => E2M1FN,
            (Widen, [BF16 | FP16 | E4M3FN | E5M2 | E2M1FN]) => F32,
            (Sum(axis) | Maximum(axis) | Mean(axis), [F32]) if axis < 2 => {
                if shape[axis] > 4096 {
                    return Err(invalid(
                        "block reduction supports at most 4096 lanes per axis",
                    ));
                }
                shape[axis] = 1;
                F32
            }
            _ => {
                return Err(invalid(
                    "invalid Tile operand type, arity or reduction axis",
                ));
            }
        };
        Ok(TileType { shape, element })
    }
}

pub(super) fn check_block([h, w]: [usize; 2]) -> Result<(), Error> {
    if !h.is_power_of_two() || !w.is_power_of_two() || h.checked_mul(w).is_none_or(|n| n > 1 << 20)
    {
        return Err(invalid(
            "Tile block requires powers of two and at most 2^20 elements",
        ));
    }
    Ok(())
}

pub fn tile_types(
    block: [usize; 2],
    logical: [usize; 2],
    reads: usize,
    nodes: &[TileStep<'_>],
    result: usize,
) -> Result<Vec<TileType>, Error> {
    check_block(block)?;
    let out = TileType {
        shape: block,
        element: TileElement::F32,
    };
    let mut types = vec![out; reads];
    let mut scope = TileScope::new(reads);
    for step in nodes {
        let args = step
            .inputs
            .iter()
            .map(|&id| {
                types
                    .get(id)
                    .copied()
                    .ok_or_else(|| invalid("invalid Tile value reference"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        scope.step(Some(step.op), step.inputs)?;
        types.push(step.op.result(&args, block, logical)?);
    }
    scope.finish(&[result])?;
    if types.get(result) != Some(&out) {
        return Err(invalid(
            "Tile store requires a full output block of f32 values",
        ));
    }
    Ok(types)
}

// Match the scalar conversion policy for NaNs, including on widening.
pub(super) fn convert(ir: &mut String, id: &str, source: &str, from: &str, to: &str, shape: &str) {
    if from == to {
        return;
    }
    let (width, bits) = match to {
        "bf16" => (16, 0x7fc0),
        "f16" => (16, 0x7e00),
        _ => (32, 0x7fc00000),
    };
    let src = format!("tile<{shape}{from}>");
    let dst = format!("tile<{shape}{to}>");
    let int = format!("tile<{shape}i{width}>");
    let mask = format!("tile<{shape}i1>");
    if matches!(to, "f8E4M3FN" | "f8E5M2" | "f4E2M1FN") || from == "f4E2M1FN" {
        // Tile ftof saturates signed FP8 and FP4 to finite values.
        // FP4 has no NaNs. FP8 NaNs are canonicalized on widening.
        writeln!(
            ir,
            "    %{id} = ftof %{source} rounding<nearest_even> : {src} -> {dst}"
        )
        .unwrap();
        return;
    }
    let (check, check_ty) = if matches!(from, "f8E4M3FN" | "f8E5M2") {
        (format!("{id}_raw"), &dst)
    } else {
        (source.to_owned(), &src)
    };
    writeln!(
        ir,
        "    %{id}_raw = ftof %{source} rounding<nearest_even> : {src} -> {dst}
    %{id}_isnan = cmpf not_equal unordered %{check}, %{check} : {check_ty} -> {mask}
    %{id}_bits = constant <i{width}: {bits}> : {int}
    %{id}_nan = bitcast %{id}_bits : {int} -> {dst}
    %{id} = select %{id}_isnan, %{id}_nan, %{id}_raw : {mask}, {dst}"
    )
    .unwrap();
}

fn broadcast(ir: &mut String, from: &str, to: &str, src: TileType, dst: [usize; 2]) {
    writeln!(
        ir,
        "    %{to} = broadcast %{from} : {} -> {}",
        src.ty(),
        TileType { shape: dst, ..src }.ty()
    )
    .unwrap();
}

#[path = "tensor_tile_rng.rs"]
mod random;

pub(super) fn coordinate(ir: &mut String, prefix: &str, coord: &str, n: usize) {
    writeln!(
        ir,
        "    %{prefix}w = constant <i64: {n}> : tile<i64>
    %{prefix}base = muli %{coord}, %{prefix}w : tile<i64>
    %{prefix}one = reshape %{prefix}base : tile<i64> -> tile<1xi64>
    %{prefix}start = broadcast %{prefix}one : tile<1xi64> -> tile<{n}xi64>
    %{prefix}lane = iota : tile<{n}xi64>
    %{prefix}idx = addi %{prefix}start, %{prefix}lane : tile<{n}xi64>"
    )
    .unwrap();
}

// Build a mask for the original logical coordinates even when the value
// has since been transformed. Materialize only if requested by tile.valid.
fn valid(ir: &mut String, id: impl std::fmt::Display, block: [usize; 2], shape: [usize; 2]) {
    let [h, w] = block;
    for (axis, coord, expanded) in [(0, "x", format!("{h}x1")), (1, "y", format!("1x{w}"))] {
        let prefix = format!("mask{id}_{axis}");
        let n = block[axis];
        let limit = shape[axis];
        coordinate(ir, &prefix, coord, n);
        writeln!(
            ir,
            "    %{prefix}len = constant <i64: {limit}> : tile<{n}xi64>
    %{prefix}ok = cmpi less_than %{prefix}idx, %{prefix}len, signed : tile<{n}xi64> -> tile<{n}xi1>
    %{prefix}axis = reshape %{prefix}ok : tile<{n}xi1> -> tile<{expanded}xi1>
    %{prefix} = broadcast %{prefix}axis : tile<{expanded}xi1> -> tile<{h}x{w}xi1>"
        )
        .unwrap();
    }
    writeln!(
        ir,
        "    %v{id} = andi %mask{id}_0, %mask{id}_1 : tile<{h}x{w}xi1>"
    )
    .unwrap();
}

// Emit the verified adjacent-pair tree for an entire group, and one
// shorter tree only when the last group has fewer logical lanes. Padding
// must not contribute even if an earlier operation changed its value.
fn reduce(
    ir: &mut String,
    id: usize,
    src: usize,
    input: TileType,
    out: TileType,
    len: usize,
    (op, axis): (TileFold, usize),
) -> Result<(), Error> {
    let n = input.shape[axis];
    let tail = len % n;
    let select = tail != 0 && len > n;
    let ty = out.ty();
    if select {
        let coord = ["x", "y"][axis];
        let last = len / n;
        writeln!(
            ir,
            "    %last{id} = constant <i64: {last}> : tile<i64>
    %full{id} = cmpi less_than %{coord}, %last{id}, signed : tile<i64> -> tile<i1>
    %v{id} = if %full{id} -> ({ty}) {{"
        )
        .unwrap();
    }
    for (variant, width) in std::iter::once(n.min(len))
        .chain(select.then_some(tail))
        .enumerate()
    {
        let mut logical = input.shape;
        logical[axis] = width;
        let plan = TileReduction {
            shape: logical,
            axis,
            width: logical[1 - axis],
            chunk: n,
            op,
        };
        let prefix = format!("r{id}_{variant}_");
        let dest = if select {
            format!("%{prefix}root")
        } else {
            format!("%v{id}")
        };
        if n > 256 {
            pairs::emit(ir, plan, src, &prefix, &dest, false)?;
        } else {
            let stage = plan.stages()?[0];
            let steps = stage.steps(width);
            let operand = |k| format!("%{prefix}{k}");
            writeln!(ir, "    %{prefix}zero = constant <i32: 0> : tile<i32>").unwrap();
            for (i, &step) in steps.iter().enumerate() {
                let v = if i + 1 == steps.len() {
                    dest.clone()
                } else {
                    operand(i)
                };
                match step {
                    FoldStep::Slice { lane, .. } => {
                        let index = format!("%{prefix}i{i}");
                        let mut idx = [format!("%{prefix}zero"), format!("%{prefix}zero")];
                        idx[axis] = index.clone();
                        writeln!(ir,"    {index} = constant <i32: {lane}> : tile<i32>\n    {v} = extract %v{src}[{}, {}] : {} -> {ty}",idx[0],idx[1],input.ty()).unwrap();
                    }
                    FoldStep::Add(a, b) => writeln!(ir, "    {v} = addf {}, {} rounding<nearest_even> : {ty}",operand(a),operand(b)).unwrap(),
                    FoldStep::Max(a, b) => writeln!(ir, "    {v} = maxf {}, {} propagate_nan : {ty}",operand(a),operand(b)).unwrap(),
                    FoldStep::Mean(a, count) => writeln!(ir, "    %{prefix}count = constant <f32: {count}.0> : {ty}\n    {v} = divf {}, %{prefix}count rounding<nearest_even> : {ty}",operand(a)).unwrap(),
                    FoldStep::Zero => return Err(invalid("empty active Tile reduction")),
                }
            }
        }
        if select {
            writeln!(ir, "    yield {dest} : {ty}").unwrap();
            ir.push_str(if variant == 0 {
                "    } else {\n"
            } else {
                "    }\n"
            });
        }
    }
    Ok(())
}

pub(super) fn emit(
    ir: &mut String,
    types: &[TileType],
    nodes: &[TileStep<'_>],
    logical: Option<[usize; 2]>,
) -> Result<(), Error> {
    use TileMath::*;
    // dense_types rejects all other shape-sensitive operations.
    let shape = logical.unwrap_or(types[0].shape);
    let reads = types.len() - nodes.len();
    let exits = flow::exits(reads, nodes);
    for (i, step) in nodes.iter().enumerate() {
        let id = reads + i;
        if matches!(
            step.op,
            For(..) | Iteration | Next | IfBlock(..) | Else | EndIf
        ) {
            flow::emit(ir, types, step, id, exits[id]);
            continue;
        }
        let result = types[id];
        let ty = result.ty();
        if let Some(fold) = step.op.fold() {
            let src = step.inputs[0];
            let axis = fold.1;
            let n = types[src].shape[axis];
            if logical.is_none() && n > 1 {
                let plan = TileReduction {
                    shape: types[src].shape,
                    axis,
                    width: types[src].shape[1 - axis],
                    chunk: n,
                    op: fold.0,
                };
                pairs::emit(ir, plan, src, &format!("r{id}_"), &format!("%v{id}"), true)?;
                continue;
            }
            let extent = if n == types[0].shape[axis] {
                shape[axis]
            } else {
                n
            };
            reduce(ir, id, src, types[src], result, extent, fold)?;
            continue;
        }
        if matches!(step.op, Extract(..) | Cat(_) | Reshape(..) | Transpose) {
            let a = step.inputs[0];
            let src = types[a].ty();
            let line = match step.op {
                Extract(i, j, ..) => {
                    writeln!(ir,"    %row{id} = constant <i32: {i}> : tile<i32>\n    %col{id} = constant <i32: {j}> : tile<i32>").unwrap();
                    format!("extract %v{a}[%row{id}, %col{id}] : {src} -> {ty}")
                }
                Cat(axis) => format!(
                    "cat %v{a}, %v{} dim = {axis} : {src}, {src} -> {ty}",
                    step.inputs[1]
                ),
                Reshape(..) => format!("reshape %v{a} : {src} -> {ty}"),
                Transpose => format!("permute %v{a} [1, 0] : {src} -> {ty}"),
                _ => unreachable!(),
            };
            writeln!(ir, "    %v{id} = {line}").unwrap();
            continue;
        }
        let args = step
            .inputs
            .iter()
            .enumerate()
            .map(|(k, &src)| {
                let value = format!("v{src}");
                if types[src].shape == result.shape {
                    value
                } else {
                    let expanded = format!("arg{id}_{k}");
                    broadcast(ir, &value, &expanded, types[src], result.shape);
                    expanded
                }
            })
            .collect::<Vec<_>>();
        let dest = format!("%v{id}");
        let line = match step.op {
            Limit => {
                writeln!(ir, "    %scalar{id} = itof %bound signed rounding<nearest_even> : tile<i64> -> tile<f32>").unwrap();
                format!("reshape %scalar{id} : tile<f32> -> {ty}")
            }
            Bits(bits) => {
                let int = "tile<1x1xi32>";
                writeln!(
                    ir,
                    "    %bits{id} = constant <i32: {}> : {int}",
                    bits as i32
                )
                .unwrap();
                format!("bitcast %bits{id} : {int} -> {ty}")
            }
            Coord(axis) => {
                let n = result.shape[axis];
                let mut lane = [1, 1];
                lane[axis] = n;
                let [r, c] = lane;
                let p = format!("coord{id}");
                coordinate(ir, &p, ["x", "y"][axis], n);
                writeln!(ir,
                    "    %{p}float = itof %{p}idx signed rounding<nearest_even> : tile<{n}xi64> -> tile<{n}xf32>
    %{p}axis = reshape %{p}float : tile<{n}xf32> -> tile<{r}x{c}xf32>"
                ).unwrap();
                format!("broadcast %{p}axis : tile<{r}x{c}xf32> -> {ty}")
            }
            Keep(n) => {
                random::keep(ir, id, result.shape, n);
                continue;
            }
            Scan(axis, reverse) => {
                let mut value = args[0].clone();
                if logical.is_none() || !shape[axis].is_multiple_of(result.shape[axis]) {
                    // In a reverse scan the padded end precedes all active
                    // lanes. Use the additive identity after any transforms.
                    let live = if logical.is_none() {
                        "active".to_owned()
                    } else {
                        valid(ir, format!("live{id}"), result.shape, shape);
                        format!("vlive{id}")
                    };
                    let mask = TileType {
                        element: TileElement::Mask,
                        ..result
                    }
                    .ty();
                    writeln!(
                        ir,
                        "    %identity{id} = constant <f32: 0.0> : {ty}
    %active{id} = select %{live}, %{value}, %identity{id} : {mask}, {ty}"
                    )
                    .unwrap();
                    value = format!("active{id}");
                }
                format!("scan %{value} dim={axis} reverse={reverse} identities=[0.0 : f32] : {ty} -> {ty}
    (%left{id}: !cuda_tile.tile<f32>, %right{id}: !cuda_tile.tile<f32>) {{
      %pair{id} = addf %left{id}, %right{id} rounding<nearest_even> : tile<f32>
      yield %pair{id} : tile<f32>
    }}")
            }
            Valid if logical.is_none() => format!("andi %rok, %cok : {ty}"),
            Valid | Prefix(..) => {
                let mut limit = shape;
                if let Prefix(axis, n) = step.op {
                    limit[axis] = n;
                }
                valid(ir, id, result.shape, limit);
                continue;
            }
            RoundBF16 | RoundFP16 | RoundE4M3FN | RoundE5M2 | RoundE2M1FN | Widen => {
                let [h, w] = result.shape;
                convert(
                    ir,
                    &format!("v{id}"),
                    &args[0],
                    types[step.inputs[0]].element.name(),
                    result.element.name(),
                    &format!("{h}x{w}x"),
                );
                continue;
            }
            Neg | Abs | Ceil | Floor | Exp | Exp2 | Log | Log2 | Sqrt | Rsqrt | Sin | Cos
            | Tanh => {
                let name = match step.op {
                    Neg => "negf",
                    Abs => "absf",
                    Ceil => "ceil",
                    Floor => "floor",
                    Exp => "exp",
                    Exp2 => "exp2",
                    Log => "log",
                    Log2 => "log2",
                    Sqrt => "sqrt",
                    Rsqrt => "rsqrt",
                    Sin => "sin",
                    Cos => "cos",
                    Tanh => "tanh",
                    _ => unreachable!(),
                };
                let mode = if step.op == Sqrt {
                    " rounding<nearest_even>"
                } else {
                    ""
                };
                format!("{name} %{}{mode} : {ty}", args[0])
            }
            Add | Sub | Mul | Div | Max | Min | And | Or => {
                let name = match step.op {
                    Add => "addf",
                    Sub => "subf",
                    Mul => "mulf",
                    Div => "divf",
                    Max => "maxf",
                    Min => "minf",
                    And => "andi",
                    Or => "ori",
                    _ => unreachable!(),
                };
                let mode = match step.op {
                    Max | Min => " propagate_nan",
                    And | Or => "",
                    _ => " rounding<nearest_even>",
                };
                format!("{name} %{}, %{}{mode} : {ty}", args[0], args[1])
            }
            Lt | Le | Gt | Ge | Eq | Ne => {
                let predicate = match step.op {
                    Lt => "less_than",
                    Le => "less_than_or_equal",
                    Gt => "greater_than",
                    Ge => "greater_than_or_equal",
                    Eq => "equal",
                    Ne => "not_equal",
                    _ => unreachable!(),
                };
                let order = if step.op == Ne {
                    "unordered"
                } else {
                    "ordered"
                };
                let f32 = TileType {
                    element: TileElement::F32,
                    ..result
                }
                .ty();
                format!(
                    "cmpf {predicate} {order} %{}, %{} : {f32} -> {ty}",
                    args[0], args[1]
                )
            }
            Not => {
                writeln!(ir, "    %ones{id} = constant <i1: true> : {ty}").unwrap();
                format!("xori %{}, %ones{id} : {ty}", args[0])
            }
            Where => {
                let mask = TileType {
                    element: TileElement::Mask,
                    ..result
                }
                .ty();
                format!(
                    "select %{}, %{}, %{} : {mask}, {ty}",
                    args[0], args[1], args[2]
                )
            }
            For(..) | Iteration | Next | IfBlock(..) | Else | EndIf | Extract(..) | Cat(_)
            | Reshape(..) | Transpose | Sum(_) | Maximum(_) | Mean(_) => {
                unreachable!()
            }
        };
        writeln!(ir, "    {dest} = {line}").unwrap();
    }
    Ok(())
}
