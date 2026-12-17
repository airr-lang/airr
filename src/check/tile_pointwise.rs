//! Lower implicit reads and explicit tile.load/permute into the same
//! output-indexed program. Each read has its own layout and token.
use super::{
    matrix::{self, origin},
    *,
};
use crate::{
    check::{Checked, Step},
    value::{TileIndices, TileNode, TileProgram, TileViews},
};
use airr_host_std::tensor::{TileElement, TileMath, TileMatrix, TileType, tile_types};
use airr_proof_ir::vc::gpu::{BlockFold, Format, Formula, Node, Op, Target};
use serde_json::json;
use std::collections::BTreeMap;

#[path = "tile_dense.rs"]
mod dense;
#[path = "tile_flow.rs"]
mod flow;

#[derive(Clone, Copy)]
pub(super) struct Launch<'a> {
    pub owner: usize,
    pub name: &'a str,
    pub pos: Position,
    pub explicit: bool,
    pub ordinal: i32,
    pub rng_key: Option<usize>,
    pub limit: Option<usize>,
}

struct Read {
    at: usize,
    slot: usize,
    axes: [usize; 2],
    block: [usize; 2],
    fill: Option<u32>,
    input: TileInput,
}

fn reads(
    body: &Checked,
    explicit: bool,
    block: [usize; 2],
    matrix: impl Fn(usize) -> Option<[usize; 2]>,
) -> Result<Vec<Read>, Diagnostic> {
    let steps = &body.steps;
    let mut reads = vec![];
    for (at, s) in steps.iter().enumerate() {
        let fail = |why| Diagnostic::new("TileError", s.pos, why).in_file(&s.source);
        match &s.instruction {
            Instruction::Apply(Operator::Tensor(TensorOp::TileMath(TileFn::Cat(axis))), args)
                if explicit =>
            {
                let slot = |i: usize| {
                    let s = &steps[origin(steps, args[i])];
                    match s.instruction {
                        Instruction::BlockArgument(id) if s.block == 0 => Some(id),
                        _ => None,
                    }
                };
                let (Some(a), Some(b)) = (slot(0), slot(1)) else {
                    continue;
                };
                let (Some(x), Some(y)) = (matrix(a), matrix(b)) else {
                    return Err(fail("matrix tile.cat requires two known matrix shapes"));
                };
                let axis = *axis;
                if x[1 - axis] != y[1 - axis] {
                    return Err(fail(
                        "matrix tile.cat requires matching dimensions outside its axis",
                    ));
                }
                x[axis]
                    .checked_add(y[axis])
                    .ok_or_else(|| fail("Tile cat length overflow"))?;
                for (slot, start, len) in [(a, 0, x[axis]), (b, x[axis], y[axis])] {
                    reads.push(Read {
                        at,
                        slot,
                        axes: [0, 1],
                        block,
                        input: TileInput::Segment(axis, start, len),
                        fill: None,
                    });
                }
            }
            Instruction::BlockArgument(slot) if !explicit => reads.push(Read {
                at,
                slot: *slot,
                fill: None,
                input: TileInput::Matrix,
                axes: [0, 1],
                block,
            }),
            Instruction::Apply(
                Operator::Tensor(
                    op @ (TensorOp::TileLoad
                    | TensorOp::TileLoadMatrix(..)
                    | TensorOp::TileGather(_)
                    | TensorOp::TileTake(_)
                    | TensorOp::TileScatterSum(_)
                    | TensorOp::TileBroadcast(_)
                    | TensorOp::TileBlockScale(_)
                    | TensorOp::TileLoadFill(..)),
                ),
                args,
            ) if explicit => {
                let Instruction::BlockArgument(slot) = steps[origin(steps, args[0])].instruction
                else {
                    return Err(fail("expected a Tile input"));
                };
                let (axes, block) = if let TensorOp::TileLoadMatrix(h, w)
                | TensorOp::TileLoadFill(h, w, _) = op
                    && args.len() == 3
                {
                    let axis = |v| {
                        matrix::block_axis(steps, v)
                            .ok_or_else(|| fail("matrix index requires tile.id on each axis"))
                    };
                    ([axis(args[1])?, axis(args[2])?], [*h, *w])
                } else {
                    ([0, 1], block)
                };
                if !matches!(axes, [0, 1] | [1, 0]) {
                    return Err(fail("matrix block axes must be a permutation"));
                }
                reads.push(Read {
                    at,
                    slot,
                    input: match op {
                        TensorOp::TileScatterSum(axis) => {
                            let Some([m, n]) = matrix(slot) else {
                                return Err(fail(
                                    "tile.scatter_sum requires a known source matrix shape",
                                ));
                            };
                            TileInput::ScatterSum(m, n, *axis)
                        }
                        TensorOp::TileTake(axes) => {
                            let Some([m, n]) = matrix(slot) else {
                                return Err(fail(
                                    "dynamic tile.gather requires a known source matrix shape",
                                ));
                            };
                            TileInput::Take(m, n, *axes)
                        }
                        TensorOp::TileBroadcast(axis) => TileInput::Vector(*axis),
                        TensorOp::TileBlockScale(axis) => TileInput::Scale(*axis),
                        _ if axes == [1, 0] => TileInput::Transposed,
                        _ => TileInput::Matrix,
                    },
                    fill: if let TensorOp::TileLoadFill(_, _, bits) = op {
                        Some(*bits)
                    } else {
                        None
                    },
                    axes,
                    block,
                });
            }
            _ => (),
        }
    }
    Ok(reads)
}

pub(super) fn constant(steps: &[Step], id: usize) -> Option<u32> {
    match &steps[origin(steps, id)].instruction {
        Instruction::Literal(Value::I64(n)) if *n as f32 as i128 == *n as i128 => {
            Some((*n as f32).to_bits())
        }
        Instruction::Literal(Value::F64(bits)) => {
            let x = f64::from_bits(*bits);
            (!x.is_finite() || (x as f32).is_finite()).then_some((x as f32).to_bits())
        }
        Instruction::Apply(Operator::Neg, args) => Some(constant(steps, args[0])? ^ (1 << 31)),
        _ => None,
    }
}

// Logical operands in source order. The normalized program puts all reads
// first. Keep both sets of edges for independent result congruence checking.
#[derive(Clone, Copy)]
struct ValueId {
    device: usize,
    source: usize,
}

type Source = (usize, Option<TileFn>, Vec<usize>);

#[derive(Default)]
struct Expression {
    graph: TileProgram,
    source: Vec<Source>,
    reads: usize,
}
impl Expression {
    fn push(&mut self, op: TileFn, args: &[ValueId], step: &Step) -> ValueId {
        let device = self.reads + self.graph.nodes.len();
        let source = self.source.len();
        self.source
            .push((device, Some(op), args.iter().map(|a| a.source).collect()));
        self.graph.nodes.push(TileNode {
            op,
            inputs: args.iter().map(|a| a.device).collect(),
            location: format!("{}:{}:{}", step.source, step.pos.line, step.pos.column),
        });
        ValueId { device, source }
    }
}

fn expression(
    body: &Checked,
    reads: &[Read],
    explicit: bool,
    pos: Position,
    start: usize,
) -> Result<(Expression, ValueId, usize), Diagnostic> {
    let mut expr = Expression {
        reads: reads.len(),
        ..Expression::default()
    };
    let steps = &body.steps;
    let mut values = vec![None; steps.len()];
    let mut stored = None;
    let mut loads = reads.iter().enumerate().peekable();
    for action in flow::actions(body, start, pos)? {
        let id = match &action {
            flow::Action::Step(id) => *id,
            flow::Action::Bind { dst, .. } | flow::Action::Forward { dst, .. } => *dst,
        };
        let s = &steps[id];
        let fail = |why| Diagnostic::new("TileError", s.pos, why).in_file(&s.source);
        if let Some((i, read)) = loads.next_if(|(_, read)| read.at == id) {
            let mut value = ValueId {
                device: i,
                source: expr.source.len(),
            };
            expr.source.push((i, None, vec![]));
            if let TileInput::Segment(axis, _, cut) = read.input {
                let (j, _) = loads
                    .next_if(|(_, r)| r.at == id)
                    .ok_or_else(|| fail("missing second Tile cat operand"))?;
                let right = ValueId {
                    device: j,
                    source: expr.source.len(),
                };
                expr.source.push((j, None, vec![]));
                let mask = expr.push(TileFn::Prefix(axis, cut), &[value], s);
                value = expr.push(TileFn::Where, &[mask, value, right], s);
            }
            if let Some(bits) = read.fill {
                let mask = expr.push(TileFn::Valid, &[value], s);
                let fill = expr.push(TileFn::Bits(bits), &[], s);
                value = expr.push(TileFn::Where, &[mask, value, fill], s);
            }
            values[id] = Some(value);
            continue;
        }
        let aligned = |v: usize| {
            let v = origin(steps, v);
            if reads.iter().any(|r| r.at == v && r.axes == [1, 0]) {
                return Err(fail("swapped block axes require tile.permute"));
            }
            values[v].ok_or_else(|| fail("expected a loaded tile with matching block axes"))
        };
        if let flow::Action::Forward { src, .. } = action {
            values[id] = Some(if let Some(bits) = constant(steps, src) {
                expr.push(TileFn::Bits(bits), &[], s)
            } else {
                aligned(src)?
            });
            continue;
        }
        if let flow::Action::Bind { op, inputs, .. } = action {
            let args = inputs
                .into_iter()
                .map(aligned)
                .collect::<Result<Vec<_>, _>>()?;
            values[id] = Some(expr.push(op, &args, s));
            continue;
        }
        values[id] = match &s.instruction {
            Instruction::Apply(Operator::Tensor(TensorOp::TileDropout(threshold)), args) => {
                let x = aligned(args[0])?;
                let mask = expr.push(TileFn::Keep(*threshold), &[x], s);
                let scale = if *threshold == 0 {
                    0f32
                } else {
                    (4294967296f64 / (*threshold as f64)) as f32
                };
                let factor = expr.push(TileFn::Bits(scale.to_bits()), &[], s);
                let scaled = expr.push(TileFn::Mul, &[x, factor], s);
                let zero = expr.push(TileFn::Bits(0), &[], s);
                Some(expr.push(TileFn::Where, &[mask, scaled, zero], s))
            }
            Instruction::Apply(Operator::Tensor(TensorOp::TilePermute), args) => {
                let v = origin(steps, args[0]);
                if !reads.iter().any(|r| r.at == v && r.axes == [1, 0]) {
                    return Err(fail("tile.permute requires a load with swapped block axes"));
                }
                values[v]
            }
            Instruction::Apply(
                Operator::Tensor(op @ (TensorOp::Add | TensorOp::Multiply | TensorOp::TileMath(_))),
                args,
            ) => {
                let op = match op {
                    TensorOp::Add => TileFn::Add,
                    TensorOp::Multiply => TileFn::Mul,
                    TensorOp::TileMath(op) => *op,
                    _ => unreachable!(),
                };
                let args = args
                    .iter()
                    .map(|&v| {
                        if let Some(bits) = constant(steps, v) {
                            Ok(expr.push(TileFn::Bits(bits), &[], s))
                        } else {
                            aligned(v)
                        }
                    })
                    .collect::<Result<Vec<_>, Diagnostic>>()?;
                Some(expr.push(op, &args, s))
            }
            Instruction::Apply(
                Operator::Tensor(TensorOp::TileStore | TensorOp::TileScatter(_)),
                args,
            ) if explicit => {
                if stored.replace((aligned(args[1])?, id)).is_some() {
                    return Err(fail("a tile entry must store exactly once"));
                }
                None
            }
            Instruction::BlockArgument(_) if explicit && s.block == 0 && s.ty == Ty::I64 => {
                Some(expr.push(TileFn::Limit, &[], s))
            }
            Instruction::BlockArgument(_) => continue,
            Instruction::Alias(_) => None,
            Instruction::Literal(Value::I64(_) | Value::F64(_) | Value::Bool(_) | Value::Null)
            | Instruction::Apply(
                Operator::Construct(_) | Operator::Vector | Operator::Tensor(TensorOp::TileId),
                _,
            ) if explicit => None,
            Instruction::Apply(Operator::Neg, _) if constant(steps, id).is_some() => None,
            // A scalar literal such as Inf can reach a loop through a
            // forwarded block parameter rather than a literal instruction.
            Instruction::Apply(Operator::Neg, args) if s.ty == Ty::F64 => {
                Some(expr.push(TileFn::Neg, &[aligned(args[0])?], s))
            }
            _ => return Err(fail("expected block-local Tile operations")),
        };
    }
    let (result, write) = if explicit {
        stored
    } else {
        let id = origin(steps, body.outputs[0]);
        values[id].map(|result| (result, id))
    }
    .ok_or_else(|| {
        Diagnostic::new(
            "TileError",
            pos,
            "expected one tile.store or a returned pointwise result",
        )
    })?;
    expr.graph.output = result.device;
    Ok((expr, result, write))
}

/// The accumulated block is the sole input. Reuse normal SSA and type
/// checking so the epilogue can neither reread inputs nor write twice.
pub(super) fn epilogue(
    body: &Checked,
    at: usize,
    block: [usize; 2],
    pos: Position,
) -> Result<TileProgram, Diagnostic> {
    let acc = Read {
        at,
        slot: 0,
        axes: [0, 1],
        block,
        fill: None,
        input: TileInput::Matrix,
    };
    Ok(expression(body, &[acc], true, pos, at)?.0.graph)
}

pub(super) fn term(
    id: usize,
    op: Option<TileMath>,
    operands: Vec<usize>,
    shape: Option<[usize; 2]>,
    types: &[TileType],
    input: Option<usize>,
) -> Node {
    use TileMath as M;
    let dtype = match types[id].element {
        TileElement::F32 => Format::F32,
        TileElement::Mask => Format::Mask,
        TileElement::BF16 => Format::BF16,
        TileElement::FP16 => Format::FP16,
        TileElement::E4M3FN => Format::E4M3FN,
        TileElement::E5M2 => Format::E5M2,
        TileElement::E2M1FN => Format::E2M1FN,
    };
    let source = || types[input.unwrap()].shape;
    let op = match op {
        None => Op::Input(id),
        Some(m) => match m {
            M::Bits(n) => Op::Bits(n),
            M::Limit => Op::Limit,
            M::For(lo, hi) => Op::For(lo, hi),
            M::Iteration => Op::Iteration,
            M::Next => Op::Next,
            M::IfBlock(axis, limit) => Op::IfBlock(axis, limit),
            M::Else => Op::Else,
            M::EndIf => Op::EndIf,
            M::Add => Op::Add,
            M::Sub => Op::Sub,
            M::Mul => Op::Mul,
            M::Div => Op::Div,
            M::Max => Op::MaxPropagateNan,
            M::Min => Op::MinPropagateNan,
            M::Neg => Op::Neg,
            M::Abs => Op::Abs,
            M::Ceil => Op::Ceil,
            M::Floor => Op::Floor,
            M::Exp => Op::Exp,
            M::Exp2 => Op::Exp2,
            M::Log => Op::Log,
            M::Log2 => Op::Log2,
            M::Sqrt => Op::Sqrt,
            M::Rsqrt => Op::Rsqrt,
            M::Sin => Op::Sin,
            M::Cos => Op::Cos,
            M::Tanh => Op::Tanh,
            M::Lt => Op::Lt,
            M::Le => Op::Le,
            M::Gt => Op::Gt,
            M::Ge => Op::Ge,
            M::Eq => Op::Eq,
            M::Ne => Op::Ne,
            M::And => Op::And,
            M::Or => Op::Or,
            M::Not => Op::Not,
            M::Valid => Op::Valid,
            M::Coord(axis) => Op::Coordinate {
                axis,
                width: source()[axis],
                extent: shape.map(|s| s[axis]),
            },
            M::Keep(n) => Op::PhiloxKeep(n),
            M::Scan(axis, reverse) => Op::Scan {
                axis,
                reverse,
                width: source()[axis],
                extent: shape.map(|s| s[axis]),
            },
            M::Prefix(axis, end) => Op::Prefix {
                axis,
                end,
                extent: shape.expect("static prefix")[axis],
            },
            M::Where => Op::Select,
            M::Extract(i, j, h, w) => Op::Extract {
                source: source(),
                index: [i, j],
                shape: [h, w],
            },
            M::Cat(axis) => Op::Cat {
                source: source(),
                axis,
            },
            M::Reshape(h, w) => Op::Reshape {
                source: source(),
                shape: [h, w],
            },
            M::Transpose => Op::Transpose(source()),
            M::RoundBF16 | M::RoundFP16 | M::RoundE4M3FN | M::RoundE5M2 | M::RoundE2M1FN => {
                Op::RoundEven
            }
            M::Widen => Op::Widen,
            M::Sum(axis) | M::Maximum(axis) | M::Mean(axis) => {
                let op = match m {
                    M::Sum(_) => BlockFold::Sum,
                    M::Maximum(_) => BlockFold::Max,
                    _ => BlockFold::Mean,
                };
                let width = source()[axis];
                Op::Fold {
                    op,
                    axis,
                    width,
                    extent: if width == types[0].shape[axis] {
                        shape.map(|s| s[axis])
                    } else {
                        Some(width)
                    },
                }
            }
        },
    };
    Node {
        operation: id,
        op,
        dtype,
        operands,
    }
}
fn formula(
    graph: &TileProgram,
    source: &[Source],
    types: &[TileType],
    shape: Option<[usize; 2]>,
    reads: usize,
    write: usize,
    root: ValueId,
) -> Target {
    let nodes = graph.steps();
    let mut device = Formula::default();
    for i in 0..reads {
        device.nodes.push(term(i, None, vec![], shape, types, None));
    }
    for (i, node) in nodes.iter().enumerate() {
        device.nodes.push(term(
            reads + i,
            Some(node.op),
            node.inputs.to_vec(),
            shape,
            types,
            node.inputs.first().copied(),
        ));
    }
    device.results.push(graph.output);
    let mut reference = Formula::default();
    for (id, kind, args) in source {
        let input = args.first().map(|&i| source[i].0);
        reference.nodes.push(term(
            *id,
            kind.map(TileFn::lower),
            args.clone(),
            shape,
            types,
            input,
        ));
    }
    reference.results.push(root.source);
    Target {
        inputs: (0..reads).map(|i| (i, Format::F32)).collect(),
        device,
        reference,
        stores: vec![(write, reads, Format::F32)],
    }
}

impl Compiler<'_, '_> {
    pub(super) fn pointwise_tiles(
        &self,
        body: &Checked,
        args: &[usize],
        block: [usize; 2],
        options: &BTreeMap<&str, usize>,
        launch @ Launch {
            owner,
            name,
            pos,
            explicit,
            ordinal,
            rng_key,
            limit,
        }: Launch<'_>,
    ) -> Result<(TensorOp, Vec<usize>), Diagnostic> {
        let fail = |why| Diagnostic::new("TileError", pos, why);
        let reads = reads(body, explicit, block, |slot| {
            self.static_matrix(*args.get(slot)?)
        })?;
        if reads.iter().any(|r| r.slot >= args.len()) {
            return Err(fail("expected a Tile matrix input"));
        }
        if reads.iter().any(|r| body.steps[r.at].block != 0) {
            return Err(fail(
                "Tile control flow requires loads before the first loop or branch",
            ));
        }
        let mut vectors = vec![vec![]; reads.len()];
        for (read, slots) in reads.iter().zip(&mut vectors) {
            if let Instruction::Apply(
                Operator::Tensor(TensorOp::TileTake(_) | TensorOp::TileScatterSum(_)),
                ids,
            ) = &body.steps[read.at].instruction
            {
                for &id in &ids[1..] {
                    let Instruction::BlockArgument(slot) =
                        body.steps[origin(&body.steps, id)].instruction
                    else {
                        return Err(fail("expected a Tile index vector input"));
                    };
                    slots.push(slot);
                }
            }
        }
        if reads.is_empty()
            || (0..args.len()).any(|i| {
                !reads.iter().any(|r| r.slot == i) && !vectors.iter().any(|s| s.contains(&i))
            })
        {
            return Err(fail("each matrix input needs a tile.load"));
        }
        let (expr, root, write) = expression(body, &reads, explicit, pos, 0)?;
        let access = |at: usize| match &body.steps[at].instruction {
            Instruction::Apply(
                Operator::Tensor(TensorOp::TileGather(t) | TensorOp::TileScatter(t)),
                _,
            ) => t.clone(),
            _ => TileIndices::default(),
        };
        let mut concat_shape = None;
        for pair in reads.windows(2) {
            if let [
                TileInput::Segment(axis, _, left),
                TileInput::Segment(_, _, right),
            ] = [pair[0].input, pair[1].input]
                && pair[0].at == pair[1].at
            {
                let mut shape = self.static_matrix(args[pair[0].slot]).unwrap();
                shape[axis] = left + right;
                if concat_shape.replace(shape).is_some_and(|s| s != shape)
                    || options
                        .get("out_shape")
                        .is_some_and(|&id| self.tile_dimensions(id) != Some(shape))
                {
                    return Err(fail("Tile cat output must cover both segments exactly"));
                }
            }
        }
        let inferred = concat_shape.or_else(|| {
            reads.iter().zip(&vectors).find_map(|(read, slots)| {
                if matches!(
                    read.input,
                    TileInput::Vector(_) | TileInput::Scale(_) | TileInput::ScatterSum(..)
                ) {
                    return None;
                }
                let mut shape = self.static_matrix(args[read.slot])?;
                if let TileInput::Take(_, _, axes) = read.input {
                    for (axis, &slot) in (0..2).filter(|axis| axes & (1 << axis) != 0).zip(slots) {
                        let dims = self.static_tile_shape(args[slot])?;
                        let [length] = dims.as_slice() else {
                            return None;
                        };
                        shape[axis] = *length;
                    }
                    return Some(shape);
                }
                let maps = access(read.at);
                let tables = maps.tables();
                Some(read.axes.map(|axis| {
                    if tables[axis].is_empty() {
                        shape[axis]
                    } else {
                        tables[axis].len()
                    }
                }))
            })
        });
        if inferred.is_none()
            && options.is_empty()
            && args.iter().all(|&a| self.static_tile_shape(a).is_none())
            && reads.iter().all(|r| {
                r.input == TileInput::Matrix
                    && r.axes == [0, 1]
                    && r.block == block
                    && access(r.at) == TileIndices::default()
            })
            && access(write) == TileIndices::default()
        {
            let buffers = reads
                .iter()
                .map(|r| args[r.slot])
                .chain(rng_key)
                .chain(limit)
                .collect::<Vec<_>>();
            let types = buffers
                .iter()
                .map(|&id| self.steps[id].ty.clone())
                .collect::<Vec<_>>();
            let op = crate::dialect::tile::checked(
                TensorOp::LaunchDenseTiles(expr.graph, reads.len(), block[0], block[1], ordinal),
                &types,
                pos,
            )?;
            let TensorOp::LaunchDenseTiles(graph, ..) = &op else {
                unreachable!()
            };
            dense::Entry {
                launch,
                body,
                block,
                reads: &reads,
                write,
            }
            .verify(self.project, graph, &expr.source, root)?;
            return Ok((op, buffers));
        }
        let mut inputs = vec![];
        let mut buffers = vec![];
        for (read, slots) in reads.iter().zip(&vectors) {
            let mut opts = options.clone();
            for key in ["input_offset", "input_stride"] {
                if let Some(&id) = options.get(key)
                    && let Instruction::Apply(Operator::Construct(_) | Operator::Vector, items) =
                        &self.original(id).instruction
                {
                    if items.len() != args.len() {
                        return Err(fail("expected a layout value per matrix input"));
                    }
                    opts.insert(key, items[read.slot]);
                }
            }
            let input = args[read.slot];
            let layout = if !opts.contains_key("input_stride")
                && !opts.contains_key("input_offset")
                && matches!(
                    body.steps[read.at].instruction,
                    Instruction::Apply(Operator::Tensor(TensorOp::TileGather(_)), _)
                )
                && let Some([m, n]) = self.static_matrix(input)
            {
                TileInput::Gather(m, n)
            } else {
                read.input
            };
            let sig = self.matrix_config(input, block, &opts, layout, inferred, pos)?;
            let plan = sig.plan();
            for (axis, &slot) in plan.index_axes().zip(slots) {
                if self
                    .static_tile_shape(args[slot])
                    .is_some_and(|s| s != [plan.index_length(axis)])
                {
                    if matches!(sig.input, TileInput::ScatterSum(..)) {
                        return Err(fail(
                            "Tile index vector length must match scatter source axis",
                        ));
                    }
                    return Err(fail("Tile index vector length must match output axis"));
                }
            }
            inputs.push(sig);
            buffers.push(input);
        }
        buffers.extend(options.get("initial").copied());
        buffers.extend(vectors.iter().flatten().map(|&slot| args[slot]));
        buffers.extend(rng_key);
        buffers.extend(limit);
        let types = buffers
            .iter()
            .map(|&id| self.steps[id].ty.clone())
            .collect::<Vec<_>>();
        let indices = reads
            .iter()
            .map(|r| access(r.at))
            .chain(std::iter::once(access(write)))
            .collect();
        let op = crate::dialect::tile::checked(
            TensorOp::LaunchTiles(expr.graph, TileViews { inputs, indices }, ordinal),
            &types,
            pos,
        )?;
        let TensorOp::LaunchTiles(graph, views, _) = &op else {
            unreachable!()
        };
        let plans = views.inputs.iter().map(|v| v.plan()).collect::<Vec<_>>();
        let nodes = graph.steps();
        let types = tile_types(block, plans[0].shape, reads.len(), &nodes, graph.output)
            .map_err(|e| Diagnostic::new("TileError", pos, e.to_string()))?;
        let shape = plans[0].shape;
        let numeric = formula(
            graph,
            &expr.source,
            &types,
            Some(shape),
            reads.len(),
            write,
            root,
        );
        let indices = views
            .indices
            .iter()
            .map(TileIndices::tables)
            .collect::<Vec<_>>();
        let mlir = TileMatrix::pointwise(
            &plans,
            airr_host_std::tensor::TileExpr {
                nodes: &nodes,
                result: graph.output,
                indices: &indices,
            },
        )
        .map_err(|e| Diagnostic::new("TileError", pos, e.to_string()))?;
        let out = plans[0];
        if self.project.cfg.vc_report {
            eprintln!(
                "rn.tile {name} reads={} ops={} output={:?} dtype=f32",
                reads.len(),
                nodes.len(),
                out.shape
            );
        }
        // The layout proof ranges over arbitrary valid matrix coordinates.
        // Check the map into that domain and the scatter inverse separately.
        let mut inverse = [Vec::new(), Vec::new()];
        for (i, axes) in indices.iter().enumerate() {
            let store = i == reads.len();
            let at = if store { write } else { reads[i].at };
            let source = access(at);
            for (axis, &table) in axes.iter().enumerate() {
                let expected = source.tables()[axis];
                let Some((fallback, splits)) = airr_host_std::tensor::tile_lookup(table) else {
                    if !expected.is_empty() {
                        return Err(fail("missing Tile index lowering"));
                    }
                    continue;
                };
                let preimages = airr_proof_ir::vc::gpu::verify_tile_index(
                    expected,
                    if store {
                        out.shape[axis]
                    } else {
                        plans[i].input_shape()[axis]
                    },
                    fallback,
                    &splits,
                    store,
                )
                .map_err(|e| {
                    Diagnostic::new("VerificationError", body.steps[at].pos, e.to_string())
                })?;
                if store {
                    inverse[axis] = preimages;
                }
                if self.project.cfg.vc_report {
                    let kind = if store { "scatter" } else { "gather" };
                    eprintln!(
                        "Tile {name} {kind} axis={axis} checked={} unique_writers={store}",
                        table.len()
                    );
                }
            }
        }
        let mut token = 0;
        let tokens = plans
            .iter()
            .map(|plan| {
                let previous = token;
                if !plan.input_shape().contains(&0) && !out.shape.contains(&0) {
                    token += 1 + plan.index_axes().count();
                }
                [previous, token]
            })
            .collect::<Vec<_>>();
        let mut details = json!({
            "op":"rn.tile","dtype":"f32","graph":graph,
            "rng":rng_key.map(|key|json!({"key":key,"version":airr_host_std::tensor::rng::REPLAY_VERSION,"counter":["row","column"]})),
            "types":types.iter().map(|t|json!({"shape":t.shape,"element":format!("{:?}",t.element)})).collect::<Vec<_>>(),
            "reads":reads.iter().zip(&plans).enumerate().map(|(i,(r,p))| json!({
                "operation":r.at,"argument":r.slot,"indices":views.indices[i],"mapping":views.inputs[i].input,"axes":r.axes,"block":r.block,"shape":p.input_shape(),
                "strides":[p.input_stride,1],"offset":p.input_offset,"padding":r.fill.unwrap_or(0),"tokens":tokens[i]
            })).collect::<Vec<_>>(),
            "store":{"operation":write,"indices":views.indices[reads.len()],"inverse":inverse,"axes":[0,1],"block":block,"shape":out.shape,"strides":[out.output_stride,1],
                "offset":out.output_offset,"initial":options.contains_key("initial"),"token":token}
        });
        if let Some(id) = limit {
            details["limit"] =
                json!({"argument":args.len(),"value":id,"min":-(1i64<<24),"max":1i64<<24});
        }
        if views.index_buffers() > 0 {
            details["index_arguments"] = json!(vectors);
            if views
                .inputs
                .iter()
                .any(|v| matches!(v.input, TileInput::Take(..)))
            {
                details["index_policy"] =
                    json!({"dtype":"i64","invalid":"zero","comparison":"unsigned"});
            }
            if views
                .inputs
                .iter()
                .any(|v| matches!(v.input, TileInput::ScatterSum(..)))
            {
                details["scatter_sum"] = json!({"dtype":"i64","invalid":"skip","order":"source","initial":0,"add":"f32.nearest_even","carry":["sum","token"]});
            }
        }
        let entry = matrix::EntryProof {
            owner,
            name,
            pos,
            ordinal,
            capture: None,
            program: Some((&mlir, &details)),
        };
        for (i, (read, &sig)) in reads.iter().zip(&views.inputs).enumerate() {
            matrix::verify_access(
                self.project,
                body,
                &entry,
                sig,
                matrix::Access {
                    read: read.at,
                    write,
                    axes: read.axes,
                    input_block: read.block,
                    lane_axes: if sig.input == TileInput::Transposed {
                        [1, 0]
                    } else {
                        [0, 1]
                    },
                },
                (i + 1 == reads.len()).then_some(&numeric),
            )?;
        }
        Ok((op, buffers))
    }
}
