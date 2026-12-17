//! Reconstruct the two-dimensional access map from the checked load, its
//! tile.id operands and the unique store. The device compiler and the
//! runtime use the same validated plan.
use super::*;
use crate::{
    check::{Checked, Step},
    modules::Project,
    value::TileSignature,
};
use airr_proof_ir::vc::{Conditions, Sort, V, digest};
use serde_json::json;
use std::{collections::BTreeMap, num::NonZeroU32};

impl Compiler<'_, '_> {
    pub(super) fn tile_pair(&self, id: usize) -> Option<[usize; 2]> {
        let s = self.original(id);
        if s.ty.array_parts().is_none() && !matches!(s.ty, Ty::Vector(_)) {
            return None;
        }
        let Instruction::Apply(Operator::Construct(_) | Operator::Vector, items) = &s.instruction
        else {
            return None;
        };
        items.as_slice().try_into().ok()
    }

    pub(in crate::check) fn tile_size(&self, id: usize) -> Option<usize> {
        match self.original(id).instruction {
            Instruction::Literal(Value::I64(n)) => usize::try_from(n).ok(),
            Instruction::Literal(Value::Usize(n)) => Some(n),
            _ => None,
        }
    }

    pub(in crate::check) fn tile_dimensions(&self, id: usize) -> Option<[usize; 2]> {
        let [a, b] = self.tile_pair(id)?;
        Some([self.tile_size(a)?, self.tile_size(b)?])
    }

    pub(super) fn tile_sizes(&self, id: usize) -> Option<Vec<usize>> {
        let s = self.original(id);
        if s.ty.array_parts().is_none() && !matches!(s.ty, Ty::Vector(_)) {
            return None;
        }
        let Instruction::Apply(Operator::Construct(_) | Operator::Vector, items) = &s.instruction
        else {
            return None;
        };
        items.iter().map(|&v| self.tile_size(v)).collect()
    }

    pub(super) fn static_matrix(&self, id: usize) -> Option<[usize; 2]> {
        self.static_tile_shape(id)?.try_into().ok()
    }

    pub(super) fn static_tile_shape(&self, mut id: usize) -> Option<Vec<usize>> {
        loop {
            let Instruction::Apply(Operator::Tensor(op), args) = &self.original(id).instruction
            else {
                return None;
            };
            match (op, args.as_slice()) {
                (TensorOp::New(_), [value]) if self.steps[*value].ty.tensor_parts().is_none() => {
                    return Some(self.steps[*value].ty.tensor_input().1);
                }
                (TensorOp::New(_), [_, shape]) | (TensorOp::Fill(..), [shape]) => {
                    return self.tile_sizes(*shape);
                }
                (
                    TensorOp::New(_) | TensorOp::ToDevice(_) | TensorOp::ToCpu | TensorOp::Clone,
                    [src],
                ) => id = *src,
                (TensorOp::ViewPack, [view]) => {
                    // A dense pack has the shape of the view, even when
                    // the backing allocation is a flat grouped product.
                    let Instruction::Apply(Operator::Tensor(TensorOp::View), parts) =
                        &self.original(*view).instruction
                    else {
                        return None;
                    };
                    let [_, layout] = parts.as_slice() else {
                        return None;
                    };
                    let Instruction::Apply(Operator::Tensor(TensorOp::LayoutMake), dims) =
                        &self.original(*layout).instruction
                    else {
                        return None;
                    };
                    return self.tile_sizes(dims[0]);
                }
                (
                    TensorOp::LaunchGroupedProduct(..) | TensorOp::LaunchCountedProduct(..),
                    [_, _, bias, ..],
                ) => id = *bias,
                (TensorOp::LaunchProduct(sig, _), _) if !sig.groups.is_empty() => {
                    return Some(vec![sig.plan(&[]).group_layout().ok()?.counts[2]]);
                }
                (TensorOp::LaunchProduct(sig, _), _) => {
                    return Some(sig.batch.iter().copied().chain([sig.m, sig.n]).collect());
                }
                (
                    TensorOp::LaunchHistogram(crate::value::TileBins::Fixed(bins), ..)
                    | TensorOp::LaunchLastIndex(crate::value::TileBins::Fixed(bins), ..),
                    _,
                ) => {
                    return Some(vec![usize::try_from(*bins).ok()?]);
                }
                (TensorOp::LaunchScan(..) | TensorOp::LaunchIndices(..), [src, ..]) => id = *src,
                (TensorOp::LaunchReduction(sig, _), _) => {
                    return Some(vec![[sig.rows, sig.cols][1 - sig.axis]]);
                }
                (TensorOp::LaunchTiles(_, views, _), args) => {
                    // Only an initial f32 buffer supplies the physical
                    // output shape. A following i64 tensor is an index
                    // vector, including when a stream or scalar follows it.
                    if let Some(&next) = args.get(views.inputs.len())
                        && self.steps[next].ty.tensor_parts()
                            == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32)))
                    {
                        id = next;
                    } else {
                        return Some(views.inputs.first()?.plan().shape.to_vec());
                    }
                }
                (TensorOp::LaunchMatrix(sig, _), [_] | [_, _])
                    if args.len() == 1 || self.steps[args[1]].ty.is_cuda_stream() =>
                {
                    return Some(sig.plan().shape.to_vec());
                }
                (TensorOp::LaunchMatrix(..), [_, initial, ..]) => id = *initial,
                _ => return None,
            }
        }
    }

    pub(super) fn matrix_config(
        &self,
        input: usize,
        [height, width]: [usize; 2],
        options: &BTreeMap<&str, usize>,
        layout: TileInput,
        inferred: Option<[usize; 2]>,
        pos: Position,
    ) -> Result<TileSignature, Diagnostic> {
        let error = |s| Diagnostic::new("TileError", pos, s);
        let shape = self.static_tile_shape(input);
        let transpose = layout == TileInput::Transposed;
        let vector = matches!(layout, TileInput::Vector(_));
        let known = shape
            .as_deref()
            .and_then(|s| <[usize; 2]>::try_from(s).ok());
        if !vector && options.is_empty() && shape.as_ref().is_some_and(|s| s.len() == 1) {
            return Err(error(
                "rank-one input requires a tile_shape with one power of two",
            ));
        }
        let [rows, cols] = match options.get("out_shape") {
            Some(&id) => self.tile_dimensions(id),
            None if options.is_empty() => {
                inferred.or_else(|| known.map(|[m, n]| if transpose { [n, m] } else { [m, n] }))
            }
            _ => None,
        }
        .ok_or_else(|| error("matrix launch requires constant out_shape = [rows, columns]"))?;
        let opt = |key, default| match options.get(key) {
            None => Ok(default),
            Some(&id) => self
                .tile_size(id)
                .ok_or_else(|| error("Tile strides and offsets must be nonnegative constants")),
        };
        let sig = TileSignature {
            rows,
            cols,
            height,
            width,
            input: layout,
            input_stride: opt(
                "input_stride",
                match layout {
                    TileInput::Transposed => rows,
                    TileInput::Gather(_, cols)
                    | TileInput::Take(_, cols, _)
                    | TileInput::ScatterSum(_, cols, _) => cols,
                    TileInput::Segment(1, _, len) => len,
                    TileInput::Vector(0) => 1,
                    TileInput::Scale(1) => cols.div_ceil(width.max(1)),
                    _ => cols,
                },
            )?,
            output_stride: opt("out_stride", cols)?,
            input_offset: opt("input_offset", 0)?,
            output_offset: opt("out_offset", 0)?,
        };
        let bounds = sig
            .plan()
            .bounds()
            .map_err(|e| Diagnostic::new("TileError", pos, e.to_string()))?;
        if let TileInput::Vector(axis) = layout {
            if shape.is_some_and(|s| s != [[rows, cols][axis]]) {
                return Err(error("Tile broadcast vector length must match output axis"));
            }
        } else if let Some(dims) = shape
            && ((sig.input_offset == 0
                && sig.input_stride == sig.plan().input_shape()[1]
                && dims != sig.plan().input_shape())
                || dims.into_iter().fold(1usize, usize::saturating_mul) < bounds.input_elements)
        {
            return Err(error("Tile input shape or capacity mismatch"));
        }
        if let Some(&id) = options.get("initial")
            && let Some(dims) = self.static_tile_shape(id)
            && dims.into_iter().fold(1usize, usize::saturating_mul) < bounds.output_elements
        {
            return Err(error("short Tile initial output"));
        }
        if (sig.output_stride != cols || sig.output_offset != 0) && !options.contains_key("initial")
        {
            return Err(error("pitched Tile output requires initial storage"));
        }
        Ok(sig)
    }
}

pub(super) fn origin(steps: &[Step], mut id: usize) -> usize {
    while let Instruction::Alias(next) = steps[id].instruction {
        id = next;
    }
    id
}

pub(super) fn block_axis(steps: &[Step], v: usize) -> Option<usize> {
    if let Instruction::Apply(Operator::Tensor(TensorOp::TileId), p) =
        &steps[origin(steps, v)].instruction
        && let [axis] = p.as_slice()
        && let Instruction::Literal(Value::I64(k)) = steps[origin(steps, *axis)].instruction
    {
        return usize::try_from(k).ok();
    }
    None
}

pub(super) struct Access {
    pub read: usize,
    pub write: usize,
    pub axes: [usize; 2],
    pub input_block: [usize; 2],
    pub lane_axes: [usize; 2],
}

pub(super) struct EntryProof<'a> {
    pub owner: usize,
    pub name: &'a str,
    pub pos: Position,
    pub ordinal: i32,
    pub capture: Option<(Position, usize)>,
    pub program: Option<(&'a str, &'a serde_json::Value)>,
}

pub(super) fn verify(
    project: &Project<'_>,
    body: &Checked,
    owner: usize,
    name: &str,
    pos: Position,
    sig: TileSignature,
    (ordinal, capture): (i32, Option<(Position, usize)>),
) -> Result<(), Diagnostic> {
    let mut load = None;
    let mut store = None;
    let mut axes = [0usize, 1];
    let mut permute = None;
    let mut input_block = sig.plan().block;
    let steps = &body.steps;
    for (id, s) in steps.iter().enumerate() {
        let fail = |why| Diagnostic::new("TileError", s.pos, why).in_file(&s.source);
        match &s.instruction {
            Instruction::Apply(
                Operator::Tensor(op @ (TensorOp::TileLoad | TensorOp::TileLoadMatrix(..))),
                args,
            ) => {
                if let TensorOp::TileLoadMatrix(h, w) = op {
                    input_block = [*h, *w];
                }
                if load.replace(id).is_some() {
                    return Err(fail("matrix copy needs exactly one tile.load"));
                }
                if let [_, a, b] = args.as_slice() {
                    let invalid = || fail("matrix index requires tile.id on each axis");
                    axes = [
                        block_axis(steps, *a).ok_or_else(invalid)?,
                        block_axis(steps, *b).ok_or_else(invalid)?,
                    ];
                }
            }
            Instruction::Apply(Operator::Tensor(TensorOp::TilePermute), args) => {
                if permute.replace(id).is_some() || load != Some(origin(steps, args[0])) {
                    return Err(fail(
                        "transpose requires a single permutation of a loaded tile",
                    ));
                }
            }
            Instruction::Apply(Operator::Tensor(TensorOp::TileStore), args) => {
                if store.replace(id).is_some() || permute.or(load) != Some(origin(steps, args[1])) {
                    return Err(fail("matrix copy must store the loaded value exactly once"));
                }
            }
            Instruction::BlockArgument(_)
            | Instruction::Alias(_)
            | Instruction::Literal(Value::I64(_) | Value::Null)
            | Instruction::Apply(
                Operator::Construct(_) | Operator::Vector | Operator::Tensor(TensorOp::TileId),
                _,
            ) => (),
            _ => return Err(fail("unsupported operation in matrix copy")),
        }
    }
    let missing = || Diagnostic::new("TileError", pos, "matrix copy requires a load and a store");
    let (read, write) = (load.ok_or_else(missing)?, store.ok_or_else(missing)?);
    let lane_axes = if permute.is_some() { [1, 0] } else { [0, 1] };
    verify_access(
        project,
        body,
        &EntryProof {
            owner,
            name,
            pos,
            ordinal,
            capture,
            program: None,
        },
        sig,
        Access {
            read,
            write,
            axes,
            input_block,
            lane_axes,
        },
        None,
    )
}

pub(super) struct Control<'a> {
    numeric: Option<&'a airr_proof_ir::vc::gpu::Target>,
    pub iteration: Option<V>,
    pub parameter: Option<V>,
}

impl<'a> Control<'a> {
    pub fn new(vc: &mut Conditions, numeric: Option<&'a airr_proof_ir::vc::gpu::Target>) -> Self {
        use airr_proof_ir::vc::gpu::Op;
        let iteration = numeric
            .filter(|n| {
                n.device
                    .nodes
                    .iter()
                    .any(|node| matches!(node.op, Op::For(..)))
            })
            .map(|_| vc.fresh(Sort::Int));
        let parameter = numeric
            .filter(|n| {
                n.device
                    .nodes
                    .iter()
                    .any(|node| matches!(node.op, Op::Limit))
            })
            .map(|_| vc.fresh(Sort::Int));

        Self {
            numeric,
            iteration,
            parameter,
        }
    }

    pub fn prove(
        &self,
        blocks: &[V; 2],
        other: &[V; 2],
        write: usize,
        mut prove: impl FnMut(usize, &str, &[V], V),
    ) {
        use airr_proof_ir::vc::gpu::Op;
        let Self {
            numeric,
            iteration,
            parameter,
        } = self;
        // The formula relates the carried values at the same iteration.
        // Prove the unit-step schedule separately, including empty ranges.
        for node in numeric.iter().flat_map(|n| &n.device.nodes) {
            match node.op {
                Op::For(lo, hi) => {
                    let i = iteration.as_ref().unwrap();
                    let hi = hi
                        .map(V::from)
                        .unwrap_or_else(|| parameter.clone().unwrap());
                    let invariant = |n: &V| V::from(lo).le(n).and(n.eqv(lo).or(n.le(&hi)));
                    let next = i.plus(1);
                    let running = [hi.between(-(1 << 24), 1 << 24), invariant(i), i.lt(&hi)];
                    prove(write, "range_entry", &[i.eqv(lo)], invariant(i));
                    prove(
                        write,
                        "range_step",
                        &running,
                        invariant(&next)
                            .and(i.between(-(1 << 24), 1 << 24))
                            .and(next.between(i32::MIN, i32::MAX)),
                    );
                    prove(
                        write,
                        "range_decreases",
                        &running,
                        hi.minus(&next).between(0, hi.minus(i).minus(1)),
                    );
                    prove(
                        write,
                        "range_exit",
                        &[invariant(i), hi.le(i)],
                        hi.le(lo)
                            .and(i.eqv(lo))
                            .or(V::from(lo).le(&hi).and(i.eqv(&hi))),
                    );
                }
                Op::IfBlock(axis, limit) => {
                    let limit = limit
                        .map(V::from)
                        .unwrap_or_else(|| parameter.clone().unwrap());
                    let a = &blocks[axis];
                    let b = &other[axis];
                    prove(
                        write,
                        "uniform_block_branch",
                        &[a.eqv(b)],
                        a.lt(&limit).eqv(b.lt(&limit)),
                    );
                }
                _ => {}
            }
        }
    }
}

pub(super) fn verify_access(
    project: &Project<'_>,
    body: &Checked,
    entry: &EntryProof<'_>,
    sig: TileSignature,
    Access {
        read,
        write,
        axes,
        input_block,
        lane_axes,
    }: Access,
    numeric: Option<&airr_proof_ir::vc::gpu::Target>,
) -> Result<(), Diagnostic> {
    let EntryProof {
        owner,
        name,
        pos,
        ordinal,
        capture,
        program,
    } = *entry;
    let steps = &body.steps;
    if axes != lane_axes {
        return Err(Diagnostic::new(
            "VerificationError",
            steps[read].pos,
            "matrix block axes do not match the stored value",
        ));
    }
    let plan = sig.plan();
    if input_block != lane_axes.map(|a| plan.block[a]) {
        return Err(Diagnostic::new(
            "TileError",
            steps[read].pos,
            "matrix load shape must match the block after permutation",
        ));
    }
    let bounds = plan
        .bounds()
        .map_err(|e| Diagnostic::new("TileError", pos, e.to_string()))?;
    let cfg = &project.cfg;
    let mut vc = Conditions::default();
    let mut operations = vec![];
    let blocks = [vc.fresh(Sort::Int), vc.fresh(Sort::Int)];
    let lanes = [vc.fresh(Sort::Int), vc.fresh(Sort::Int)];
    let other = [vc.fresh(Sort::Int), vc.fresh(Sort::Int)];
    let element = [vc.fresh(Sort::Int), vc.fresh(Sort::Int)];
    let control = Control::new(&mut vc, numeric);
    let mut prove = |op: usize, kind: &str, facts: &[V], goal: V| {
        let at = steps[op].pos;
        vc.push(at.line, at.column, kind, facts, &goal);
        operations.push(op);
    };
    control.prove(&blocks, &other, write, &mut prove);
    let mut domain = vec![];
    let coords: [V; 2] = std::array::from_fn(|axis| {
        let width = plan.block[axis];
        let limit = V::from(plan.shape[axis]);
        let grid = V::from(bounds.grid[axis] as usize);
        let index = blocks[axis].times(width).plus(&lanes[axis]);
        let facts = [blocks[axis].index(&grid), lanes[axis].index(&width.into())];
        prove(write, "axis_fits", &facts, index.between(0, i64::MAX));
        if program.is_some() && plan.shape[axis] > width && !plan.shape[axis].is_multiple_of(width)
        {
            // The reduction branches on the block coordinate alone.
            // Every lane in that block therefore selects the same tree.
            let full = plan.shape[axis] / width;
            let tail = plan.shape[axis] % width;
            prove(
                write,
                "block_tail_branch",
                &facts,
                index
                    .lt(&limit)
                    .eqv(blocks[axis].lt(full).or(lanes[axis].lt(tail))),
            );
        }
        domain.extend(facts);
        // A writer for every logical coordinate, independently on each axis.
        let e = &element[axis];
        let (b, t) = e.div_rem_positive(NonZeroU32::new(width as u32).unwrap());
        prove(
            write,
            "axis_coverage",
            &[e.index(&limit)],
            b.index(&grid)
                .and(t.index(&width.into()))
                .and(b.times(width).plus(t).eqv(e)),
        );
        let q = &other[axis];
        prove(
            write,
            "axis_unique_writer",
            &[
                q.index(&grid),
                index.between(q.times(width), q.times(width).plus(width - 1)),
                blocks[axis].index(&grid),
                lanes[axis].index(&width.into()),
            ],
            blocks[axis]
                .eqv(q)
                .and(index.minus(q.times(width)).eqv(&lanes[axis])),
        );
        index
    });
    let valid = |v: &[V; 2]| {
        v[0].index(&sig.rows.into())
            .and(v[1].index(&sig.cols.into()))
    };
    let mut active = domain.clone();
    active.push(coords[0].lt(sig.rows).and(coords[1].lt(sig.cols)));
    prove(write, "active_coordinates", &active, valid(&coords));
    let offset = |v: &[V; 2], pitch: usize, base: usize| v[0].times(pitch).plus(&v[1]).plus(base);
    let gather = matches!(sig.input, TileInput::Gather(..) | TileInput::Take(..));
    let scatter_sum = matches!(sig.input, TileInput::ScatterSum(..));
    let vector_axis = if let TileInput::Vector(a) = sig.input {
        Some(a)
    } else {
        None
    };
    let segment = matches!(sig.input, TileInput::Segment(..));
    let scale = matches!(sig.input, TileInput::Scale(_));
    let src: [V; 2] = std::array::from_fn(|i| {
        if sig.input == TileInput::Scale(i) {
            return blocks[i].clone();
        }
        if let TileInput::Segment(axis, start, _) = sig.input
            && axis == i
        {
            return coords[i].minus(start);
        }
        if gather || matches!(sig.input, TileInput::ScatterSum(_,_,axis) if i == axis) {
            return element[i].clone();
        }
        if vector_axis.is_some_and(|axis| axis != i) {
            return V::from(0usize);
        }
        blocks[axes[i]]
            .times(input_block[i])
            .plus(&lanes[lane_axes[i]])
    });
    let expected = if sig.input == TileInput::Transposed {
        [1, 0]
    } else {
        [0, 1]
    };
    let source_shape = plan.input_shape();
    let source_valid = src[0]
        .index(&source_shape[0].into())
        .and(src[1].index(&source_shape[1].into()));
    // A broadcast reads the vector once per block on the chosen axis.
    // The other axis can be inactive even while the vector load is valid.
    let mut read_domain = domain.clone();
    read_domain.push(source_valid.clone());
    if let TileInput::Segment(axis, start, len) = sig.input {
        let local = &src[axis];
        let selected = valid(&coords)
            .and(V::from(start).le(&coords[axis]))
            .and(coords[axis].lt(start + len));
        prove(
            read,
            "cat_segment_mask",
            &domain,
            source_valid.eqv(&selected),
        );
        prove(
            read,
            "cat_source_coordinate",
            &read_domain,
            local
                .plus(start)
                .eqv(&coords[axis])
                .and(local.index(&len.into())),
        );
    } else if let TileInput::ScatterSum(_, _, axis) = sig.input {
        let n = source_shape[axis];
        let g = &src[axis];
        let id = &element[1 - axis];
        let mut step = domain.clone();
        step.push(g.index(&n.into()));
        prove(
            read,
            "scatter_index_bytes",
            &step,
            g.times(8)
                .between(0, i64::MAX)
                .and(g.times(8).plus(8).le(n * 8)),
        );
        prove(
            read,
            "scatter_slice_mask",
            &step,
            source_valid.eqv(coords[1 - axis].index(&plan.shape[1 - axis].into())),
        );
        prove(
            read,
            "scatter_loop_step",
            &step,
            g.plus(1)
                .between(1, n)
                .and(g.plus(1).le(i32::MAX))
                .and(V::from(n).minus(g.plus(1)).lt(V::from(n).minus(g))),
        );
        prove(
            read,
            "scatter_loop_exit",
            &[g.between(0, n), g.lt(n).not()],
            g.eqv(n),
        );
        prove(
            read,
            "scatter_invalid_ignored",
            &active,
            id.eqv(&coords[axis])
                .implies(id.index(&plan.shape[axis].into())),
        );
    } else if let TileInput::Take(_, _, axes) = sig.input {
        // The vector is addressed by the output coordinate, regardless
        // of the i64 it contains. The data read uses only in-range values.
        for axis in 0..2 {
            if axes & (1 << axis) == 0 {
                prove(
                    read,
                    "gather_identity_axis",
                    &active,
                    coords[axis].index(&source_shape[axis].into()),
                );
                continue;
            }
            let byte = coords[axis].times(8);
            prove(
                read,
                "gather_index_bytes",
                &[coords[axis].index(&plan.shape[axis].into())],
                byte.between(0, i64::MAX)
                    .and(byte.plus(8).le(plan.shape[axis] * 8)),
            );
            let value = &src[axis];
            let bound = source_shape[axis];
            // Unsigned comparison is false for negative i64 values
            // since their bit patterns are at least 2^63. Two shifts of
            // 2^63 keep each literal within the VC archive's i64 range.
            prove(
                read,
                "gather_negative_mask",
                &[value.between(i64::MIN, -1)],
                value.minus(i64::MIN).minus(i64::MIN).lt(bound).not(),
            );
            prove(
                read,
                "gather_positive_mask",
                &[value.between(0, i64::MAX)],
                value.lt(bound).eqv(value.index(&bound.into())),
            );
        }
    } else if gather {
        // verify_tile_index checks the finite map into the input domain.
        // Bound its byte offset for every legal pair of input coordinates,
        // independently of the shape of the launch.
        prove(read, "gather_output_mask", &active, valid(&coords));
    } else if let TileInput::Scale(axis) = sig.input {
        // The group number is the quotient of the logical coordinate
        // by the tile width. A shortened final group still uses one scale.
        let start = src[axis].times(plan.block[axis]);
        prove(
            read,
            "scale_group",
            &active,
            source_valid
                .clone()
                .and(coords[axis].between(&start, start.plus(plan.block[axis] - 1)))
                .and(src[1 - axis].eqv(&coords[1 - axis])),
        );
        prove(
            read,
            "scale_group_mask",
            &domain,
            source_valid.eqv(coords[1 - axis].index(&plan.shape[1 - axis].into())),
        );
    } else if let Some(axis) = vector_axis {
        prove(
            read,
            "broadcast_source",
            &active,
            source_valid
                .clone()
                .and(src[axis].eqv(&coords[axis]))
                .and(src[1 - axis].eqv(0usize)),
        );
        prove(
            read,
            "broadcast_mask",
            &domain,
            source_valid
                .clone()
                .implies(coords[axis].index(&plan.shape[axis].into()))
                .and(
                    coords[axis]
                        .index(&plan.shape[axis].into())
                        .implies(source_valid.clone()),
                ),
        );
    } else {
        prove(
            read,
            "mask_correspondence",
            &domain,
            source_valid
                .implies(valid(&coords))
                .and(valid(&coords).implies(source_valid.clone())),
        );
        prove(
            read,
            "source_coordinate",
            &active,
            src[0]
                .eqv(&coords[expected[0]])
                .and(src[1].eqv(&coords[expected[1]])),
        );
    }
    for (op, index, stride, base, span) in [
        (
            read,
            &src,
            sig.input_stride,
            sig.input_offset,
            bounds.input_elements,
        ),
        (
            write,
            &coords,
            sig.output_stride,
            sig.output_offset,
            bounds.output_elements,
        ),
    ] {
        let start = offset(index, stride, base).times(4);
        prove(
            op,
            "no_oob_bytes",
            if op == read && (vector_axis.is_some() || gather || segment || scatter_sum || scale) {
                &read_domain
            } else {
                &active
            },
            start.between(0, i64::MAX).and(start.plus(4).le(span * 4)),
        );
        if op == read && (segment || gather || scatter_sum) && span == 0 {
            continue;
        }
        prove(
            op,
            "masked_pointer",
            &domain,
            (if op == read && gather {
                valid(&coords)
            } else if op == read {
                source_valid.clone()
            } else {
                valid(index)
            })
            .not()
            .implies(V::from(base).times(4).plus(4).le(span * 4)),
        );
    }
    let dst = |p| offset(p, sig.output_stride, sig.output_offset).times(4);
    let row_start = coords[0]
        .times(sig.output_stride)
        .plus(sig.output_offset)
        .times(4);
    prove(
        write,
        "preserve_row_padding",
        &active,
        dst(&coords).between(&row_start, row_start.plus((sig.cols.saturating_sub(1)) * 4)),
    );
    let ordered = coords[0]
        .lt(&other[0])
        .or(coords[0].eqv(&other[0]).and(coords[1].lt(&other[1])));
    active.extend([valid(&other), ordered]);
    prove(
        write,
        "disjoint_writes",
        &active,
        dst(&coords).plus(4).le(dst(&other)),
    );
    if cfg.vc_report {
        eprintln!(
            "Tile {name} shape={:?} block={:?} grid={:?} input_elements={} output_elements={} read={read} write={write}",
            plan.shape, plan.block, bounds.grid, bounds.input_elements, bounds.output_elements
        );
    }
    let target = if cfg.vc_trace || cfg.vc_output.is_some() || cfg.vc_input.is_some() {
        let ir;
        let (model, text) = if let Some((mlir, _)) = program {
            ("tile-pointwise-v1", mlir)
        } else {
            ir = plan
                .mlir()
                .map_err(|e| Diagnostic::new("TileError", pos, e.to_string()))?;
            ("tile-matrix-v1", ir.as_str())
        };
        let mut signature = json!(sig);
        // Keep the original matrix-v1 archive schema for copy, transpose
        // and graph capture. More general programs carry the full mapping.
        if program.is_none() {
            signature.as_object_mut().unwrap().remove("input");
            signature["transpose"] = json!(sig.input == TileInput::Transposed);
        }
        let mut target = json!({"model":model,"module":owner,"function":name,"position":pos,
            "device":{"ordinal":ordinal,"signature":signature,"grid":bounds.grid,"load_axes":axes,"mlir_digest":digest(text.as_bytes()),"read":read,"write":write},
            "variables":{"blocks":blocks,"lanes":lanes,"element":element,"other":other},
            "goal_operations":operations,"conditions":vc});
        if let Some(n) = control.parameter {
            target["variables"]["limit"] = json!(n);
        }
        if let Some(i) = control.iteration {
            target["variables"]["iteration"] = json!(i);
        }
        if let Some((_, details)) = program {
            target["device"]["program"] = details.clone();
        }
        if let Some((at, node)) = capture {
            target["device"]["capture"] = json!(at);
            target["device"]["node"] = json!(node);
        }
        target
    } else {
        serde_json::Value::Null
    };
    project
        .contracts
        .borrow_mut()
        .check_device(project, name, pos, &vc, target, numeric)
}
