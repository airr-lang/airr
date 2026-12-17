//! Check tile bodies with the ordinary function, type and borrow checker.
//! Keep explicit matrix accesses separate from the pointwise graph.
use super::{
    Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, TensorOp, Ty, Value,
    bind_arguments,
};
use crate::modules::FunctionId;
use crate::parser::Parameter;
use crate::value::{Fold, RustNumber, TensorKind, TensorNode, TensorProgram, TileFn, TileInput};
#[path = "tile_matrix.rs"]
mod matrix;
#[path = "tile_pointwise.rs"]
mod pointwise;
#[path = "tile_product.rs"]
mod product;
#[path = "tile_reduce.rs"]
mod reduction;
#[path = "tile_scan.rs"]
mod scan;
#[path = "tile_vector.rs"]
mod vector;

#[derive(Clone, Copy)]
pub(super) struct Entry {
    width: usize,
    matrix: Option<[usize; 2]>,
    reduction: bool,
    output: usize,
}

impl Compiler<'_, '_> {
    pub(super) fn tile_arithmetic(&self, op: &Operator, args: &[usize]) -> Option<TileFn> {
        self.tile?.matrix?;
        if !args
            .iter()
            .any(|&i| self.steps[i].ty.tensor_parts().is_some())
        {
            return None;
        }
        Some(match op {
            Operator::Add => TileFn::Add,
            Operator::Sub => TileFn::Sub,
            Operator::Mul => TileFn::Mul,
            Operator::Div => TileFn::Div,
            Operator::Neg => TileFn::Neg,
            Operator::Lt => TileFn::Lt,
            Operator::Le => TileFn::Le,
            Operator::Gt => TileFn::Gt,
            Operator::Ge => TileFn::Ge,
            Operator::Eq => TileFn::Eq,
            Operator::Ne => TileFn::Ne,
            Operator::BitAnd => TileFn::And,
            Operator::BitOr => TileFn::Or,
            Operator::Not => TileFn::Not,
            _ => return None,
        })
    }

    fn singleton(&self, id: usize) -> Option<usize> {
        let step = self.original(id);
        if step.ty.array_parts().is_none() && !matches!(step.ty, Ty::Vector(_)) {
            return None;
        }
        match &step.instruction {
            Instruction::Apply(Operator::Construct(_) | Operator::Vector, args)
                if let [value] = args.as_slice() =>
            {
                Some(*value)
            }
            _ => None,
        }
    }

    fn width(&self, id: usize, pos: Position) -> Result<usize, Diagnostic> {
        let error = || {
            Diagnostic::new(
                "TileError",
                pos,
                "tile_shape requires one constant power of two fitting i32",
            )
        };
        let value = self.singleton(id).ok_or_else(error)?;
        let width = match self.original(value).instruction {
            Instruction::Literal(Value::I64(n)) => usize::try_from(n).map_err(|_| error())?,
            Instruction::Literal(Value::Usize(n)) => n,
            _ => return Err(error()),
        };
        if !width.is_power_of_two() || width > i32::MAX as usize {
            return Err(error());
        }
        Ok(width)
    }

    pub(super) fn launch_tile(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("TileError", pos, why);
        if self.tracing_tensor {
            return Err(error("nested launch is not supported"));
        }
        let (&first, rest) = ids
            .split_first()
            .ok_or_else(|| error("launch requires an AirR function"))?;
        let (m, i) = self.tensor_function(first, pos, "TileError")?;
        let f = &self.project.modules[m].file.functions[i];
        if f.is_async
            || f.return_origins.is_reference()
            || f.raises.is_some()
            || f.is_generic()
            || f.parameters.iter().any(|p| p.default.is_some())
        {
            return Err(error(
                "launch requires a synchronous function without defaults or generics",
            ));
        }
        let inputs = if f.tile {
            let Some((out, inputs)) = f.parameters.split_last() else {
                return Err(error("#[tile] requires a final mut output"));
            };
            if !out.mutable
                || inputs
                    .iter()
                    .enumerate()
                    .any(|(i, p)| p.mutable || (!p.reference && i + 1 != inputs.len()))
            {
                return Err(error("#[tile] requires ref inputs and a final mut output"));
            }
            inputs
        } else {
            if f.parameters.iter().any(|p| p.mutable) {
                return Err(error("pointwise launch takes read-only inputs"));
            }
            &f.parameters[..]
        };
        if inputs.is_empty() {
            return Err(error("launch needs at least one input"));
        }
        let mut params: Vec<_> = inputs.iter().map(|p| p.name).collect();
        params.push("tile_shape");
        for name in [
            "device",
            "backend",
            "stream",
            "out_shape",
            "input_shape",
            "out_dtype",
            "groups",
            "group_counts",
            "rng_key",
            "k",
            "input_stride",
            "out_stride",
            "input_offset",
            "out_offset",
            "initial",
        ] {
            if call.arguments.iter().any(|arg| arg.label == Some(name)) {
                params.push(name);
            }
        }
        let bound = bind_arguments(call.name, &params, &call.arguments[1..], rest, pos)?;
        let (args, options) = bound.split_at(inputs.len());
        let mut matrix_options = std::collections::BTreeMap::new();
        let mut ordinal = -1;
        let mut stream = None;
        for (name, &id) in params[inputs.len() + 1..].iter().zip(&options[1..]) {
            if *name == "stream" {
                self.check_stream(id, pos)?;
                stream = Some(id);
                continue;
            }
            if !matches!(*name, "backend" | "device") {
                matrix_options.insert(*name, id);
                continue;
            }
            let Instruction::Literal(Value::String(s)) = &self.original(id).instruction else {
                return Err(error("launch options must be string literals"));
            };
            match (*name, s.as_str()) {
                ("backend", "cutile" | "auto") => (),
                ("device", device) => {
                    ordinal = device
                        .strip_prefix("cuda:")
                        .and_then(|n| n.parse::<i32>().ok())
                        .filter(|&n| n >= 0 && format!("cuda:{n}") == device)
                        .ok_or_else(|| error("launch requires device cuda:N"))?;
                }
                _ => return Err(error("launch requires backend cutile")),
            }
        }
        let rng_key = matrix_options.remove("rng_key");
        if rng_key.is_some_and(|id| self.steps[id].ty != Ty::I64) {
            return Err(error("rng_key requires an i64"));
        }
        let ty = TensorKind::Value
            .ty(Ty::RustNumber(RustNumber::F32))
            .map_err(|e| Diagnostic::new("TypeError", pos, e))?;
        let reduction = matrix_options
            .get("out_shape")
            .is_some_and(|&id| self.singleton(id).is_some());
        let index_output = f.tile
            && args.len() == 1
            && matrix_options.len() == 1 + usize::from(reduction)
            && self.singleton(options[0]).is_some()
            && matrix_options
                .get("out_dtype")
                .is_some_and(|&id| self.tensor_dtype(id, pos).ok() == Some(Ty::I64));
        if index_output {
            matrix_options.remove("out_dtype");
        }
        if reduction
            && (!f.tile
                || args.len() != 1
                || matrix_options
                    .keys()
                    .any(|k| !matches!(*k, "out_shape" | "input_shape")))
        {
            return Err(error(
                "Tile reduction requires a single matrix and a vector output",
            ));
        }
        if !reduction && matrix_options.contains_key("input_shape") {
            return Err(error("input_shape requires a reduction"));
        }
        let config =
            if !reduction && (self.tile_pair(options[0]).is_some() || !matrix_options.is_empty()) {
                Some(
                    self.tile_dimensions(options[0])
                        .ok_or_else(|| error("expected two constant tile dimensions"))?,
                )
            } else {
                None
            };
        // A final by-value i64 is passed through to the kernel. It is
        // never a tensor view and never participates in layout inference.
        let (args, limit) = if f.tile && inputs.last().is_some_and(|p| !p.reference) {
            let (&n, buffers) = args.split_last().unwrap();
            if config.is_none() || buffers.is_empty() || self.steps[n].ty != Ty::I64 {
                return Err(error(
                    "#[tile] requires ref inputs, optionally followed by one i64 parameter",
                ));
            }
            (buffers, Some(n))
        } else {
            (args, None)
        };
        let product_candidate = f.tile && limit.is_none() && args.len() == 3 && config.is_some();
        let invalid_input = || {
            args.iter().any(|&id| {
                let t = &self.steps[id].ty;
                t != &ty
                    && !(f.tile
                        && (config.is_some() || reduction || index_output)
                        && t.tensor_parts() == Some((TensorKind::Value, &Ty::I64)))
            })
        };
        if !product_candidate && invalid_input() {
            return Err(error("launch requires Tensor<f32> inputs"));
        }
        let width = match config {
            Some([_, width]) => width,
            None => self.width(options[0], pos)?,
        };
        let mut checker = Compiler::new(self.project);
        checker.tracing_tensor = true;
        checker.tile = f.tile.then_some(Entry {
            width,
            matrix: config,
            reduction,
            output: args.len() + usize::from(limit.is_some()),
        });
        let mut types = args
            .iter()
            .map(|&id| self.steps[id].ty.clone())
            .collect::<Vec<_>>();
        if limit.is_some() {
            types.push(Ty::I64);
        }
        if index_output {
            types.push(
                TensorKind::Value
                    .ty(Ty::I64)
                    .map_err(|e| Diagnostic::new("TypeError", pos, e))?,
            );
        } else if f.tile {
            types.push(ty.clone());
        }
        let (body, _) = checker.check_function_body(FunctionId::Free(m, i), &types, false)?;
        let uses = |test: fn(&TensorOp) -> bool| {
            body.steps.iter().any(|s| {
                matches!(&s.instruction, Instruction::Apply(Operator::Tensor(op), _) if test(op))
            })
        };
        let random = uses(|op| {
            matches!(
                op,
                TensorOp::TileMath(TileFn::Keep(_)) | TensorOp::TileDropout(_)
            )
        });
        if !uses(|op| {
            matches!(
                op,
                TensorOp::TileTake(_)
                    | TensorOp::TileScatterSum(_)
                    | TensorOp::TileHistogram
                    | TensorOp::TileLastIndex
            )
        }) && args
            .iter()
            .any(|&id| self.steps[id].ty.tensor_parts() == Some((TensorKind::Value, &Ty::I64)))
        {
            return Err(error(
                "i64 inputs require tile.gather, tile.scatter_sum, tile.histogram or tile.last_index",
            ));
        }
        if random != rng_key.is_some() {
            return Err(error(
                "provide rng_key exactly when using tile.keep or tile.dropout",
            ));
        }
        if random && uses(|op| matches!(op, TensorOp::TileProduct(..))) {
            return Err(error(
                "random masks require a separate Tile launch after a product",
            ));
        }
        let control = body.blocks.len() != 1;
        if control
            && (!f.tile
                || config.is_none()
                || reduction
                || uses(|op| matches!(op, TensorOp::TileProduct(..))))
        {
            return Err(error(
                "Tile control flow requires a two-dimensional block expression",
            ));
        }
        if let Some(block) = config
            && product_candidate
            && uses(|op| matches!(op, TensorOp::TileProduct(..)))
        {
            let (sig, table) = self.product_signature(args, block, &matrix_options, &body, pos)?;
            let op = if table.is_some() {
                let op = if matrix_options.contains_key("group_counts") {
                    TensorOp::LaunchCountedProduct(sig, ordinal)
                } else {
                    TensorOp::LaunchGroupedProduct(sig, ordinal)
                };
                product::verify_runtime(self.project, &body, m, f.name, pos, &op)?;
                op
            } else {
                product::verify(self.project, &body, m, f.name, pos, &sig, ordinal)?;
                TensorOp::LaunchProduct(sig, ordinal)
            };
            return self.push(
                module,
                Instruction::Apply(
                    Operator::Tensor(op),
                    args.iter().copied().chain(table).chain(stream).collect(),
                ),
                pos,
            );
        }
        if matrix_options.contains_key("group_counts") {
            return Err(error("group_counts requires a matrix product"));
        }
        if matrix_options.contains_key("groups") {
            return Err(error("groups requires a matrix product"));
        }
        if matrix_options.contains_key("k") || matrix_options.contains_key("out_dtype") {
            return Err(error("k and out_dtype require a matrix product"));
        }
        if product_candidate && invalid_input() {
            return Err(error("launch requires Tensor<f32> inputs"));
        }
        let result = body.outputs[0];
        if body.steps[result].ty != if f.tile { Ty::Null } else { ty } {
            return Err(error("expected one store or a pointwise Tensor result"));
        }
        let launch = pointwise::Launch {
            owner: m,
            name: f.name,
            pos,
            explicit: f.tile,
            rng_key,
            limit,
            ordinal,
        };
        let mut bin_arg = None;
        let vector =
            if reduction && (index_output || uses(|op| matches!(op, TensorOp::TileHistogram))) {
                use airr_host_std::tensor::TileVector;
                if matrix_options.len() != 1 {
                    return Err(error("tile.histogram expects only out_shape = [bins]"));
                }
                let id = self.singleton(matrix_options["out_shape"]).unwrap();
                let bins = if let Some(value) = self.tile_size(id) {
                    i64::try_from(value).map_err(|_| error("Tile vector bin count exceeds i64"))?
                } else if matches!(
                    self.original(id).instruction,
                    Instruction::Literal(Value::I64(_))
                ) {
                    return Err(error("Tile vector bin count must be nonnegative"));
                } else if self.steps[id].ty == Ty::I64 {
                    bin_arg = Some(id);
                    0 // This plan validates the width. Binding checks the actual output size.
                } else {
                    return Err(error("Tile vector bin count must be an i64"));
                };
                Some(if index_output {
                    TileVector::LastIndex { bins, width }
                } else {
                    TileVector::Histogram { bins, width }
                })
            } else if index_output {
                Some(airr_host_std::tensor::TileVector::Indices { width })
            } else {
                None
            };
        if let Some(plan) = vector {
            let op = self.vector_launch(&body, args[0], plan, bin_arg, launch)?;
            return self.push(
                module,
                Instruction::Apply(
                    Operator::Tensor(op),
                    args.iter().copied().chain(bin_arg).chain(stream).collect(),
                ),
                pos,
            );
        }
        if reduction {
            let (op, mut operands) =
                self.reduction_launch(&body, args[0], &matrix_options, width, pos, ordinal)?;
            if let TensorOp::LaunchReduction(sig, _) = op {
                reduction::verify(self.project, &body, m, f.name, pos, sig, ordinal)?;
            } else {
                reduction::verify_bound(self.project, &body, m, f.name, pos, &op, &operands)?;
            }
            operands.extend(stream);
            return self.push(
                module,
                Instruction::Apply(Operator::Tensor(op), operands),
                pos,
            );
        }
        if let Some(block) = config {
            if f.tile && scan::direct(&body) {
                if args.len() != 1 || limit.is_some() || !matrix_options.is_empty() || control {
                    return Err(error(
                        "whole-axis Tile scan requires one input and infers its output shape",
                    ));
                }
                let op = self.scan_launch(&body, args[0], block, launch)?;
                return self.push(
                    module,
                    Instruction::Apply(
                        Operator::Tensor(op),
                        args.iter().copied().chain(stream).collect(),
                    ),
                    pos,
                );
            }
            if control
                || limit.is_some()
                || (matrix_options.is_empty() && self.static_tile_shape(args[0]).is_none())
                || !f.tile
                || args.len() != 1
                || uses(|op| {
                    matches!(
                        op,
                        TensorOp::Add
                            | TensorOp::Multiply
                            | TensorOp::TileMath(_)
                            | TensorOp::TileLoadFill(..)
                            | TensorOp::TileGather(_)
                            | TensorOp::TileTake(_)
                            | TensorOp::TileScatterSum(_)
                            | TensorOp::TileBroadcast(_)
                            | TensorOp::TileBlockScale(_)
                            | TensorOp::TileDropout(_)
                            | TensorOp::TileScatter(_)
                    )
                })
            {
                let (op, mut buffers) =
                    self.pointwise_tiles(&body, args, block, &matrix_options, launch)?;
                buffers.extend(stream);
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(op), buffers),
                    pos,
                );
            }
            let transpose = body.steps.iter().any(|s| {
                matches!(
                    s.instruction,
                    Instruction::Apply(Operator::Tensor(TensorOp::TilePermute), _)
                )
            });
            let input = if transpose {
                TileInput::Transposed
            } else {
                TileInput::Matrix
            };
            let sig = self.matrix_config(args[0], block, &matrix_options, input, None, pos)?;
            let mut buffers = vec![args[0]];
            if let Some(&initial) = matrix_options.get("initial") {
                buffers.push(initial);
            }
            let capture = if let super::simt::Context::Capture {
                at,
                ordinal: device,
                node,
            } = &mut self.simt
            {
                if ordinal != -1 && ordinal != *device {
                    return Err(error(
                        "gpu.capture and Tile launch must use the same device",
                    ));
                }
                let index = *node;
                *node += 1;
                ordinal = *device;
                Some((*at, index))
            } else {
                None
            };
            let types = buffers
                .iter()
                .map(|&id| self.steps[id].ty.clone())
                .collect::<Vec<_>>();
            let op =
                crate::dialect::tile::checked(TensorOp::LaunchMatrix(sig, ordinal), &types, pos)?;
            matrix::verify(self.project, &body, m, f.name, pos, sig, (ordinal, capture))?;
            buffers.extend(stream);
            return self.push(
                module,
                Instruction::Apply(Operator::Tensor(op), buffers),
                pos,
            );
        }
        // Tile values are SSA numbers in the same graph as ordinary operators.
        // Raw tensor handles cannot participate in tile arithmetic.
        let mut graph = TensorProgram::default();
        let mut values = vec![None; body.steps.len()];
        let mut stored = None;
        for (index, step) in body.steps.iter().enumerate() {
            let fail = |why| Diagnostic::new("TileError", step.pos, why).in_file(&step.source);
            let value =
                |id: usize| values[id].ok_or_else(|| fail("arithmetic requires tile.load values"));
            values[index] = match &step.instruction {
                Instruction::BlockArgument(i) => (!f.tile).then_some(*i),
                Instruction::Alias(i) => values[*i],
                Instruction::Apply(Operator::Tensor(TensorOp::TileLoad), ids) => {
                    let mut source = ids[0];
                    while let Instruction::Alias(i) = body.steps[source].instruction {
                        source = i;
                    }
                    let Instruction::BlockArgument(i) = body.steps[source].instruction else {
                        return Err(fail("tile.load requires an input"));
                    };
                    Some(i)
                }
                Instruction::Apply(Operator::Tensor(TensorOp::TileStore), ids) => {
                    if stored.replace(value(ids[1])?).is_some() {
                        return Err(fail("a tile entry must store exactly once"));
                    }
                    None
                }
                Instruction::Apply(Operator::Tensor(TensorOp::Add), ids) => {
                    let id = args.len() + graph.nodes.len();
                    graph.nodes.push(TensorNode {
                        op: TensorOp::Add,
                        inputs: vec![value(ids[0])?, value(ids[1])?],
                        location: format!("{}:{}:{}", step.source, step.pos.line, step.pos.column),
                    });
                    Some(id)
                }
                Instruction::Literal(Value::I64(_) | Value::Null)
                | Instruction::Apply(
                    Operator::Construct(_) | Operator::Vector | Operator::Tensor(TensorOp::TileId),
                    _,
                ) if f.tile => None,
                _ => {
                    return Err(fail(
                        "only pointwise f32 addition and tile memory operations are supported",
                    ));
                }
            };
        }
        graph.output = if f.tile { stored } else { values[result] }
            .ok_or_else(|| error("expected one tile.store or a returned pointwise result"))?;
        self.push(
            module,
            Instruction::Apply(
                Operator::Tensor(TensorOp::Launch(graph, width, ordinal)),
                args.iter().copied().chain(stream).collect(),
            ),
            pos,
        )
    }

    pub(super) fn tile_instruction(
        &mut self,
        module: usize,
        call: Call<'_>,
        op: &TensorOp,
        ids: Vec<usize>,
        names: &Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("TileError", pos, why);
        let entry = self
            .tile
            .ok_or_else(|| error("tile operations require a #[tile] launch"))?;
        if !call.types.is_empty() {
            return Err(error("tile operations do not take type arguments"));
        }
        let bind = |params: &[&str]| bind_arguments(call.name, params, call.arguments, &ids, pos);
        let slot = |id| match self.original(id).instruction {
            Instruction::BlockArgument(i)
                if self.original(id).block == 0
                    && self.original(id).ty.tensor_parts().is_some() =>
            {
                Some(i)
            }
            _ => None,
        };
        let zero = |id| {
            matches!(
                self.original(id).instruction,
                Instruction::Literal(Value::I64(0))
            )
        };
        let ids = match op {
            TensorOp::TileIndices => {
                call.check_read_arguments()?;
                let inputs = bind(&["x"])?;
                if entry.matrix.is_some()
                    || entry.reduction
                    || slot(inputs[0]) != Some(0)
                    || self.steps[inputs[0]].ty.tensor_parts()
                        != Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32)))
                {
                    return Err(error(
                        "tile.indices requires one ref f32 vector and out_dtype = i64",
                    ));
                }
                inputs
            }
            TensorOp::TileLastIndex | TensorOp::TileHistogram => {
                call.check_read_arguments()?;
                let inputs = bind(&["ids"])?;
                if !entry.reduction
                    || slot(inputs[0]) != Some(0)
                    || self.steps[inputs[0]].ty.tensor_parts()
                        != Some((TensorKind::Value, &Ty::I64))
                {
                    return Err(error(if matches!(op, TensorOp::TileLastIndex) {
                        "tile.last_index requires one ref i64 vector, out_shape = [bins] and out_dtype = i64"
                    } else {
                        "tile.histogram requires one ref i64 vector and out_shape = [bins]"
                    }));
                }
                inputs
            }
            TensorOp::TileDropout(_) => {
                call.check_read_arguments()?;
                if entry.matrix.is_none() {
                    return Err(error("tile.dropout requires a two-dimensional tile_shape"));
                }
                let args = bind(&["x", "p"])?;
                let invalid = || error("tile.dropout p must be a constant in [0,1]");
                let p = match self.original(args[1]).instruction {
                    Instruction::Literal(Value::F64(bits)) => f64::from_bits(bits),
                    Instruction::Literal(Value::I64(p)) => p as f64,
                    _ => return Err(invalid()),
                };
                if !(0.0..=1.0).contains(&p) {
                    return Err(invalid());
                }
                let threshold = ((1. - p) * 4294967296.).round_ties_even() as usize;
                return self.push(
                    module,
                    Instruction::Apply(
                        Operator::Tensor(TensorOp::TileDropout(threshold)),
                        vec![args[0]],
                    ),
                    pos,
                );
            }
            TensorOp::TileBroadcast(_) | TensorOp::TileBlockScale(_) => {
                call.check_read_arguments()?;
                let bound = bind(&["x", "axis"])?;
                let scale = matches!(op, TensorOp::TileBlockScale(_));
                if entry.matrix.is_none() || !slot(bound[0]).is_some_and(|i| i < entry.output) {
                    if scale {
                        return Err(error(
                            "tile.block_scale requires a scale table input and a matrix tile_shape",
                        ));
                    }
                    return Err(error(
                        "tile.broadcast requires a vector input and a matrix tile_shape",
                    ));
                }
                let axis = self.tile_size(bound[1]).filter(|&v| v < 2).ok_or_else(|| {
                    error(if scale {
                        "tile.block_scale requires axis 0 or 1"
                    } else {
                        "tile.broadcast requires axis 0 or 1"
                    })
                })?;
                let op = if scale {
                    TensorOp::TileBlockScale(axis)
                } else {
                    TensorOp::TileBroadcast(axis)
                };
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(op), vec![bound[0]]),
                    pos,
                );
            }
            TensorOp::TileGather(_) | TensorOp::TileScatter(_) | TensorOp::TileScatterSum(_) => {
                if entry.matrix.is_none() {
                    return Err(error("Tile indexing requires a two-dimensional tile_shape"));
                }
                let store = matches!(op, TensorOp::TileScatter(_));
                let mut labels = if store {
                    vec!["out", "value"]
                } else {
                    vec!["x"]
                };
                let start = labels.len();
                for label in ["rows", "cols"] {
                    if call.arguments.iter().any(|a| a.label == Some(label)) {
                        labels.push(label);
                    }
                }
                if labels.len() == start {
                    return Err(error("expected named rows or cols for Tile indexing"));
                }
                let bound = bind(&labels)?;
                if matches!(op, TensorOp::TileScatterSum(_)) {
                    call.check_read_arguments()?;
                    if labels.len() != 2
                        || !bound
                            .iter()
                            .all(|&id| slot(id).is_some_and(|i| i < entry.output))
                        || self.steps[bound[1]].ty.tensor_parts()
                            != Some((TensorKind::Value, &Ty::I64))
                    {
                        return Err(error(
                            "tile.scatter_sum requires one ref i64 vector as rows or cols",
                        ));
                    }
                    let axis = usize::from(labels[1] == "cols");
                    return self.push(
                        module,
                        Instruction::Apply(Operator::Tensor(TensorOp::TileScatterSum(axis)), bound),
                        pos,
                    );
                }
                if bound[start..]
                    .iter()
                    .any(|&id| self.steps[id].ty.tensor_parts().is_some())
                {
                    call.check_read_arguments()?;
                    if store {
                        return Err(error("tile.scatter requires a static permutation"));
                    }
                    if !bound
                        .iter()
                        .all(|&id| slot(id).is_some_and(|i| i < entry.output))
                        || !bound[start..].iter().all(|&id| {
                            self.steps[id].ty.tensor_parts() == Some((TensorKind::Value, &Ty::I64))
                        })
                    {
                        return Err(error(
                            "tile.gather requires ref i64 index tensors on all indexed axes",
                        ));
                    }
                    let axes = usize::from(labels.contains(&"rows"))
                        | (usize::from(labels.contains(&"cols")) << 1);
                    return self.push(
                        module,
                        Instruction::Apply(Operator::Tensor(TensorOp::TileTake(axes)), bound),
                        pos,
                    );
                }
                let mut tables = crate::value::TileIndices::default();
                for (&label, &id) in labels[start..].iter().zip(&bound[start..]) {
                    let fail = || {
                        error(
                            "Tile indices require a nonempty array of nonnegative integer constants",
                        )
                    };
                    let s = self.original(id);
                    if s.ty.array_parts().is_none() && !matches!(s.ty, Ty::Vector(_)) {
                        return Err(fail());
                    }
                    let Instruction::Apply(Operator::Construct(_) | Operator::Vector, items) =
                        &s.instruction
                    else {
                        return Err(fail());
                    };
                    if items.is_empty() {
                        return Err(fail());
                    }
                    let values = items
                        .iter()
                        .map(|&v| self.tile_size(v).ok_or_else(fail))
                        .collect::<Result<Vec<_>, _>>()?;
                    if label == "rows" {
                        tables.rows = values;
                    } else {
                        tables.cols = values;
                    }
                }
                let op = if store {
                    if slot(bound[0]) != Some(entry.output) {
                        return Err(error("tile.scatter requires the mut output"));
                    }
                    let params = labels
                        .iter()
                        .map(|&name| Parameter {
                            name,
                            mutable: name == "out",
                            reference: false,
                            ty: None,
                            default: None,
                        })
                        .collect::<Vec<_>>();
                    self.mutable_arguments(module, call, &labels, &params, &bound, names)?;
                    TensorOp::TileScatter(tables)
                } else {
                    call.check_read_arguments()?;
                    if !slot(bound[0]).is_some_and(|i| i < entry.output) {
                        return Err(error("tile.gather requires a ref input"));
                    }
                    TensorOp::TileGather(tables)
                };
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(op), bound[..start].to_vec()),
                    pos,
                );
            }
            TensorOp::TileMath(kind) => {
                call.check_read_arguments()?;
                if entry.matrix.is_none() {
                    return Err(error("tile math requires a two-dimensional tile_shape"));
                }
                let layout = match kind {
                    TileFn::Extract(..) => {
                        let args = bind(&["x", "index", "shape"])?;
                        let [i, j] = self.tile_dimensions(args[1]).ok_or_else(|| {
                            error("tile.extract requires two constant nonnegative indices")
                        })?;
                        let [h, w] = self
                            .tile_dimensions(args[2])
                            .ok_or_else(|| error("tile.extract requires a constant shape"))?;
                        Some((TileFn::Extract(i, j, h, w), vec![args[0]]))
                    }
                    TileFn::Coord(_) => {
                        let args = bind(&["x", "axis"])?;
                        let axis = self
                            .tile_size(args[1])
                            .filter(|&n| n < 2)
                            .ok_or_else(|| error("tile.coord requires axis 0 or 1"))?;
                        Some((TileFn::Coord(axis), vec![args[0]]))
                    }
                    TileFn::Keep(_) => {
                        let args = bind(&["x", "threshold"])?;
                        let n = self
                            .tile_size(args[1])
                            .filter(|&n| n <= 1 << 32)
                            .ok_or_else(|| {
                                error("tile.keep threshold must be a constant in [0,2^32]")
                            })?;
                        Some((TileFn::Keep(n), vec![args[0]]))
                    }
                    TileFn::Scan(..) => {
                        let args = if call.arguments.len() == 2 {
                            bind(&["x", "axis"])?
                        } else {
                            bind(&["x", "axis", "reverse"])?
                        };
                        let axis = self
                            .tile_size(args[1])
                            .filter(|&n| n < 2)
                            .ok_or_else(|| error("tile.cumsum requires axis 0 or 1"))?;
                        let reverse = match args.get(2).map(|&id| &self.original(id).instruction) {
                            None => false,
                            Some(Instruction::Literal(Value::Bool(v))) => *v,
                            _ => {
                                return Err(error(
                                    "tile.cumsum reverse must be a boolean constant",
                                ));
                            }
                        };
                        Some((TileFn::Scan(axis, reverse), vec![args[0]]))
                    }
                    TileFn::Cat(_) => {
                        let args = bind(&["x", "y", "axis"])?;
                        let axis = self
                            .tile_size(args[2])
                            .filter(|&n| n < 2)
                            .ok_or_else(|| error("tile.cat requires axis 0 or 1"))?;
                        Some((TileFn::Cat(axis), args[..2].to_vec()))
                    }
                    TileFn::Reshape(..) => {
                        let args = bind(&["x", "shape"])?;
                        let [h, w] = self
                            .tile_dimensions(args[1])
                            .ok_or_else(|| error("tile.reshape requires a constant shape"))?;
                        Some((TileFn::Reshape(h, w), vec![args[0]]))
                    }
                    _ => None,
                };
                if let Some((op, operands)) = layout {
                    return self.push(
                        module,
                        Instruction::Apply(Operator::Tensor(TensorOp::TileMath(op)), operands),
                        pos,
                    );
                }
                match kind {
                    TileFn::Where => bind(&["condition", "x", "y"])?,
                    TileFn::Min | TileFn::Max | TileFn::And | TileFn::Or => bind(&["x", "y"])?,
                    _ => bind(&["x"])?,
                }
            }
            TensorOp::TileId => {
                call.check_read_arguments()?;
                let axis = bind(&["axis"])?[0];
                if entry.matrix.is_some() {
                    if !matches!(
                        self.original(axis).instruction,
                        Instruction::Literal(Value::I64(0 | 1))
                    ) {
                        return Err(error("matrix tile.id requires axis 0 or 1"));
                    }
                    vec![axis]
                } else if !zero(axis) {
                    return Err(error("tile.id requires axis 0"));
                } else {
                    vec![]
                }
            }
            TensorOp::TileProduct(mma, _) => {
                call.check_read_arguments()?;
                if entry.matrix.is_none() || entry.output != 3 {
                    return Err(error("Tile product expects A, B and f32 bias"));
                }
                let direct = call.arguments.iter().any(|a| a.label == Some("block"));
                let args = bind(if direct {
                    &["a", "b", "bias", "block"]
                } else {
                    &["a", "b", "bias"]
                })?;
                let chunk = if direct {
                    self.tile_size(args[3])
                        .filter(|n| n.is_power_of_two())
                        .ok_or_else(|| error("K block needs a power of two"))?
                } else {
                    0
                };
                return self.push(
                    module,
                    Instruction::Apply(
                        Operator::Tensor(TensorOp::TileProduct(*mma, chunk)),
                        args[..3].to_vec(),
                    ),
                    pos,
                );
            }
            TensorOp::TileReduce(kind, _, _) => {
                call.check_read_arguments()?;
                if entry.matrix.is_some() {
                    let args = bind(&["x", "axis", "keepdims"])?;
                    if !matches!(
                        self.original(args[2]).instruction,
                        Instruction::Literal(Value::Bool(true))
                    ) {
                        return Err(error("block reduction requires keepdims = true"));
                    }
                    let axis = self
                        .tile_size(args[1])
                        .filter(|&n| n < 2)
                        .ok_or_else(|| error("tile reduction axis must be 0 or 1"))?;
                    let op = match kind {
                        Fold::Sum => TileFn::Sum(axis),
                        Fold::Mean => TileFn::Mean(axis),
                        Fold::Max => TileFn::Maximum(axis),
                    };
                    return self.push(
                        module,
                        Instruction::Apply(Operator::Tensor(TensorOp::TileMath(op)), vec![args[0]]),
                        pos,
                    );
                }
                if !entry.reduction {
                    return Err(error("tile reduction requires out_shape = [length]"));
                }
                let direct = call.arguments.iter().any(|a| a.label == Some("block"));
                let args = bind(if direct {
                    &["x", "axis", "block"]
                } else {
                    &["x", "axis"]
                })?;
                let axis = self
                    .tile_size(args[1])
                    .filter(|&n| n < 2)
                    .ok_or_else(|| error("tile reduction axis must be 0 or 1"))?;
                let chunk = if direct {
                    self.tile_size(args[2])
                        .filter(|n| n.is_power_of_two())
                        .ok_or_else(|| error("reduction block requires a power of two"))?
                } else {
                    0
                };
                return self.push(
                    module,
                    Instruction::Apply(
                        Operator::Tensor(TensorOp::TileReduce(*kind, axis, chunk)),
                        vec![args[0]],
                    ),
                    pos,
                );
            }
            TensorOp::TilePermute => {
                call.check_read_arguments()?;
                let args = bind(&["x", "axes"])?;
                if entry.matrix.is_none() || self.tile_dimensions(args[1]) != Some([1, 0]) {
                    return Err(error("tile.permute requires matrix axes = [1, 0]"));
                }
                vec![args[0]]
            }
            TensorOp::TileLoad => {
                call.check_read_arguments()?;
                let indexed = call.arguments.iter().any(|a| a.label == Some("index"));
                let mut params = if indexed {
                    vec!["x", "index", "shape"]
                } else {
                    vec!["x", "like"]
                };
                let padding = call.arguments.iter().any(|a| a.label == Some("padding"));
                if padding {
                    params.push("padding");
                }
                let bound = bind(&params)?;
                let fill = if padding && !zero(*bound.last().unwrap()) {
                    if entry.matrix.is_none() {
                        return Err(error("tile.load currently requires zero padding"));
                    }
                    Some(
                        pointwise::constant(&self.steps, *bound.last().unwrap())
                            .ok_or_else(|| error("expected constant f32 padding"))?,
                    )
                } else {
                    None
                };
                if !slot(bound[0]).is_some_and(|i| i < entry.output) {
                    return Err(error("tile.load requires a ref input"));
                }
                let mut operands = vec![bound[0]];
                if indexed && (entry.matrix.is_some() || entry.reduction) {
                    let axes = self
                        .tile_pair(bound[1])
                        .ok_or_else(|| error("expected two block coordinates"))?;
                    let [h, w] = self
                        .tile_dimensions(bound[2])
                        .ok_or_else(|| error("expected constant matrix load shape"))?;
                    operands.extend(axes);
                    return self.push(
                        module,
                        Instruction::Apply(
                            Operator::Tensor(fill.map_or(TensorOp::TileLoadMatrix(h, w), |bits| {
                                TensorOp::TileLoadFill(h, w, bits)
                            })),
                            operands,
                        ),
                        pos,
                    );
                } else if indexed {
                    if self.width(bound[2], pos)? != entry.width
                        || !self.singleton(bound[1]).is_some_and(|id| {
                            matches!(
                                self.original(id).instruction,
                                Instruction::Apply(Operator::Tensor(TensorOp::TileId), _)
                            )
                        })
                    {
                        return Err(error(
                            "tile.load requires index = [tile.id(0)] and shape = tile_shape",
                        ));
                    }
                } else if slot(bound[1]) != Some(entry.output) {
                    return Err(error("like must refer to the output"));
                }
                if let Some(bits) = fill {
                    let [h, w] = entry.matrix.unwrap();
                    return self.push(
                        module,
                        Instruction::Apply(
                            Operator::Tensor(TensorOp::TileLoadFill(h, w, bits)),
                            operands,
                        ),
                        pos,
                    );
                }
                operands
            }
            TensorOp::TileStore => {
                let labels = ["out", "value"];
                let bound = bind(&labels)?;
                let params = labels.map(|name| Parameter {
                    name,
                    mutable: name == "out",
                    reference: false,
                    ty: None,
                    default: None,
                });
                if slot(bound[0]) != Some(entry.output) {
                    return Err(error("tile.store requires the mut output"));
                }
                self.mutable_arguments(module, call, &labels, &params, &bound, names)?;
                bound
            }
            _ => unreachable!(),
        };
        self.push(
            module,
            Instruction::Apply(Operator::Tensor(op.clone()), ids),
            pos,
        )
    }
}
