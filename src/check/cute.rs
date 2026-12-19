//! Recover the layout graph from checked IR. Only a complete, single-effect
//! graph can become a CuTe plan. All spans are in elements, including holes.
use super::*;
use crate::{
    gpu::cute::{self, CopyPlan, Plan},
    parser::Access,
    value::{CuteSignature, RustNumber, TensorKind},
};
use airr_native::host_std::tensor::{Access as StorageAccess, Layout, ThreadLayout};

mod reduction;

impl Compiler<'_, '_> {
    pub(super) fn cute_intrinsic(
        &mut self,
        module: usize,
        call: Call<'_>,
        op: &TensorOp,
        ids: &[usize],
    ) -> Result<usize, Diagnostic> {
        if self.simt == simt::Context::Declaration {
            self.simt = simt::Context::Device;
        }
        let (op, labels): (_, &[_]) = match op {
            TensorOp::View => (TensorOp::ViewWrite, &["x", "layout"]),
            TensorOp::ViewTile => (TensorOp::TileWrite, &["x", "index", "shape"]),
            TensorOp::TiledCopy => (TensorOp::TiledCopy, &["tv"]),
            TensorOp::MmaAtom => (TensorOp::MmaAtom, &["shape", "input", "accum"]),
            TensorOp::TiledMma => (TensorOp::TiledMma, &["atom"]),
            _ => unreachable!(),
        };
        let args = bind_arguments(call.name, labels, call.arguments, call.arguments, call.pos)?;
        if !self.simt.device()
            || !call.types.is_empty()
            || args.iter().enumerate().any(|(i, a)| {
                (a.access == Access::Mut)
                    != (i == 0 && matches!(op, TensorOp::ViewWrite | TensorOp::TileWrite))
            })
        {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                "CuTe requires gpu.launch and mut only on the destination",
            ));
        }
        let mut ids = bind_arguments(call.name, labels, call.arguments, ids, call.pos)?;
        if op == TensorOp::MmaAtom {
            if self.tensor_dtype(ids[1], call.pos)?.float16() != Some("f16")
                || self.tensor_dtype(ids[2], call.pos)? != Ty::RustNumber(RustNumber::F32)
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    call.pos,
                    "CuTe Warp MMA requires FP16 input and f32 accumulation",
                ));
            }
            ids.truncate(1);
        }
        self.push(
            module,
            Instruction::Apply(Operator::Tensor(op), ids),
            call.pos,
        )
    }

    pub(super) fn cute_method(
        &mut self,
        module: usize,
        receiver: usize,
        call: Call<'_>,
        mut ids: Vec<usize>,
    ) -> Result<usize, Diagnostic> {
        let error = |why| Diagnostic::new("TypeError", call.pos, why);
        let (op, access): (_, &[_]) = match (self.steps[receiver].ty.cute_kind(), call.name) {
            (Some("TiledCopy"), "get_slice") => (TensorOp::CopyLane, &[Access::Read]),
            (Some("CopyLane"), "partition_src") => (TensorOp::PartitionSrc, &[Access::Read]),
            (Some("CopyLane"), "partition_dst") => (TensorOp::PartitionDst, &[Access::Mut]),
            (Some("CopyLane"), "copy") => (TensorOp::FragmentCopy, &[Access::Read, Access::Mut]),
            (Some("TiledMma"), "get_slice") => (TensorOp::MmaLane, &[Access::Read]),
            (Some("MmaLane"), "partition_a") => (TensorOp::PartitionA, &[Access::Read]),
            (Some("MmaLane"), "partition_b") => (TensorOp::PartitionB, &[Access::Read]),
            (Some("MmaLane"), "partition_c") => (TensorOp::PartitionC, &[Access::Mut]),
            (Some("MmaLane"), "mma") => (
                TensorOp::FragmentMma,
                &[Access::Read, Access::Read, Access::Mut],
            ),
            _ => return Err(error("unknown CuTe method")),
        };
        if !call.types.is_empty()
            || call.arguments.iter().any(|a| a.label.is_some())
            || call
                .arguments
                .iter()
                .map(|a| a.access)
                .ne(access.iter().copied())
        {
            return Err(error(
                "CuTe methods require positional operands and mut on the destination",
            ));
        }
        ids.insert(0, receiver);
        self.push(
            module,
            Instruction::Apply(Operator::Tensor(op), ids),
            call.pos,
        )
    }

    pub(super) fn cute_signature(
        &self,
        id: FunctionId,
        bound: &[usize],
        pos: Position,
        ordinal: i32,
    ) -> Result<CuteSignature, Diagnostic> {
        let error = |why| Diagnostic::new("BackendError", pos, why);
        let [params @ .., grid, block] = bound else {
            unreachable!()
        };
        let dims = |id| {
            self.tile_dimensions(id)
                .or_else(|| self.tile_size(id).map(|n| [n, 1]))
        };
        let grid = dims(*grid).ok_or_else(|| error("CuTe requires constant grid_dim"))?;
        let block = dims(*block).ok_or_else(|| error("CuTe requires constant block_dim"))?;
        let types: Vec<_> = params.iter().map(|&id| self.steps[id].ty.clone()).collect();
        let mma = types.len() == 3;
        if mma {
            if !types[..2].iter().all(|t| matches!(t.tensor_parts(), Some((TensorKind::Value, el)) if el.float16() == Some("f16")))
                || !matches!(types[2].tensor_parts(), Some((TensorKind::Value, Ty::RustNumber(RustNumber::F32)))) {
                return Err(error("CuTe Warp MMA requires two FP16 tensors and a mutable f32 accumulator"));
            }
            if block != [32, 1] {
                return Err(error("CuTe Warp MMA requires 32 threads per block"));
            }
        } else if types.len() != 2
            || !types.iter().all(|t| {
                matches!(
                    t.tensor_parts(),
                    Some((TensorKind::Value, Ty::RustNumber(RustNumber::I32)))
                )
            })
        {
            return Err(error("CuTe copy requires (i32 tensor, mut i32 tensor)"));
        }
        let mut checker = Compiler::new(self.project);
        checker.simt = simt::Context::Device;
        checker.tracing_tensor = true;
        let (body, _) = checker.check_function_body(id, &types, false)?;
        let graph = Graph(&body);
        let effect = graph.effect().map_err(error)?;
        let (plan, spans) = if mma {
            graph.mma(effect, grid).map_err(error)?
        } else {
            let plan = graph.copy(effect).map_err(error)?;
            let spans = plan
                .validate(grid, block)
                .map_err(|why| Diagnostic::new("BackendError", pos, why))?;
            (Plan::Copy(plan), spans)
        };
        let (owner, function) = self.project.function(id);
        let cfg = &self.project.cfg;
        if cfg.vc_report
            || cfg.vc_trace
            || cfg.vc != crate::cfg::VcMode::Z3WithoutNative
            || cfg.vc_input.is_some()
            || cfg.vc_output.is_some()
        {
            let vc = reduction::conditions(&plan, &spans, pos).map_err(error)?;
            let operations = vec![effect; vc.goals.len()];
            let target = serde_json::json!({
                "model": "cute-mma-v1", "module": owner, "function": function.name,
                "position": pos, "conditions": vc, "goal_operations": operations,
                "device": {"plan": plan, "grid": grid, "block": block, "spans": spans,
                    "ordinal": ordinal, "arithmetic": "opaque_mma",
                    "bridge_digest": airr_proof_ir::vc::digest(cute::BRIDGE.as_bytes())}
            });
            self.project.contracts.borrow_mut().check_unit(
                self.project,
                function.name,
                pos,
                &vc,
                target,
            )?;
            if cfg.vc_report
                && let Plan::Mma { groups, .. } = &plan
            {
                eprintln!(
                    "CuTe {} arithmetic=opaque_mma groups={groups:?} spans={spans:?}",
                    function.name
                );
            }
        }
        if cfg.validator.is_some()
            && let Plan::Mma { shape, groups, .. } = &plan
        {
            let mut values = vec![shape[2]];
            values.extend(groups.iter().flatten().map(|&x| x as i64));
            self.project
                .contracts
                .borrow_mut()
                .validate_plan(cfg, "groups", &values)
                .map_err(|why| Diagnostic::new("VerificationError", pos, why))?;
        }
        if cfg.editor || cfg.resident {
            return Err(Diagnostic::new("BackendError", pos, "CuTe compilation requires a CLI build"));
        }
        let cubin = cute::compile(function.name, &plan)
            .map_err(|why| Diagnostic::new("BackendError", pos, why))?;
        Ok(CuteSignature {
            grid_x: grid[0],
            grid_y: grid[1],
            width: block[0],
            spans,
            cubin,
        })
    }
}

struct Graph<'a>(&'a Checked);
type Match<T> = Result<T, &'static str>;

impl Graph<'_> {
    fn origin(&self, id: usize) -> usize {
        simt::origin(&self.0.steps, id)
    }

    fn operands<const N: usize>(&self, id: usize, op: TensorOp) -> Match<[usize; N]> {
        match &self.0.steps[self.origin(id)].instruction {
            Instruction::Apply(Operator::Tensor(actual), args) if *actual == op => args
                .as_slice()
                .try_into()
                .map_err(|_| "unexpected CuTe operand count"),
            _ => Err("expected matching CuTe partitions, mut destination views and x/y block axes"),
        }
    }

    fn tuple<const N: usize>(&self, id: usize) -> Match<[usize; N]> {
        if let Instruction::Apply(Operator::Construct(_), args) =
            &self.0.steps[self.origin(id)].instruction
            && let Ok(axes) = args.as_slice().try_into()
        {
            return Ok(axes);
        }
        Err("CuTe layout or MMA shape has the wrong rank")
    }

    fn dimensions(&self, id: usize) -> Match<[i64; 2]> {
        let dim = |i| match self.0.steps[self.origin(i)].instruction {
            Instruction::Literal(Value::I64(n)) if i32::try_from(n).is_ok() && n >= 0 => Ok(n),
            _ => Err("CuTe requires nonnegative constant i32 layout parameters"),
        };
        let [r, c] = self.tuple(id)?;
        Ok([dim(r)?, dim(c)?])
    }

    fn layout(&self, id: usize) -> Match<[[i64; 2]; 2]> {
        let [shape, stride] = self.operands(id, TensorOp::LayoutMake)?;
        Ok([self.dimensions(shape)?, self.dimensions(stride)?])
    }

    fn tile(&self, id: usize, param: usize) -> Match<[[i64; 2]; 3]> {
        let (tile, view) = if param == 0 {
            (TensorOp::ViewTile, TensorOp::View)
        } else {
            (TensorOp::TileWrite, TensorOp::ViewWrite)
        };
        let [base, block, size] = self.operands(id, tile)?;
        let [x, y] = self.tuple(block)?;
        let [] = self.operands(x, TensorOp::BlockIdx(0))?;
        let [] = self.operands(y, TensorOp::BlockIdx(1))?;
        let [arg, layout] = self.operands(base, view)?;
        if self.0.blocks[0].arguments.get(param) != Some(&self.origin(arg)) {
            return Err("CuTe views must refer to the corresponding kernel parameters");
        }
        let [shape, stride] = self.layout(layout)?;
        Ok([shape, stride, self.dimensions(size)?])
    }

    fn effect(&self) -> Match<usize> {
        use TensorOp::*;
        if self.0.blocks.len() != 1
            || !matches!(self.0.blocks[0].end, Some(Terminator::Return))
            || !self
                .0
                .outputs
                .iter()
                .all(|&id| self.0.steps[id].ty == Ty::Null)
        {
            return Err("CuTe requires a straight-line kernel returning ()");
        }
        let mut effect = None;
        for (i, s) in self.0.steps.iter().enumerate() {
            match &s.instruction {
                Instruction::Apply(Operator::Tensor(FragmentCopy | FragmentMma), _)
                    if effect.is_none() =>
                {
                    effect = Some(i)
                }
                Instruction::Literal(_)
                | Instruction::Alias(_)
                | Instruction::BlockArgument(_)
                | Instruction::Apply(
                    Operator::Construct(_)
                    | Operator::Tensor(
                        View | ViewWrite | ViewTile | TileWrite | BlockIdx(_) | ThreadIdx(_)
                        | LayoutMake | LayoutMakeTv | TiledCopy | CopyLane | PartitionSrc
                        | PartitionDst | MmaAtom | TiledMma | MmaLane | PartitionA | PartitionB
                        | PartitionC,
                    ),
                    _,
                ) => (),
                _ => return Err("CuTe requires a single copy or MMA and no other effects"),
            }
        }
        effect.ok_or("missing CuTe fragment copy or MMA")
    }

    fn mma(&self, effect: usize, grid: [usize; 2]) -> Match<(Plan, Vec<usize>)> {
        use TensorOp::*;
        let [lane, a, b, c] = self.operands(effect, FragmentMma)?;
        let [plan, tid] = self.operands(lane, MmaLane)?;
        let [] = self.operands(tid, ThreadIdx(0))?;
        let [atom] = self.operands(plan, TiledMma)?;
        let [shape] = self.operands(atom, MmaAtom)?;
        let sizes: [usize; 3] = self.tuple(shape)?;
        for (i, n) in sizes.into_iter().zip([16, 8, 16]) {
            if !matches!(self.0.steps[self.origin(i)].instruction, Instruction::Literal(Value::I64(k)) if k == n)
            {
                return Err("CuTe Warp MMA requires shape (16, 8, 16)");
            }
        }
        let mut spans = Vec::new();
        let mut operand = |id, op, param| {
            let [owner, view] = self.operands(id, op)?;
            if self.origin(owner) != self.origin(lane) {
                return Err("CuTe MMA requires a single lane for all partitions");
            }
            let [arg, layout] = self.operands(view, if param == 2 { ViewWrite } else { View })?;
            if self.0.blocks[0].arguments.get(param) != Some(&self.origin(arg)) {
                return Err("CuTe MMA operands must be ordered A, B, mut C");
            }
            let [shape, stride] = self.layout(layout)?;
            let map = Layout::make(&shape, &stride, 0).map_err(|_| "invalid CuTe MMA layout")?;
            if param == 2 {
                map.validate::<f32>(usize::MAX, StorageAccess::Write)
                    .map_err(|_| "overlapping CuTe MMA accumulator")?;
            }
            let span = map.cosize().map_err(|_| "invalid CuTe MMA span")?;
            if span > i32::MAX as i64 {
                return Err("CuTe MMA layout exceeds i32 indexing");
            }
            spans.push(span as usize);
            Ok((shape, stride))
        };
        let ([m, k], a_stride) = operand(a, PartitionA, 0)?;
        let (b_shape, b_stride) = operand(b, PartitionB, 1)?;
        let (c_shape, c_stride) = operand(c, PartitionC, 2)?;
        let n = b_shape[1];
        if b_shape[0] != k || c_shape != [m, n] {
            return Err("CuTe MMA expects A[M,K], B[K,N] and C[M,N]");
        }
        // Each warp owns one complete, nonoverlapping output tile. Only K
        // has a masked tail, and both multiplicands are zero-filled there.
        if m == 0
            || n == 0
            || m % 16 != 0
            || n % 8 != 0
            || grid[1] > 65535
            || grid != [(m / 16) as usize, (n / 8) as usize]
        {
            return Err("CuTe MMA grid_dim must cover C with complete 16x8 tiles");
        }
        if !(1..=4096).contains(&k) {
            return Err("CuTe MMA requires K in 1..=4096");
        }
        Ok((
            Plan::Mma {
                shape: [m, n, k],
                a_stride,
                b_stride,
                c_stride,
                groups: (0..k as usize)
                    .step_by(16)
                    .map(|start| [start / 16, (k as usize - start).min(16)])
                    .collect(),
            },
            spans,
        ))
    }

    fn copy(&self, effect: usize) -> Match<CopyPlan> {
        use TensorOp::*;
        let [lane, src, dst] = self.operands(effect, FragmentCopy)?;
        let [sl, a] = self.operands(src, PartitionSrc)?;
        let [dl, b] = self.operands(dst, PartitionDst)?;
        if [sl, dl]
            .iter()
            .any(|&v| self.origin(v) != self.origin(lane))
        {
            return Err("CuTe copy requires the same lane for both partitions");
        }
        let [plan, tid] = self.operands(lane, CopyLane)?;
        let [] = self.operands(tid, ThreadIdx(0))?;
        let [tv] = self.operands(plan, TiledCopy)?;
        let [t, v] = self.operands(tv, LayoutMakeTv)?;
        let threads = self.layout(t)?;
        let values = self.layout(v)?;
        let [shape, src_stride, tile] = self.tile(a, 0)?;
        let [target, dst_stride, other] = self.tile(b, 1)?;
        if shape != target
            || tile != other
            || tile != std::array::from_fn(|i| threads[0][i] * values[0][i])
        {
            return Err("CuTe views must match and local_tile shape must equal threads × values");
        }
        Ok(CopyPlan {
            shape,
            src_stride,
            dst_stride,
            threads,
            values,
        })
    }
}

impl CopyPlan {
    fn validate(&self, grid: [usize; 2], block: [usize; 2]) -> Result<Vec<usize>, String> {
        let make = |shape: &[i64], stride: &[i64]| {
            Layout::make(shape, stride, 0).map_err(|e| e.to_string())
        };
        let threads = make(&self.threads[0], &self.threads[1])?;
        let values = make(&self.values[0], &self.values[1])?;
        ThreadLayout::new(&threads, &values).map_err(|e| e.to_string())?;
        if block != [threads.numel(), 1] || threads.numel() > 1024 || values.numel() > 64 {
            return Err("CuTe block_dim must match the thread layout (up to 1024 threads and 64 values per thread)".into());
        }
        let tile: [usize; 2] =
            std::array::from_fn(|i| (self.threads[0][i] * self.values[0][i]) as usize);
        if self.shape.contains(&0)
            || grid[1] > 65535
            || grid != std::array::from_fn(|i| (self.shape[i] as usize).div_ceil(tile[i]))
        {
            return Err(
                "CuTe grid_dim must cover the nonempty view exactly, including partial tiles"
                    .into(),
            );
        }
        // CuTe forms the base of every tile before predicating memory access.
        let padded: [i64; 2] = std::array::from_fn(|i| (tile[i] * grid[i]) as i64);
        let mut spans = Vec::new();
        for (stride, access) in [
            (&self.src_stride, StorageAccess::Read),
            (&self.dst_stride, StorageAccess::Write),
        ] {
            let layout = make(&self.shape, stride)?;
            layout
                .validate::<i32>(usize::MAX, access)
                .map_err(|e| e.to_string())?;
            let padded_layout = make(&padded, stride)?;
            if padded_layout.numel() > i32::MAX as usize
                || padded_layout.cosize().map_err(|e| e.to_string())? > i32::MAX as i64
            {
                return Err("CuTe padded layout exceeds i32 indexing".into());
            }
            spans.push(layout.cosize().map_err(|e| e.to_string())? as usize);
        }
        Ok(spans)
    }
}
