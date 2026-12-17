//! Check an ordinary step, then extract device dependencies from its SSA
//! values. Host arguments are lifted out of capture and never name buffers.
use super::*;
use crate::parser::{Argument, Parameter};
use crate::value::{CaptureNode, CapturePlan, TensorBackend, TensorKind};

impl Compiler<'_, '_> {
    pub(in crate::check) fn cuda_graph(
        &mut self,
        module: usize,
        call: Call<'_>,
        op: &TensorOp,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("BackendError", pos, why);
        if *op == TensorOp::CudaRebind {
            return self.rebind_graph(module, call, ids, names);
        }
        let capture = matches!(op, TensorOp::CudaCapture(..));
        if self.tracing_tensor
            || self.simt.device()
            || matches!(self.simt, Context::Capture { .. })
            || !call.types.is_empty()
            || !(ids.len() == 2 || capture && ids.len() == 3)
            || call.arguments[0].label.is_some()
            || call.arguments[0].access == Access::Mut
            || call.arguments[1].label.is_some()
            || call.arguments[1].access != Access::Mut
        {
            return Err(error(
                "expected gpu.capture(step, mut x, device = \"cuda:0\") or gpu.replay(commands, mut x) on the host",
            ));
        }
        let x = ids[1];
        let ty = self.steps[x].ty.clone();
        if !matches!(
            ty.tensor_parts(),
            Some((TensorKind::Value, Ty::RustNumber(RustNumber::F32)))
        ) {
            return Err(error("CUDA Graph requires a resident Tensor<f32>"));
        }
        let param = Parameter {
            name: "x",
            ty: None,
            reference: false,
            mutable: true,
            default: None,
        };
        let operand = Call {
            arguments: &call.arguments[1..2],
            places: call.places.get(1..2).unwrap_or_default(),
            ..call
        };
        let writes = self.mutable_arguments(module, operand, &["x"], &[param], &[x], names)?;
        let (_, binding, _) = &writes[0];
        if !capture {
            if !self.steps[ids[0]].ty.is_cuda_graph() {
                return Err(error("gpu.replay requires a gpu.capture handle"));
            }
            let result = self.push(
                module,
                Instruction::Apply(Operator::Tensor(TensorOp::CudaReplay), ids.to_vec()),
                pos,
            )?;
            self.write_reference(module, binding, result, names, pos)?;
            return self.push(module, Instruction::Literal(Value::Null), pos);
        }
        let ordinal = if ids.len() == 3 {
            let device = &call.arguments[2];
            if device.label != Some("device") || device.access == Access::Mut {
                return Err(error("gpu.capture expects device = \"cuda:N\""));
            }
            let TensorOp::ToDevice(n) = self.transfer(ids[2], pos)? else {
                return Err(error("gpu.capture requires a CUDA device"));
            };
            n
        } else {
            -1
        };
        let (owner, index) = self.tensor_function(ids[0], pos, "BackendError")?;
        let function = FunctionId::Free(owner, index);
        let f = self.project.function(function).1;
        let [p] = f.parameters.as_slice() else {
            return Err(error("gpu.capture requires fn step(mut x)"));
        };
        if !p.mutable
            || p.name == "_"
            || p.default.is_some()
            || f.tile
            || f.is_async
            || f.raises.is_some()
            || f.is_generic()
            || f.return_origins.is_reference()
        {
            return Err(error("gpu.capture requires a synchronous fn step(mut x)"));
        }
        let mut checker = Compiler::new(self.project);
        checker.simt = Context::Capture {
            at: pos,
            ordinal,
            node: 0,
        };
        let input = checker.parameter(owner, ty, f.pos);
        let (mut caller, places) = checker.caller_places(f, &[input]);
        let invoke = Call {
            name: f.name,
            arguments: &[Argument {
                label: None,
                access: Access::Mut,
            }],
            places: &places,
            types: &[],
            pos,
        };
        let result =
            checker.call_function(module, function, None, invoke, vec![input], &mut caller)?;
        let body = checker.finish(result, 0, &caller)?;
        if body.blocks.len() != 1 || !body.workers.is_empty() {
            return Err(error("gpu.capture requires straight-line device calls"));
        }
        let steps = &body.steps;
        let output = caller.values.get(p.name).map(|&id| origin(steps, id));
        if !matches!(&steps[result].ty, Ty::Null)
            && !steps[result]
                .ty
                .tuple_fields()
                .is_some_and(|fields| fields.is_empty())
        {
            return Err(error("gpu.capture requires step to return ()"));
        }
        let mut args = vec![x];
        let plan = self.capture_plan(module, steps, input, output, (ordinal, pos), &mut args)?;
        let schedule = plan.schedule().map_err(error)?;
        let cfg = &self.project.cfg;
        if cfg.vc_report {
            eprintln!(
                "CUDA Graph capture={}:{} nodes={} streams={} scratch_slots={} waits={}",
                pos.line,
                pos.column,
                plan.nodes.len(),
                schedule.streams,
                schedule.slots.iter().max().unwrap_or(&0),
                schedule.waits.len()
            );
            for (i, n) in plan.nodes.iter().enumerate() {
                eprintln!(
                    "  node={i} backend={} stream={} reads={:?} write={} slot={} source={}",
                    n.backend(),
                    n.stream,
                    n.reads,
                    i + 1,
                    schedule.slots[i + 1],
                    n.location
                );
            }
            for w in &schedule.waits {
                eprintln!(
                    "  wait version={} from={} to={} after={}",
                    w.version, w.from, w.to, w.wait_after
                );
            }
        }
        if cfg.vc_output.is_some() || cfg.vc_input.is_some() {
            self.project
                .contracts
                .borrow_mut()
                .record_capture(pos, ordinal, &plan, &schedule);
        }
        self.push(
            module,
            Instruction::Apply(Operator::Tensor(TensorOp::CudaCapture(plan, ordinal)), args),
            pos,
        )
    }

    fn rebind_graph(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("BackendError", pos, why);
        if self.tracing_tensor
            || self.simt.device()
            || matches!(self.simt, Context::Capture { .. })
            || !call.types.is_empty()
        {
            return Err(error("gpu.rebind requires a host call"));
        }
        let labels = ["graph", "from", "to"];
        let bound = bind_arguments(call.name, &labels, call.arguments, ids, pos)?;
        let access = bind_arguments(call.name, &labels, call.arguments, call.arguments, pos)?;
        if access[0].access != Access::Mut
            || access[2].access != Access::Mut
            || access[1].access == Access::Mut
        {
            return Err(error(
                "expected gpu.rebind(mut graph, from = old, to = mut new)",
            ));
        }
        let parameters = labels.map(|name| Parameter {
            name,
            ty: None,
            reference: name == "from",
            mutable: name != "from",
            default: None,
        });
        let writes = self.mutable_arguments(module, call, &labels, &parameters, &bound, names)?;
        let result = self.push(
            module,
            Instruction::Apply(Operator::Tensor(TensorOp::CudaRebind), bound),
            pos,
        )?;
        // Rebinding changes only the graph. The exclusive destination
        // borrow prevents aliases, and its values change on replay.
        self.write_reference(module, &writes[0].1, result, names, pos)?;
        self.push(module, Instruction::Literal(Value::Null), pos)
    }

    fn capture_plan(
        &mut self,
        module: usize,
        steps: &[Step],
        input: usize,
        output: Option<usize>,
        (ordinal, pos): (i32, Position),
        args: &mut Vec<usize>,
    ) -> Result<CapturePlan, Diagnostic> {
        let error = |why| Diagnostic::new("BackendError", pos, why);
        let mut nodes = Vec::new();
        let mut versions = vec![None; steps.len()];
        versions[input] = Some(0);
        let mut scratch = vec![false; steps.len()];
        let mut prepared = vec![None; steps.len()];
        let mut streams = Vec::new();
        let mut extent = None;
        // A dense copy or transpose fixes the element count even on a
        // different branch. The binding itself is checked at capture time.
        let tile_shape = steps.iter().find_map(|s| match s.instruction {
            Instruction::Apply(Operator::Tensor(TensorOp::LaunchMatrix(sig, _)), _) => {
                Some(sig.plan().shape)
            }
            _ => None,
        });
        let mut last = None;
        let has_ir = steps.iter().any(|s| {
            matches!(
                s.instruction,
                Instruction::Apply(Operator::Tensor(TensorOp::Execute), _)
            )
        });
        for (id, step) in steps.iter().enumerate() {
            let reject = |why| Diagnostic::new("BackendError", step.pos, why).in_file(&step.source);
            let invalid_ir = || {
                reject(
                    "gpu.capture requires unary TensorIR calls with constant shapes, explicit CUDA JIT and no fallback",
                )
            };
            let mut reads = Vec::new();
            let stream;
            let first = args.len();
            let op = match &step.instruction {
                Instruction::Literal(v @ (Value::I64(_) | Value::Usize(_))) if has_ir => {
                    prepared[id] =
                        Some(self.push(module, Instruction::Literal(v.clone()), step.pos)?);
                    continue;
                }
                Instruction::BlockArgument(_) | Instruction::Alias(_) | Instruction::Literal(_) => {
                    continue;
                }
                Instruction::Apply(Operator::Construct(record), fields)
                    if record.is_tuple() && fields.is_empty() =>
                {
                    continue;
                }
                Instruction::Apply(Operator::Tensor(TensorOp::CudaStream(device)), _) => {
                    if ordinal != -1 && *device != ordinal {
                        return Err(reject(
                            "gpu.capture requires every secondary stream on the capture device",
                        ));
                    }
                    streams.push((id, *device));
                    continue;
                }
                Instruction::Apply(Operator::Tensor(TensorOp::Clone), a)
                    if origin(steps, a[0]) == input =>
                {
                    scratch[id] = true;
                    continue;
                }
                Instruction::Apply(Operator::Tensor(op @ TensorOp::Execute), a) => {
                    let (a, selected) = node_args(steps, &streams, step, a)?;
                    stream = selected;
                    let [f, source] = a else {
                        return Err(invalid_ir());
                    };
                    let f = origin(steps, *f);
                    if !matches!(
                        steps[f].instruction,
                        Instruction::Apply(
                            Operator::Tensor(TensorOp::Jit(TensorBackend::TensorIr(_))),
                            _
                        )
                    ) {
                        return Err(invalid_ir());
                    }
                    reads.push(versions[origin(steps, *source)].ok_or_else(invalid_ir)?);
                    args.push(prepared[f].ok_or_else(invalid_ir)?);
                    op
                }
                Instruction::Apply(
                    Operator::Tensor(op @ TensorOp::LaunchMatrix(sig, device)),
                    a,
                ) => {
                    if *device != -1 && *device != ordinal {
                        return Err(reject(
                            "gpu.capture and Tile launch must use the same device",
                        ));
                    }
                    let plan = sig.plan();
                    let (inputs, selected) = node_args(steps, &streams, step, a)?;
                    stream = selected;
                    if inputs.len() != 1
                        || plan.shape.contains(&0)
                        || plan.input_offset != 0
                        || plan.output_offset != 0
                        || plan.input_stride != plan.input_shape()[1]
                        || plan.output_stride != plan.shape[1]
                    {
                        return Err(reject(
                            "gpu.capture requires dense Tile launches without initial storage",
                        ));
                    }
                    reads.push(versions[origin(steps, inputs[0])].ok_or_else(|| {
                        reject("CUDA Graph Tile input must be x or a previously written result")
                    })?);
                    op
                }
                Instruction::Apply(Operator::Tensor(op @ TensorOp::Simt(_, device, sig)), a) => {
                    if *device != -1 && *device != ordinal {
                        return Err(reject(
                            "gpu.capture and gpu.launch must use the same device",
                        ));
                    }
                    let (a, selected) = node_args(steps, &streams, step, a)?;
                    stream = selected;
                    let [sources @ .., write, n, grid, block] = a else {
                        return Err(reject("graph kernel requires read inputs, mut dst and n"));
                    };
                    if !sig.graph_abi(sources.len()) {
                        return Err(reject(
                            "gpu.capture requires one or two reads and one dense element output",
                        ));
                    }
                    for &source in sources {
                        reads.push(versions[origin(steps, source)].ok_or_else(|| {
                            reject("CUDA Graph input must be x or a previously written result")
                        })?);
                    }
                    let dst = origin(steps, *write);
                    if Some(id) == output {
                        if dst != input {
                            return Err(reject(
                                "gpu.capture requires the last SIMT launch to write back to x",
                            ));
                        }
                    } else if !std::mem::take(&mut scratch[dst])
                        && !matches!(
                            steps[dst].instruction,
                            Instruction::Apply(Operator::Tensor(TensorOp::Simt(..)), _)
                        )
                    {
                        return Err(reject(
                            "gpu.capture requires an x.clone() or a prior SIMT temporary for an intermediate output",
                        ));
                    }
                    let mut dims = [0; 3];
                    for (axis, &dim) in [n, grid, block].into_iter().enumerate() {
                        let Instruction::Literal(Value::I64(value)) =
                            steps[origin(steps, dim)].instruction
                        else {
                            return Err(reject(
                                "gpu.capture requires constant n, grid_dim and block_dim",
                            ));
                        };
                        if value <= 0 || axis == 0 && *extent.get_or_insert(value) != value {
                            return Err(reject(
                                "gpu.capture requires positive dimensions and the same n for all SIMT nodes",
                            ));
                        }
                        dims[axis] = value;
                    }
                    let [n, grid, block] = dims;
                    if grid > i64::from(i32::MAX) || grid.checked_mul(block).is_none_or(|k| n > k) {
                        return Err(reject(
                            "gpu.capture requires a valid grid covering n elements",
                        ));
                    }
                    if let Some([m, k]) = tile_shape
                        && m.checked_mul(k) != Some(n as usize)
                    {
                        return Err(reject("mixed CUDA Graph requires full dense SIMT coverage"));
                    }
                    for value in dims {
                        args.push(self.push(
                            module,
                            Instruction::Literal(Value::I64(value)),
                            step.pos,
                        )?);
                    }
                    op
                }
                Instruction::Apply(Operator::Tensor(TensorOp::ToCpu), _) => {
                    return Err(reject("to_cpu is unavailable during gpu.capture"));
                }
                Instruction::Apply(Operator::Add | Operator::Sub | Operator::Mul, _) => {
                    return Err(reject(
                        "gpu.capture requires constant n, grid_dim and block_dim",
                    ));
                }
                // Lift pure static descriptors and compilation before capture.
                Instruction::Apply(op, a) if has_ir => {
                    match op {
                        Operator::Construct(_) | Operator::Vector
                            if step.ty.array_parts().is_some()
                                || matches!(step.ty, Ty::Vector(_)) => {}
                        Operator::Tensor(TensorOp::Spec(_) | TensorOp::Trace(_)) => {}
                        Operator::Tensor(TensorOp::Jit(TensorBackend::TensorIr(device))) => {
                            if ordinal != -1 && *device != ordinal {
                                return Err(reject(
                                    "gpu.capture and TensorIR JIT must use the same device",
                                ));
                            }
                        }
                        _ => return Err(invalid_ir()),
                    }
                    let inputs = a
                        .iter()
                        .map(|&v| prepared[origin(steps, v)].ok_or_else(invalid_ir))
                        .collect::<Result<Vec<_>, _>>()?;
                    prepared[id] = Some(self.push(
                        module,
                        Instruction::Apply(op.clone(), inputs),
                        step.pos,
                    )?);
                    continue;
                }
                Instruction::Apply(Operator::Construct(_) | Operator::Vector, items)
                    if items.len() == 2
                        && (step.ty.array_parts().is_some()
                            || matches!(step.ty, Ty::Vector(_)))
                        && items.iter().all(|&id| {
                            matches!(
                                steps[origin(steps, id)].instruction,
                                Instruction::Literal(Value::I64(_) | Value::Usize(_))
                            )
                        }) =>
                {
                    continue;
                }
                _ => {
                    return Err(reject(
                        "gpu.capture only allows device calls and static preparation",
                    ));
                }
            };
            nodes.push(CaptureNode {
                op: op.clone(),
                args: (first..args.len()).collect(),
                reads,
                stream,
                location: format!("{}:{}:{}", step.source, step.pos.line, step.pos.column),
            });
            versions[id] = Some(nodes.len());
            last = Some(id);
        }
        if last != output || scratch.contains(&true) {
            return Err(error(
                "gpu.capture requires all temporaries to be written and the last result returned in x",
            ));
        }
        for (index, (_, device)) in streams.into_iter().enumerate() {
            if !nodes.iter().any(|n| n.stream == index + 1) {
                return Err(error(
                    "gpu.capture requires a launch to use the secondary stream",
                ));
            }
            args.push(self.push(
                module,
                Instruction::Apply(Operator::Tensor(TensorOp::CudaStream(device)), vec![]),
                pos,
            )?);
        }
        Ok(CapturePlan { nodes })
    }
}

// Stream zero is the capture origin. Number local streams by declaration,
// independently of the order in which the graph first consumes them.
fn node_args<'a>(
    steps: &[Step],
    streams: &[(usize, i32)],
    step: &Step,
    args: &'a [usize],
) -> Result<(&'a [usize], usize), Diagnostic> {
    if let [args @ .., id] = args
        && steps[*id].ty.is_cuda_stream()
    {
        let local = origin(steps, *id);
        let index = streams
            .iter()
            .position(|&(s, _)| s == local)
            .ok_or_else(|| {
                Diagnostic::new(
                    "BackendError",
                    step.pos,
                    "gpu.capture requires a local secondary stream",
                )
                .in_file(&step.source)
            })?;
        return Ok((args, index + 1));
    }
    Ok((args, 0))
}
