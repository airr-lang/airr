use super::{
    Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, TensorOp, Ty, Value,
    bind_arguments,
};
use crate::modules::{FunctionId, Item};
use crate::value::{Code, Element, RustNumber, TensorKind, TensorNode, TensorProgram};

impl<'a> Compiler<'_, 'a> {
    pub(super) fn transfer(&self, id: usize, pos: Position) -> Result<TensorOp, Diagnostic> {
        if let Instruction::Literal(Value::String(s)) = &self.original(id).instruction {
            if s.as_str() == "cpu" {
                return Ok(TensorOp::ToCpu);
            }
            if let Some(n) = s.strip_prefix("cuda:").and_then(|n| n.parse::<i32>().ok())
                && n >= 0
                && format!("cuda:{n}") == s.as_str()
            {
                return Ok(TensorOp::ToDevice(n));
            }
        }
        Err(Diagnostic::new(
            "DeviceError",
            pos,
            "expected literal device cpu or cuda:N",
        ))
    }

    pub(super) fn check_stream(&self, id: usize, pos: Position) -> Result<(), Diagnostic> {
        if self.steps[id].ty.is_cuda_stream() {
            Ok(())
        } else {
            Err(Diagnostic::new(
                "TypeError",
                pos,
                "stream requires a gpu.stream() handle",
            ))
        }
    }

    pub(super) fn tensor_property(
        &mut self,
        module: usize,
        receiver: usize,
        op: TensorOp,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let id = self.push(
            module,
            Instruction::Apply(Operator::Tensor(op), vec![receiver]),
            pos,
        )?;
        self.source_site(module, pos, id, None);
        Ok(id)
    }

    pub(super) fn tensor_dtype(&self, id: usize, pos: Position) -> Result<Ty, Diagnostic> {
        match &self.original(id).instruction {
            Instruction::Literal(Value::Type(ty)) if ty.tensor_element() => Ok(ty.clone()),
            Instruction::Apply(Operator::Tensor(TensorOp::Dtype), args)
                if let [input] = args.as_slice()
                    && let Some((_, ty)) = self.steps[*input].ty.tensor_parts() =>
            {
                Ok(ty.clone())
            }
            _ => Err(Diagnostic::new(
                "TypeError",
                pos,
                "expected a numeric dtype such as f32",
            )),
        }
    }

    fn tensor_shape(&mut self, id: usize, pos: Position) -> Result<(), Diagnostic> {
        if self.steps[id].empty_group.is_some() {
            self.require_type(Some(Ty::Vector(Element::I64)), id, pos, "shape")?;
        } else if let Some((Ty::Infer(i), _)) = self.steps[id].ty.array_parts() {
            self.constrain_types(&Ty::Infer(*i), &Ty::I64, pos, "shape")?;
        }
        Ok(())
    }

    pub(super) fn tensor_call(
        &mut self,
        module: usize,
        call: Call<'_>,
        op: TensorOp,
        mut ids: Vec<usize>,
        names: &Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("ArgumentError", pos, why);
        let explicit = match call.types {
            [] => None,
            [ty] if matches!(
                op,
                TensorOp::New(_) | TensorOp::Fill(..) | TensorOp::Spec(_)
            ) =>
            {
                Some(self.project.bound_type(
                    module,
                    ty,
                    &self.type_arguments,
                    self.imports(),
                    pos,
                )?)
            }
            _ => return Err(error("unexpected tensor type arguments")),
        };
        let mut upload = None;
        let op = match op {
            TensorOp::LayoutMake
            | TensorOp::LayoutMakeTv
            | TensorOp::LayoutOffset
            | TensorOp::View
            | TensorOp::ViewGet
            | TensorOp::ViewSlice
            | TensorOp::ViewReshape
            | TensorOp::ViewTile => {
                let labels: &[&str] = match op {
                    TensorOp::LayoutMake if ids.len() == 2 => &["shape", "stride"],
                    TensorOp::LayoutMake => &["shape", "stride", "byte_offset"],
                    TensorOp::LayoutMakeTv => &["threads", "values"],
                    TensorOp::LayoutOffset | TensorOp::ViewGet => &["x", "index"],
                    TensorOp::View if ids.len() == 1 => &["x"],
                    TensorOp::View => &["x", "layout"],
                    TensorOp::ViewSlice if ids.len() == 3 => &["x", "origin", "shape"],
                    TensorOp::ViewSlice => &["x", "origin", "shape", "step"],
                    TensorOp::ViewTile => &["x", "index", "shape"],
                    TensorOp::ViewReshape => &["x", "shape"],
                    _ => unreachable!(),
                };
                ids = bind_arguments(call.name, labels, call.arguments, &ids, pos)?;
                for (&id, label) in ids.iter().zip(labels) {
                    if matches!(*label, "shape" | "stride" | "index" | "origin" | "step") {
                        self.tensor_shape(id, pos)?;
                    }
                }
                op
            }
            TensorOp::ViewPack => {
                let x = bind_arguments(call.name, &["x"], call.arguments, &ids, pos)?[0];
                return self.pack_view(module, x, pos);
            }
            TensorOp::ToDevice(_) => {
                ids = bind_arguments(call.name, &["x", "device"], call.arguments, &ids, pos)?;
                self.transfer(ids.pop().unwrap(), pos)?
            }
            TensorOp::Vjp(_) | TensorOp::Jvp | TensorOp::WithVjp(_) | TensorOp::WithJvp => {
                let mut labels = vec!["op", "input"];
                if matches!(op, TensorOp::WithVjp(_) | TensorOp::WithJvp) {
                    labels.push("rule");
                }
                let saved = matches!(op, TensorOp::Vjp(_) | TensorOp::WithVjp(_))
                    && call.arguments.iter().any(|arg| arg.label == Some("saved"));
                if saved {
                    labels.push("saved");
                }
                ids = bind_arguments(call.name, &labels, call.arguments, &ids, pos)?;
                if saved {
                    let Instruction::Literal(Value::Bool(save)) =
                        self.original(ids.pop().unwrap()).instruction
                    else {
                        return Err(error("saved must be a boolean literal"));
                    };
                    if matches!(op, TensorOp::WithVjp(_)) {
                        TensorOp::WithVjp(save)
                    } else {
                        TensorOp::Vjp(save)
                    }
                } else {
                    op
                }
            }
            TensorOp::Register
            | TensorOp::Implementation
            | TensorOp::ShardRows
            | TensorOp::ShardK
            | TensorOp::WithRowShard => {
                let labels: &[&str] = match op {
                    TensorOp::Register => &["name", "forward"],
                    TensorOp::Implementation => &["op", "backend", "implementation"],
                    TensorOp::ShardRows => &["op", "parts"],
                    TensorOp::ShardK => &["op", "parts", "rank"],
                    _ => &["op", "parts", "local"],
                };
                ids = bind_arguments(call.name, labels, call.arguments, &ids, pos)?;
                op
            }
            TensorOp::SaveCheckpoint | TensorOp::LoadCheckpoint => {
                let labels = if matches!(op, TensorOp::SaveCheckpoint) {
                    ["state", "path"]
                } else {
                    ["template", "path"]
                };
                ids = bind_arguments(call.name, &labels, call.arguments, &ids, pos)?;
                op
            }
            TensorOp::RandomKey | TensorOp::RandomBits => {
                let labels: &[&str] = if matches!(op, TensorOp::RandomKey) {
                    if self.simt.device() {
                        return Err(error(
                            "derive rng.key on the host and pass it to gpu.launch",
                        ));
                    }
                    &["seed", "purpose", "step", "invocation"]
                } else {
                    &["key", "sample", "element"]
                };
                ids = bind_arguments(call.name, labels, call.arguments, &ids, pos)?;
                op
            }
            TensorOp::CudaMemoryInfo | TensorOp::CudaPoolLimit => {
                let labels: &[&str] = if matches!(op, TensorOp::CudaMemoryInfo) {
                    &["stream"]
                } else {
                    &["stream", "bytes"]
                };
                ids = bind_arguments(call.name, labels, call.arguments, &ids, pos)?;
                self.check_stream(ids[0], pos)?;
                op
            }
            TensorOp::CudaStream(_) => {
                let ordinal = if ids.is_empty() {
                    0
                } else {
                    let device =
                        bind_arguments(call.name, &["device"], call.arguments, &ids, pos)?[0];
                    let TensorOp::ToDevice(ordinal) = self.transfer(device, pos)? else {
                        return Err(error("gpu.stream requires cuda:N"));
                    };
                    ordinal
                };
                ids.clear();
                TensorOp::CudaStream(ordinal)
            }
            TensorOp::Launch(..) => return self.launch_tile(module, call, &ids),
            TensorOp::Trace(_) => return self.trace_tensor(module, call, &ids),
            TensorOp::Explain => {
                let params: &[&str] = if ids.len() == 1 {
                    &["f"]
                } else {
                    &["f", "level"]
                };
                ids = bind_arguments(call.name, params, call.arguments, &ids, pos)?;
                if ids.len() == 2
                    && !matches!(&self.original(ids[1]).instruction,
                    Instruction::Literal(Value::String(s)) if s.as_str() == "kernel")
                {
                    return Err(error("explain requires level = kernel"));
                }
                ids.truncate(1);
                TensorOp::Explain
            }
            TensorOp::Jit(_) => {
                let mut params = vec!["graph"];
                for name in ["device", "backend", "fallback", "policy"] {
                    if call.arguments.iter().any(|arg| arg.label == Some(name)) {
                        params.push(name);
                    }
                }
                ids = bind_arguments(call.name, &params, call.arguments, &ids, pos)?;
                use crate::value::TensorBackend;
                let (mut device, mut backend, mut fallback, mut policy) =
                    (None, "auto", None, None);
                for (&param, &id) in params[1..].iter().zip(&ids[1..]) {
                    let Instruction::Literal(Value::String(s)) = &self.original(id).instruction
                    else {
                        return Err(error("jit options must be string literals"));
                    };
                    match param {
                        "device" => device = Some(s.as_str()),
                        "backend" => backend = s.as_str(),
                        "fallback" => fallback = Some(s.as_str()),
                        "policy" => policy = Some(s.as_str()),
                        _ => unreachable!(),
                    }
                }
                if policy.is_some() && (policy != Some("latency") || device != Some("auto")) {
                    return Err(error("policy requires latency with device = auto"));
                }
                if device == Some("auto") && backend != "auto" {
                    return Err(error("device = auto requires backend = auto"));
                }
                let inherit = device.is_none() && backend == "auto";
                let device = device.unwrap_or("cpu");
                if fallback.is_some()
                    && (fallback != Some("cpu")
                        || backend != "auto"
                        || !device.starts_with("cuda:"))
                {
                    return Err(error(
                        "fallback requires cpu with device cuda:N and backend auto",
                    ));
                }
                let target = match (device, backend) {
                    _ if inherit => TensorBackend::Input,
                    ("auto", "auto") => TensorBackend::Latency,
                    ("cpu", "native" | "auto") => TensorBackend::Native,
                    ("cpu", "xla") => TensorBackend::Xla,
                    (gpu, "tensor_ir" | "auto" | "xla") if gpu.starts_with("cuda:") => {
                        let ordinal = gpu[5..]
                            .parse::<i32>()
                            .ok()
                            .filter(|&n| n >= 0 && n.to_string() == &gpu[5..])
                            .ok_or_else(|| {
                                error("jit device must be cuda:N with a nonnegative ordinal")
                            })?;
                        if backend == "xla" {
                            TensorBackend::XlaCuda(ordinal)
                        } else if fallback.is_some() {
                            TensorBackend::CudaWithCpuFallback(ordinal)
                        } else {
                            TensorBackend::TensorIr(ordinal)
                        }
                    }
                    (tpu, "xla") if tpu.starts_with("tpu:") => {
                        let ordinal = tpu[4..].parse::<i32>().ok()
                            .filter(|&n| n >= 0 && n.to_string() == &tpu[4..])
                            .ok_or_else(|| error("jit device must be tpu:N with a nonnegative ordinal"))?;
                        TensorBackend::XlaTpu(ordinal)
                    }
                    _ => {
                        return Err(error(
                            "jit requires cpu with backend native or xla, cuda:N with tensor_ir or xla, or tpu:N with xla",
                        ));
                    }
                };
                ids.truncate(1);
                if let TensorBackend::CudaWithCpuFallback(ordinal) = target
                    && let Some(name) = self.project.cfg.offload.as_deref()
                {
                    let step = self.original(ids[0]);
                    let Instruction::Apply(Operator::Tensor(TensorOp::Trace(program)), inputs) = &step.instruction else {
                        return Err(error("plugin placement requires a directly traced graph"));
                    };
                    if step.ty.is_fp16_graph() || step.ty.is_symbolic_graph() {
                        return Err(error("plugin placement requires a concrete f32 graph"));
                    }
                    let partition = crate::plugins::partition(
                        name, program, inputs.len(), ordinal, self.project.cfg.explain_rewrites,
                    ).map_err(|why| Diagnostic::new("PluginError", pos, format!("{name}: {why}")))?;
                    TensorOp::JitPartition(partition)
                } else {
                    TensorOp::Jit(target)
                }
            }
            TensorOp::Matmul => {
                if call
                    .arguments
                    .iter()
                    .any(|a| matches!(a.label, Some("accum_dtype" | "out_dtype")))
                {
                    let mut labels = vec!["a", "b", "accum_dtype"];
                    let out = call.arguments.iter().any(|a| a.label == Some("out_dtype"));
                    if out {
                        labels.push("out_dtype");
                    }
                    let args = bind_arguments(call.name, &labels, call.arguments, &ids, pos)?;
                    let f32 = Ty::RustNumber(RustNumber::F32);
                    if self.tensor_dtype(args[2], pos)? != f32 {
                        return Err(error("BF16 and FP16 matmul require accum_dtype = f32"));
                    }
                    let wide = self.push(
                        module,
                        Instruction::Apply(
                            Operator::Tensor(TensorOp::MatmulF32),
                            args[..2].to_vec(),
                        ),
                        pos,
                    )?;
                    if out {
                        let t = self.tensor_dtype(args[3], pos)?;
                        if t != f32 {
                            return self.push(
                                module,
                                Instruction::Apply(Operator::Tensor(TensorOp::New(t)), vec![wide]),
                                pos,
                            );
                        }
                    }
                    return Ok(wide);
                }
                ids = bind_arguments(call.name, &["a", "b"], call.arguments, &ids, pos)?;
                op
            }
            TensorOp::DataDim => {
                ids = bind_arguments(call.name, &["upper"], call.arguments, &ids, pos)?;
                op
            }
            TensorOp::Spec(_) => {
                let mut args = call.arguments;
                if explicit.is_none() && args.iter().any(|a| a.label == Some("shape")) {
                    let bound = bind_arguments(call.name, &["dtype", "shape"], args, &ids, pos)?;
                    let dtype = self.tensor_dtype(bound[0], pos)?;
                    self.tensor_shape(bound[1], pos)?;
                    return self.push(
                        module,
                        Instruction::Apply(Operator::Tensor(TensorOp::Spec(dtype)), vec![bound[1]]),
                        pos,
                    );
                }
                let dtype = if let Some(ty) = explicit {
                    ty
                } else {
                    if ids.is_empty() {
                        return Err(error("tensor_spec expects a dtype"));
                    }
                    if args[0].label.is_some_and(|s| s != "dtype") {
                        return Err(error("tensor_spec expects dtype as the first argument"));
                    }
                    args = &args[1..];
                    self.tensor_dtype(ids.remove(0), pos)?
                };
                if ids
                    .iter()
                    .any(|&id| self.steps[id].ty == Ty::String || self.steps[id].ty.is_dimension())
                {
                    if args.iter().any(|a| a.label.is_some())
                        || ids.iter().any(|&id| {
                            !self.steps[id].ty.is_dimension()
                                && !matches!(self.steps[id].ty, Ty::String | Ty::I64 | Ty::Usize)
                        })
                    {
                        return Err(error(
                            "tensor_spec expects positional integers or named dimensions",
                        ));
                    }
                    return self.push(
                        module,
                        Instruction::Apply(Operator::Tensor(TensorOp::SymbolicSpec(dtype)), ids),
                        pos,
                    );
                }
                let shape = if let [shape] = ids.as_slice()
                    && (args[0].label == Some("shape")
                        || self.steps[*shape].ty.is_symbolic_shape()
                        || self.steps[*shape].ty.array_parts().is_some()
                        || matches!(self.steps[*shape].ty, Ty::Vector(_)))
                {
                    bind_arguments(call.name, &["shape"], args, &ids, pos)?[0]
                } else {
                    if args.iter().any(|a| a.label.is_some()) {
                        return Err(error("tensor_spec expects dimensions or shape"));
                    }
                    self.array_literal(module, ids, None, names, pos)?
                };
                self.tensor_shape(shape, pos)?;
                ids = vec![shape];
                TensorOp::Spec(dtype)
            }
            TensorOp::New(_) | TensorOp::Fill(..) => {
                let new = matches!(op, TensorOp::New(_));
                let mut params = vec![if new { "data" } else { "shape" }];
                for name in ["shape", "dtype", "device"] {
                    if !params.contains(&name)
                        && call.arguments.iter().any(|a| a.label == Some(name))
                    {
                        params.push(name);
                    }
                }
                ids = bind_arguments(call.name, &params, call.arguments, &ids, pos)?;
                if params.last() == Some(&"device") {
                    let device = ids.pop().unwrap();
                    params.pop();
                    if let op @ TensorOp::ToDevice(_) = self.transfer(device, pos)? {
                        upload = Some(op);
                    }
                }
                let dtype = if params.last() == Some(&"dtype") {
                    if explicit.is_some() {
                        return Err(error("duplicate dtype"));
                    }
                    Some(self.tensor_dtype(ids.pop().unwrap(), pos)?)
                } else {
                    explicit
                };
                if !new || ids.len() == 2 {
                    self.tensor_shape(*ids.last().unwrap(), pos)?;
                }
                if let TensorOp::Fill(_, one) = op {
                    TensorOp::Fill(dtype.unwrap_or(Ty::F64), one)
                } else {
                    let data = ids[0];
                    let (item, _) = self.steps[data].ty.tensor_input();
                    if item.has_inference() || self.steps[data].empty_group.is_some() {
                        let ty = dtype
                            .as_ref()
                            .ok_or_else(|| error("empty tensor input requires dtype"))?;
                        if self.steps[data].empty_group.is_some() {
                            let vec = Ty::vector_of(ty)
                                .ok_or_else(|| error("unsupported tensor dtype"))?;
                            self.require_type(Some(vec), data, pos, "data")?;
                        } else {
                            self.constrain_types(&item, ty, pos, "data")?;
                        }
                    }
                    TensorOp::New(dtype.unwrap_or(item))
                }
            }
            other => {
                ids = bind_arguments(call.name, &["x"], call.arguments, &ids, pos)?;
                other
            }
        };
        let value = self.push(module, Instruction::Apply(Operator::Tensor(op), ids), pos)?;
        match upload {
            Some(op) => self.push(
                module,
                Instruction::Apply(Operator::Tensor(op), vec![value]),
                pos,
            ),
            None => Ok(value),
        }
    }

    pub(super) fn tensor_function(
        &self,
        f: usize,
        pos: Position,
        kind: &'static str,
    ) -> Result<(usize, usize), Diagnostic> {
        let error = |why| Diagnostic::new(kind, pos, why);
        let Ty::Closure(closure) = &self.steps[f].ty else {
            return Err(error("expected a named function"));
        };
        let Code::Named(name) = &closure.0.code else {
            return Err(error("expected a named function"));
        };
        let owner = self
            .project
            .modules
            .iter()
            .position(|m| m.identity == closure.0.module)
            .ok_or_else(|| error("unknown kernel module"))?;
        let Some(Item::Function(m, i)) = self.project.resolve_item(owner, name, pos, None)? else {
            return Err(error("expected an AirR function"));
        };
        Ok((m, i))
    }

    // Reuse ordinary checking, including inlining and borrow validation. Only
    // the graph receives abstract parameters, never the outer host program.
    fn trace_tensor(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("TraceError", pos, why);
        if self.tracing_tensor {
            return Err(error("nested tensor tracing is unsupported"));
        }
        let Some((&f, specs)) = ids.split_first() else {
            return Err(error("trace expects a function and tensor specifications"));
        };
        let (m, i) = self.tensor_function(f, pos, "TraceError")?;
        let function = &self.project.modules[m].file.functions[i];
        if function.is_async
            || function.parameters.iter().any(|p| p.mutable)
            || function.return_origins.is_reference()
        {
            return Err(error(
                "trace requires a synchronous function with read-only inputs and an owned result",
            ));
        }
        let params: Vec<_> = function.parameters.iter().map(|p| p.name).collect();
        let specs = bind_arguments(function.name, &params, &call.arguments[1..], specs, pos)?;
        let f32 = Ty::RustNumber(RustNumber::F32);
        let signature: Vec<_> = specs.iter().map(|&id| self.steps[id].ty.clone()).collect();
        let inputs = TensorOp::trace_inputs(&signature)
            .map_err(|why| Diagnostic::new("TraceError", pos, why))?;
        let mixed = signature[0].spec_element() != Some(&f32);
        let input = TensorKind::Value
            .ty(f32)
            .map_err(|why| Diagnostic::new("TypeError", pos, why))?;
        let mut checker = Compiler::new(self.project);
        checker.tracing_tensor = true;
        let (body, _) = checker.check_function_body(
            FunctionId::Free(m, i),
            &inputs,
            false,
        )?;
        if body.blocks.len() != 1 || body.steps[body.outputs[0]].ty != input {
            return Err(error("trace requires a single block returning Tensor<f32>"));
        }
        let mut values: Vec<Option<usize>> = Vec::new();
        let mut graph = TensorProgram::default();
        if specs.iter().any(|&id| self.steps[id].ty.is_symbolic_spec()) {
            graph.input_names = params.into_iter().map(str::to_owned).collect();
        }
        for step in &body.steps {
            let id = match &step.instruction {
                Instruction::BlockArgument(i) => Some(*i),
                // The integer is embedded in the scalar operator. It never
                // occupies an input buffer or participates in placement.
                Instruction::Literal(Value::I64(_)) => None,
                Instruction::Literal(Value::Type(_)) if mixed => None,
                Instruction::Alias(i) => values[*i],
                Instruction::Apply(Operator::Tensor(op), args)
                    if op.definition().is_some() || (mixed && *op == TensorOp::MatmulF32) => {
                    let id = specs.len() + graph.nodes.len();
                    graph.nodes.push(TensorNode {
                        op: op.clone(),
                        inputs: args
                            .iter()
                            .map(|&i| values[i])
                            .collect::<Option<_>>()
                            .ok_or_else(|| error("expected tensor graph inputs"))?,
                        location: format!("{}:{}:{}", step.source, step.pos.line, step.pos.column),
                    });
                    Some(id)
                }
                _ => {
                    return Err(Diagnostic::new(
                        "TraceError",
                        step.pos,
                        "only registered pure tensor operations can be traced",
                    )
                    .in_file(&step.source));
                }
            };
            values.push(id);
        }
        graph.output = values[body.outputs[0]].ok_or_else(|| error("expected a tensor output"))?;
        self.push(
            module,
            Instruction::Apply(Operator::Tensor(TensorOp::Trace(graph)), specs),
            pos,
        )
    }
}
