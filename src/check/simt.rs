//! An ordinary AirR function gets its own checked device instance at launch.
use super::{
    Call, Checked, Compiler, Diagnostic, Instruction, Locals, Operator, Position, Step, TensorOp,
    Terminator, Ty, Value, bind_arguments,
};
use crate::modules::FunctionId;
use crate::parser::{Access, ConstLiteral, TypeName};
use crate::value::{RustNumber, SimtDomain, SimtSignature, TensorKind};

#[path = "simt_access.rs"]
mod access;
#[path = "simt_cycle.rs"]
mod cycle;
#[path = "simt_formula.rs"]
mod formula;
#[path = "simt_graph.rs"]
mod graph;
#[path = "simt_parallel.rs"]
mod parallel;

const WARP: usize = 32;

#[derive(serde::Serialize)]
struct SumBound {
    input: usize,
    operation: usize,
    block: bool,
    width: usize,
    lo: i64,
    hi: i64,
    bits: i64,
}

// Bind the interval to the exact instruction whose proven_safe bit the
// NVVM emitter consults. The interval analysis remains a compiler premise.
fn check_sums(
    project: &crate::modules::Project<'_>,
    body: &Checked,
    sig: &SimtSignature,
    sums: &[SumBound],
) -> Result<(), Diagnostic> {
    let cfg = &project.cfg;
    for s in sums {
        let step = &body.steps[s.operation];
        let op = if s.block {
            TensorOp::BlockSum
        } else {
            TensorOp::WarpSum
        };
        if !matches!(&step.instruction, Instruction::Apply(Operator::Tensor(actual), a)
            if actual == &op && a.as_slice() == [s.input])
            || s.width != sig.block_width
            || step.proven_safe != (s.bits == 64)
        {
            return Err(step.simt_error("collective sum no longer matches its accumulator plan"));
        }
        if cfg.validator.is_some() {
            let values = [
                s.input as i64,
                s.operation as i64,
                s.width as i64,
                i64::from(s.block),
                s.lo,
                s.hi,
                s.bits,
            ];
            project
                .contracts
                .borrow_mut()
                .validate_plan(cfg, "sum", &values)
                .map_err(|why| {
                    Diagnostic::new("ProofError", step.pos, why).in_file(&step.source)
                })?;
        }
        if cfg.vc_report {
            eprintln!(
                "sum input={} operation={} scope={} width={} range={}..{} accumulator=i{}",
                s.input,
                s.operation,
                if s.block { "block" } else { "warp" },
                s.width,
                s.lo,
                s.hi,
                s.bits
            );
        }
    }
    Ok(())
}

fn call_error<'a>(
    mut site: Option<&'a super::InlineSite>,
    pos: Position,
    message: impl Into<String>,
    context: &str,
    mut function: impl FnMut(&'a super::InlineSite) -> Option<&'a str>,
) -> Diagnostic {
    let mut trace = Vec::new();
    while let Some(call) = site {
        if let Some(name) = function(call) {
            trace.push(format!(
                "{name} ({}:{}:{})",
                call.file, call.pos.line, call.pos.column
            ));
        }
        site = call.parent.as_deref();
    }
    let mut error = Diagnostic::new("BackendError", pos, message);
    if !trace.is_empty() {
        trace.reverse();
        error
            .message
            .push_str(&format!("\n  {context} calls: {}", trace.join(" -> ")));
    }
    error
}

pub(super) fn device_error(
    site: Option<&super::InlineSite>,
    pos: Position,
    message: impl Into<String>,
) -> Diagnostic {
    call_error(site, pos, message, "device", |at| {
        at.device_function.as_deref()
    })
}

impl Step {
    pub(crate) fn simt_error(&self, message: impl Into<String>) -> Diagnostic {
        device_error(self.caller.as_deref(), self.pos, message).in_file(&self.source)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Context {
    Host,
    Declaration,
    Capture {
        at: Position,
        ordinal: i32,
        node: usize,
    },
    Device,
    Parallel,
}

impl Context {
    pub(super) fn device(self) -> bool {
        matches!(self, Self::Device | Self::Parallel)
    }
}

pub(super) fn origin(steps: &[Step], mut id: usize) -> usize {
    while let Instruction::Alias(next) = steps[id].instruction {
        id = next;
    }
    id
}

fn coordinate(steps: &[Step], id: usize, op: TensorOp) -> bool {
    matches!(&steps[origin(steps, id)].instruction, Instruction::Apply(Operator::Tensor(t), _) if *t == op)
}

fn pipeline(body: &Checked) -> bool {
    body.steps.iter().any(|s| {
        matches!(
            s.instruction,
            Instruction::Apply(
                Operator::Tensor(
                    TensorOp::CopyAsync
                        | TensorOp::CommitGroup
                        | TensorOp::WaitGroup(_)
                        | TensorOp::MBarrier(_)
                        | TensorOp::MArrive
                        | TensorOp::MTest
                        | TensorOp::MWait
                ),
                _
            )
        )
    })
}

fn block_base(steps: &[Step], inst: &Instruction, axis: usize) -> bool {
    matches!(inst, Instruction::Apply(Operator::Mul, args)
        if coordinate(steps, args[0], TensorOp::BlockIdx(axis)) && coordinate(steps, args[1], TensorOp::BlockDim(axis)))
}

fn global_sum(steps: &[Step], inst: &Instruction, axis: usize) -> bool {
    matches!(inst, Instruction::Apply(Operator::Add, args)
        if block_base(steps, &steps[origin(steps, args[0])].instruction, axis) && coordinate(steps, args[1], TensorOp::ThreadIdx(axis)))
}

impl Compiler<'_, '_> {
    pub(super) fn mbarrier_method(
        &mut self,
        module: usize,
        receiver: usize,
        call: Call<'_>,
        mut args: Vec<usize>,
    ) -> Result<usize, Diagnostic> {
        let error = || {
            Diagnostic::new(
                "BackendError",
                call.pos,
                "expected bar.arrive(), bar.test_wait(token) or bar.wait(token) in a SIMT kernel",
            )
        };
        call.check_read_arguments()?;
        if !self.simt.device()
            || !call.types.is_empty()
            || call.arguments.iter().any(|a| a.label.is_some())
        {
            return Err(error());
        }
        let op = match (call.name, args.len()) {
            ("arrive", 0) => TensorOp::MArrive,
            ("test_wait", 1) => TensorOp::MTest,
            ("wait", 1) => TensorOp::MWait,
            _ => return Err(error()),
        };
        args.insert(0, receiver);
        self.push(
            module,
            Instruction::Apply(Operator::Tensor(op), args),
            call.pos,
        )
    }

    pub(super) fn simt_intrinsic(
        &mut self,
        module: usize,
        call: Call<'_>,
        op: &TensorOp,
        ids: &[usize],
    ) -> Result<usize, Diagnostic> {
        if !matches!(op, TensorOp::CopyAsync) {
            call.check_read_arguments()?;
        }
        // Concrete declarations are checked even when never called. Seeing
        // a device intrinsic there establishes the context for the body.
        // A real host call is checked again and cannot use the intrinsic.
        if self.simt == Context::Declaration {
            self.simt = if matches!(op, TensorOp::ParallelIndex) {
                Context::Parallel
            } else {
                Context::Device
            };
        }
        if matches!(op, TensorOp::ParallelIndex) && self.simt != Context::Parallel {
            return Err(Diagnostic::new(
                "BackendError",
                call.pos,
                "parallel.index requires parallel.launch",
            ));
        }
        if self.simt == Context::Parallel && !matches!(op, TensorOp::ParallelIndex) {
            return Err(Diagnostic::new(
                "BackendError",
                call.pos,
                "parallel tasks cannot use physical GPU intrinsics",
            ));
        }
        if !self.simt.device() {
            // Host calls still have an active checker stack. Resolve their
            // names only on error, without retaining them in every host step.
            let mut frames = self.calls.iter().rev();
            return Err(call_error(
                self.inline_site.as_deref(),
                call.pos,
                format!("{} requires gpu.launch", call.name),
                "host",
                |_| {
                    Some(
                        frames
                            .next()?
                            .function
                            .map_or("<closure>", |id| self.project.function(id).1.name),
                    )
                },
            ));
        }
        let error = |why| Diagnostic::new("BackendError", call.pos, why);
        if !call.types.is_empty()
            && !matches!(
                op,
                TensorOp::Shared(..) | TensorOp::SimtMin | TensorOp::SimtRound(_)
            )
        {
            return Err(error("GPU intrinsic does not take type arguments"));
        }
        let op = match op {
            TensorOp::CopyAsync => {
                let labels: &[&str] = if ids.len() == 5 {
                    &["dst", "src", "n", "barrier", "bytes"]
                } else {
                    &["dst", "src", "n"]
                };
                let args = bind_arguments(call.name, labels, call.arguments, ids, call.pos)?;
                let actual =
                    bind_arguments(call.name, labels, call.arguments, call.arguments, call.pos)?;
                if actual[0].access != Access::Mut
                    || actual[1..].iter().any(|a| a.access == Access::Mut)
                {
                    return Err(error("expected gpu.copy_async(mut dst, src, n)"));
                }
                let lane = self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(TensorOp::ThreadIdx(0)), vec![]),
                    call.pos,
                )?;
                let index = self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(TensorOp::GlobalIdx(0)), vec![]),
                    call.pos,
                )?;
                let mut operands = vec![args[0], lane, args[1], index, args[2]];
                if let [bar, bytes] = &args[3..] {
                    let Instruction::Literal(Value::I64(size @ 16..=8192)) =
                        self.original(*bytes).instruction
                    else {
                        return Err(error(
                            "copy_async transaction bytes must be a positive constant multiple of 16 up to 8192",
                        ));
                    };
                    if size % 16 != 0 {
                        return Err(error(
                            "copy_async transaction bytes must be a multiple of 16",
                        ));
                    }
                    operands.extend([*bar, *bytes]);
                }
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(TensorOp::CopyAsync), operands),
                    call.pos,
                );
            }
            TensorOp::CommitGroup if ids.is_empty() => TensorOp::CommitGroup,
            TensorOp::MBarrier(_) => {
                let id = bind_arguments(call.name, &["count"], call.arguments, ids, call.pos)?[0];
                let Instruction::Literal(Value::I64(n @ 1..=1024)) = self.original(id).instruction
                else {
                    return Err(error("mbarrier count must be a constant in 1..=1024"));
                };
                TensorOp::MBarrier(n as usize)
            }
            TensorOp::CommitGroup => return Err(error("gpu.commit_group takes no arguments")),
            TensorOp::WaitGroup(_) => {
                let n = bind_arguments(call.name, &["n"], call.arguments, ids, call.pos)?[0];
                let Instruction::Literal(Value::I64(n @ 0..=7)) = self.original(n).instruction
                else {
                    return Err(error("gpu.wait_group requires a constant in 0..=7"));
                };
                TensorOp::WaitGroup(n as usize)
            }
            TensorOp::SimtWiden | TensorOp::SimtRound(_) => {
                let op = if matches!(op, TensorOp::SimtRound(_)) {
                    let [item] = call.types else {
                        return Err(error("gpu.round_to requires BF16 or FP16"));
                    };
                    let ty = self.project.bound_type(
                        module,
                        item,
                        &self.type_arguments,
                        self.imports(),
                        call.pos,
                    )?;
                    if ty.float16().is_none() {
                        return Err(error("gpu.round_to requires BF16 or FP16"));
                    }
                    TensorOp::SimtRound(ty)
                } else {
                    TensorOp::SimtWiden
                };
                let args = bind_arguments(call.name, &["value"], call.arguments, ids, call.pos)?;
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(op), args),
                    call.pos,
                );
            }
            TensorOp::WarpSize | TensorOp::WarpId | TensorOp::LaneId => {
                if !ids.is_empty() {
                    return Err(error("warp coordinates take no arguments"));
                }
                op.clone()
            }
            TensorOp::WarpSum | TensorOp::BlockSum => {
                let args = bind_arguments(call.name, &["value"], call.arguments, ids, call.pos)?;
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(op.clone()), args),
                    call.pos,
                );
            }
            TensorOp::WarpPrefix(_) | TensorOp::BlockPrefix(_) => {
                let labels = if ids.len() == 1 {
                    &["value"][..]
                } else {
                    &["value", "exclusive"][..]
                };
                let mut args = bind_arguments(call.name, labels, call.arguments, ids, call.pos)?;
                let exclusive = if args.len() == 2 {
                    let Instruction::Literal(Value::Bool(flag)) =
                        self.original(args.pop().unwrap()).instruction
                    else {
                        return Err(error("prefix_sum requires a constant bool for exclusive"));
                    };
                    flag
                } else {
                    false
                };
                let scan = match op {
                    TensorOp::BlockPrefix(_) => TensorOp::BlockPrefix(exclusive),
                    _ => TensorOp::WarpPrefix(exclusive),
                };
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(scan), args),
                    call.pos,
                );
            }
            TensorOp::BlockBroadcast(_) => {
                let mut args = bind_arguments(
                    call.name,
                    &["value", "source"],
                    call.arguments,
                    ids,
                    call.pos,
                )?;
                let Instruction::Literal(Value::I64(source @ 0..=1023)) =
                    self.original(args.pop().unwrap()).instruction
                else {
                    return Err(error(
                        "block.broadcast source must be a constant in 0..1024",
                    ));
                };
                return self.push(
                    module,
                    Instruction::Apply(
                        Operator::Tensor(TensorOp::BlockBroadcast(source as u32)),
                        args,
                    ),
                    call.pos,
                );
            }
            TensorOp::WarpBroadcast(..)
            | TensorOp::ShuffleUp(..)
            | TensorOp::ShuffleDown(..)
            | TensorOp::ShuffleXor(..)
            | TensorOp::SyncWarp(_) => {
                let sync = matches!(op, TensorOp::SyncWarp(_));
                let broadcast = matches!(op, TensorOp::WarpBroadcast(..));
                let mut labels = if sync {
                    vec![]
                } else if broadcast {
                    vec!["value", "source"]
                } else {
                    vec!["value", "delta"]
                };
                let masked = ids.len() > labels.len();
                if masked {
                    labels.push("mask");
                }
                let mut args = bind_arguments(call.name, &labels, call.arguments, ids, call.pos)?;
                let constant = |id| match self.original(id).instruction {
                    Instruction::Literal(Value::I64(n)) => u32::try_from(n).ok(),
                    _ => None,
                };
                let mask = if masked {
                    constant(args.pop().unwrap())
                        .filter(|&v| v != 0)
                        .ok_or_else(|| error("warp mask must be a nonzero constant u32"))?
                } else {
                    0
                };
                let intrinsic = if sync {
                    TensorOp::SyncWarp(mask)
                } else {
                    let delta = constant(args.pop().unwrap())
                        .filter(|&d| d < WARP as u32)
                        .ok_or_else(|| {
                            error(if broadcast {
                                "broadcast source must be a constant in 0..32"
                            } else {
                                "shuffle delta must be a constant in 0..32"
                            })
                        })?;
                    match op {
                        TensorOp::WarpBroadcast(..) => TensorOp::WarpBroadcast(delta, mask),
                        TensorOp::ShuffleUp(..) => TensorOp::ShuffleUp(delta, mask),
                        TensorOp::ShuffleDown(..) => TensorOp::ShuffleDown(delta, mask),
                        _ => TensorOp::ShuffleXor(delta, mask),
                    }
                };
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(intrinsic), args),
                    call.pos,
                );
            }
            TensorOp::SimtMin => {
                if !call.types.is_empty() {
                    return Err(error(
                        "SIMT min accepts two i64 values without type arguments",
                    ));
                }
                let args = bind_arguments(call.name, &["a", "b"], call.arguments, ids, call.pos)?;
                return self.push(
                    module,
                    Instruction::Apply(Operator::Tensor(TensorOp::SimtMin), args),
                    call.pos,
                );
            }
            TensorOp::Shared(..) => {
                let [item, TypeName::Const(ConstLiteral::Integer(width))] = call.types else {
                    return Err(error("gpu.shared requires a type and constant width"));
                };
                let item = self.project.bound_type(
                    module,
                    item,
                    &self.type_arguments,
                    self.imports(),
                    call.pos,
                )?;
                if !ids.is_empty()
                    || !matches!(item, Ty::I64 | Ty::RustNumber(RustNumber::F32))
                    || !(1..=1024).contains(width)
                {
                    return Err(error("gpu.shared requires i64 or f32 and 1..=1024 slots"));
                }
                TensorOp::Shared(item, *width as usize)
            }
            TensorOp::Barrier if ids.is_empty() && call.types.is_empty() => TensorOp::Barrier,
            TensorOp::Barrier => return Err(error("gpu.barrier takes no arguments")),
            _ => {
                let axis = bind_arguments(call.name, &["axis"], call.arguments, ids, call.pos)?[0];
                let axis = match self.original(axis).instruction {
                    Instruction::Literal(Value::I64(axis @ 0..=2)) if call.types.is_empty() => {
                        axis as usize
                    }
                    _ => return Err(error("SIMT requires constant axis 0, 1 or 2")),
                };
                match op {
                    TensorOp::ParallelIndex if axis == 0 => TensorOp::GlobalIdx(0),
                    TensorOp::ParallelIndex => return Err(error("parallel.index requires axis 0")),
                    TensorOp::GlobalIdx(_) => TensorOp::GlobalIdx(axis),
                    TensorOp::ThreadIdx(_) => TensorOp::ThreadIdx(axis),
                    TensorOp::BlockIdx(_) => TensorOp::BlockIdx(axis),
                    TensorOp::BlockDim(_) => TensorOp::BlockDim(axis),
                    _ => unreachable!(),
                }
            }
        };
        self.push(
            module,
            Instruction::Apply(Operator::Tensor(op), vec![]),
            call.pos,
        )
    }

    pub(super) fn launch_simt(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("BackendError", pos, why);
        if self.tracing_tensor || !call.types.is_empty() {
            return Err(error(
                "gpu.launch requires a host call without type arguments",
            ));
        }
        let (&first, rest) = ids
            .split_first()
            .ok_or_else(|| error("gpu.launch needs a function"))?;
        if call.arguments[0].access == Access::Mut || call.arguments[0].label.is_some() {
            return Err(error(
                "gpu.launch expects the kernel as its first positional argument",
            ));
        }
        let (m, i) = self.tensor_function(first, pos, "BackendError")?;
        let f = &self.project.modules[m].file.functions[i];
        let count = f.parameters.len();
        if f.tile
            || f.is_async
            || f.return_origins.is_reference()
            || f.raises.is_some()
            || f.is_generic()
            || f.parameters.iter().any(|p| {
                p.default.is_some()
                    || (p.mutable && p.name == "_")
                    || matches!(
                        p.name,
                        "grid_dim"
                            | "block_dim"
                            | "shared_bytes"
                            | "device"
                            | "stream"
                            | "reference"
                            | "backend"
                    )
            })
        {
            return Err(error(
                "gpu.launch requires a synchronous kernel with axis bounds",
            ));
        }
        let mut labels: Vec<_> = f.parameters.iter().map(|p| p.name).collect();
        labels.extend(["grid_dim", "block_dim"]);
        let dynamic = call
            .arguments
            .iter()
            .any(|a| a.label == Some("shared_bytes"));
        let device = call.arguments.iter().any(|a| a.label == Some("device"));
        if dynamic {
            labels.push("shared_bytes");
        }
        if device {
            labels.push("device");
        }
        if call.arguments.iter().any(|a| a.label == Some("stream")) {
            labels.push("stream");
        }
        if call.arguments.iter().any(|a| a.label == Some("reference")) {
            labels.push("reference");
        }
        let explicit = call.arguments.iter().any(|a| a.label == Some("backend"));
        if explicit {
            labels.push("backend");
        }
        let kernel = Call {
            arguments: &call.arguments[1..],
            places: call.places.get(1..).unwrap_or_default(),
            ..call
        };
        let mut bound = bind_arguments(call.name, &labels, kernel.arguments, rest, pos)?;
        let arguments =
            bind_arguments(call.name, &labels, kernel.arguments, kernel.arguments, pos)?;
        if arguments[count..].iter().any(|a| a.access == Access::Mut) {
            return Err(error("gpu.launch options are read-only"));
        }
        let writes =
            self.mutable_arguments(module, kernel, &labels, &f.parameters, &bound, names)?;
        if explicit {
            labels.pop();
            if !matches!(&self.original(bound.pop().unwrap()).instruction,
                Instruction::Literal(Value::String(s)) if s.as_str() == "cute")
            {
                return Err(error("gpu.launch backend must be the literal \"cute\""));
            }
        }
        let reference = if labels.last() == Some(&"reference") {
            labels.pop();
            Some(bound.pop().unwrap())
        } else {
            None
        };
        let stream = if labels.last() == Some(&"stream") {
            let id = bound.pop().unwrap();
            self.check_stream(id, pos)?;
            Some(id)
        } else {
            None
        };
        let ordinal = if device {
            let Instruction::Literal(Value::String(device)) =
                &self.original(bound.pop().unwrap()).instruction
            else {
                return Err(error("gpu.launch requires a literal device cuda:N"));
            };
            device
                .strip_prefix("cuda:")
                .and_then(|n| n.parse::<i32>().ok())
                .filter(|&n| n >= 0 && format!("cuda:{n}") == device.as_str())
                .ok_or_else(|| error("gpu.launch requires device cuda:N"))?
        } else {
            -1
        };
        if explicit || f.body.iter().flat_map(|s| &s.expression).any(|(node, p)| {
            matches!(node, crate::parser::Expr::Call { name, .. } if matches!(
                self.target_with_imports(m, name, *p, None),
                Ok(Some(super::Target::Builtin(Operator::Tensor(TensorOp::TiledCopy | TensorOp::TiledMma))))
            ))
        }) {
            if dynamic || reference.is_some() || self.simt != Context::Host
            {
                return Err(error("CuTe launch does not support shared_bytes, capture or reference"));
            }
            let [(_, out, _)] = writes.as_slice() else {
                return Err(error("CuTe requires one mutable output"));
            };
            if !f.parameters.last().is_some_and(|p| p.mutable) {
                return Err(error("CuTe requires the mutable output last"));
            }
            let sig = self.cute_signature(FunctionId::Free(m, i), &bound, pos, ordinal)?;
            bound.truncate(count);
            bound.extend(stream);
            let result = self.push(module, Instruction::Apply(
                Operator::Tensor(TensorOp::LaunchCute(sig, ordinal)), bound), pos)?;
            self.write_reference(module, out, result, names, pos)?;
            return self.push(module, Instruction::Literal(Value::Null), pos);
        }
        let types: Vec<_> = bound.iter().map(|&id| self.steps[id].ty.clone()).collect();
        let mut sig = SimtSignature {
            definition: format!(
                "{}@{}:{}:{}",
                f.name, self.project.modules[m].artifact_source, f.pos.line, f.pos.column
            ),
            views: types[..count]
                .iter()
                .enumerate()
                .filter_map(|(i, ty)| {
                    matches!(ty.tensor_parts(), Some((TensorKind::View, _))).then_some(i)
                })
                .collect(),
            shared_max: if dynamic { 48 * 1024 } else { 0 },
            outputs: f
                .parameters
                .iter()
                .enumerate()
                .filter_map(|(i, p)| p.mutable.then_some(i))
                .collect(),
            ..Default::default()
        };
        TensorOp::simt_result_type(&types, &sig)
            .map_err(|why| Diagnostic::new("BackendError", pos, why))?;
        let mut checker = Compiler::new(self.project);
        checker.simt = Context::Device;
        checker.tracing_tensor = true;
        // Device indexing is always logical. Only the entry ABI and the
        // final address calculation need the physical map of each view.
        let mut logical = types[..count].to_vec();
        for &slot in &sig.views {
            let item = types[slot].tensor_parts().unwrap().1.clone();
            logical[slot] = TensorKind::Value.ty(item).expect("checked view element");
        }
        let (mut body, _) = checker.check_function_body(FunctionId::Free(m, i), &logical, false)?;
        #[cfg(feature = "analysis")]
        if let Some(hints) = &self.project.hints {
            if module == 0 && m == 0 {
                let mut facts = hints.borrow_mut();
                let callee = self.steps[first].pos;
                facts.targets.insert(callee, f.pos);
                facts.launches.insert(callee, self.launch_summary(f, &bound, ordinal));
            }
            // Reading a kernel needs its checked body, but no device IR.
            return self.push(module, Instruction::Literal(Value::Null), pos);
        }
        if !sig.views.is_empty()
            && (pipeline(&body) || matches!(self.simt, Context::Capture { .. }))
        {
            return Err(error(
                "gpu.capture and copy_async require layout.contiguous before launch",
            ));
        }
        let rank = types[count].array_parts().map_or(1, |(_, n)| n);
        let dimension = |id| match self.original(id).instruction {
            Instruction::Literal(Value::I64(n)) => usize::try_from(n).ok(),
            _ => None,
        };
        let dimensions = |id| match &self.original(id).instruction {
            Instruction::Apply(Operator::Construct(_), axes) if axes.len() == rank => axes
                .iter()
                .map(|&axis| dimension(axis))
                .collect::<Option<Vec<_>>>(),
            _ => dimension(id).map(|x| vec![x]),
        };
        let shape = dimensions(bound[count + 1]);
        if matches!(self.simt, Context::Capture { .. })
            && !matches!(shape.as_deref(), Some([1..=1024]))
        {
            return Err(error(
                "gpu.capture requires constant n, grid_dim and block_dim with a width in 1..=1024",
            ));
        }
        let cycle = cycle::Cycle::prepare(&mut body, pos)?;
        let (offsets, sums) = verify(
            &mut body,
            count,
            rank,
            shape.as_deref(),
            &mut sig,
            pos,
            cycle,
        )?;
        check_sums(self.project, &body, &sig, &sums)?;
        let mlir = crate::gpu::nvvm::lower(&body, &sig, rank, &offsets)?;
        // Keep the specialization used by the access proof as a runtime
        // binding check, even for kernels that need no warp instructions.
        if let Some([width @ 1..=1024]) = shape.as_deref() {
            sig.block_width = *width;
        }
        let cfg = &self.project.cfg;
        if pipeline(&body)
            || !sig.views.is_empty()
            || reference.is_some()
            || matches!(self.simt, Context::Capture { .. })
            || cfg.vc_report
            || cfg.vc != crate::cfg::VcMode::Z3WithoutNative
            || cfg.vc_input.is_some()
            || cfg.vc_output.is_some()
        {
            let mut accesses =
                access::Model::new(&body, &sig, shape.as_deref(), pos, ordinal, &mlir, cycle);
            accesses.sums = sums;
            if !sig.views.is_empty()
                && (cfg.vc_trace || cfg.vc_output.is_some() || cfg.vc_input.is_some())
            {
                accesses.binding_digest = Some(airr_proof_ir::vc::digest(
                    self.project.modules[module].source_text.as_bytes(),
                ));
            }
            accesses.grid_dim = dimensions(bound[count]);
            accesses.extents = sig.extents.iter().map(|&i| dimension(bound[i])).collect();
            if let Context::Capture { at, ordinal, node } = &mut self.simt {
                accesses.captured(*at, *ordinal, *node);
                *node += 1;
            }
            let numeric = reference
                .map(|id| self.result_formula(id, pos, &body, &sig))
                .transpose()?;
            accesses.check(self.project, &body, m, f.name, numeric.as_ref())?;
        }
        bound.extend(stream);
        let result = self.push(
            module,
            Instruction::Apply(Operator::Tensor(TensorOp::Simt(mlir, ordinal, sig)), bound),
            pos,
        )?;
        for (i, (_, out, _)) in writes.iter().enumerate() {
            let value = if writes.len() == 1 {
                result
            } else {
                self.push(
                    module,
                    Instruction::Apply(Operator::Field(i.to_string()), vec![result]),
                    pos,
                )?
            };
            self.write_reference(module, out, value, names, pos)?;
        }
        self.push(module, Instruction::Literal(Value::Null), pos)
    }
}

#[path = "simt_verify.rs"]
mod verification;
use verification::verify;
