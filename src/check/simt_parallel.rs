//! Check one element update once, with a synthetic extent and a tail guard.
//! The CPU consumes its scalar formula. CUDA consumes the same checked CFG.
use super::*;
use crate::value::{ParallelPlan, ParallelStep};

impl Compiler<'_, '_> {
    pub(in crate::check) fn parallel_guard(
        &mut self,
        module: usize,
        pos: Position,
        output: Ty,
    ) -> Result<usize, Diagnostic> {
        self.parameter(module, output, pos);
        let dim = self.parameter(module, Ty::I64, pos);
        let index = self.push(
            module,
            Instruction::Apply(Operator::Tensor(TensorOp::GlobalIdx(0)), vec![]),
            pos,
        )?;
        let active = self.push(
            module,
            Instruction::Apply(Operator::Lt, vec![index, dim]),
            pos,
        )?;
        let exit = self.new_block();
        self.require_condition(active, exit);
        Ok(exit)
    }

    pub(in crate::check) fn parallel_exit(
        &mut self,
        module: usize,
        pos: Position,
        result: usize,
        exit: usize,
    ) -> Result<usize, Diagnostic> {
        let ty = &self.steps[result].ty;
        if self.blocks.len() != 3
            || !(ty == &Ty::Null || ty.tuple_fields().is_some_and(|x| x.is_empty()))
        {
            return Err(Diagnostic::new(
                "BackendError",
                pos,
                "parallel.launch requires a straight-line task returning ()",
            ));
        }
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: exit,
            args: vec![],
        });
        self.current = exit;
        self.push(module, Instruction::Literal(Value::Null), pos)
    }

    pub(in crate::check) fn launch_parallel(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let error = |why| Diagnostic::new("BackendError", pos, why);
        let Some((&first, rest)) = ids.split_first() else {
            return Err(error("parallel.launch needs a function"));
        };
        if self.tracing_tensor
            || self.simt.device()
            || matches!(self.simt, Context::Capture { .. })
            || !call.types.is_empty()
            || call.arguments[0].access != Access::Read
            || call.arguments[0].label.is_some()
        {
            return Err(error(
                "parallel.launch requires a host call with a named task",
            ));
        }
        let (m, i) = self.tensor_function(first, pos, "BackendError")?;
        let f = &self.project.modules[m].file.functions[i];
        if f.tile
            || f.is_async
            || f.return_origins.is_reference()
            || f.raises.is_some()
            || f.is_generic()
            || f.parameters
                .iter()
                .any(|p| p.default.is_some() || matches!(p.name, "dim" | "device" | "_"))
        {
            return Err(error(
                "parallel.launch requires a synchronous task with named parameters",
            ));
        }
        let task = Call {
            arguments: &call.arguments[1..],
            places: call.places.get(1..).unwrap_or_default(),
            ..call
        };
        let mut labels: Vec<_> = f.parameters.iter().map(|p| p.name).collect();
        let count = labels.len();
        labels.extend(["dim", "device"]);
        let mut bound = bind_arguments(call.name, &labels, task.arguments, rest, pos)?;
        let args = bind_arguments(call.name, &labels, task.arguments, task.arguments, pos)?;
        if args[count..]
            .iter()
            .any(|a| a.access != Access::Read || a.label.is_none())
        {
            return Err(error(
                "parallel.launch requires named dim and device options",
            ));
        }
        let writes = self.mutable_arguments(module, task, &labels, &f.parameters, &bound, names)?;
        let [(_, out, _)] = writes.as_slice() else {
            return Err(error("parallel.launch requires one mut output"));
        };
        let output = f.parameters.iter().position(|p| p.mutable).unwrap();
        let device = bound.pop().unwrap();
        let Instruction::Literal(Value::String(s)) = &self.original(device).instruction else {
            return Err(error(
                "parallel.launch requires a literal device cpu or cuda:N",
            ));
        };
        let ordinal = if s.as_str() == "cpu" {
            None
        } else {
            Some(
                s.as_str()
                    .strip_prefix("cuda:")
                    .and_then(|n| n.parse::<i32>().ok())
                    .filter(|&n| n >= 0 && format!("cuda:{n}") == s.as_str())
                    .ok_or_else(|| error("parallel.launch requires device cpu or cuda:N"))?,
            )
        };
        let dim = bound[count];
        self.require_type(Some(Ty::I64), dim, pos, "parallel dimension")?;
        for id in &mut bound[..count] {
            if let Instruction::Literal(Value::F64(bits)) = self.original(*id).instruction {
                let n = f64::from_bits(bits);
                if !n.is_finite() || n != f64::from(n as f32) {
                    return Err(error("parallel scalar is not exactly representable in f32"));
                }
                *id = self.push(
                    module,
                    Instruction::Apply(
                        Operator::Tensor(TensorOp::SimtLiteral((n as f32).to_bits())),
                        vec![],
                    ),
                    pos,
                )?;
            }
        }
        let mut types: Vec<_> = bound[..count]
            .iter()
            .map(|&id| self.steps[id].ty.clone())
            .collect();
        ParallelPlan::check_types(&types, output)
            .map_err(|why| Diagnostic::new("BackendError", pos, why))?;
        let mut checker = Compiler::new(self.project);
        checker.simt = Context::Parallel;
        checker.tracing_tensor = true;
        let (mut body, _) = checker.check_function_body(FunctionId::Free(m, i), &types, false)?;
        #[cfg(feature = "analysis")]
        if self.project.hints.is_some() {
            return self.push(module, Instruction::Literal(Value::Null), pos);
        }
        // The old value is an immutable input. The output is a fresh
        // allocation seeded from it, including the unmodified suffix.
        split_output(&mut body, output, count)?;
        bound.insert(count, bound[output]);
        types.push(types[output].clone());
        let extent = match self.original(dim).instruction {
            Instruction::Literal(Value::I64(n)) => Some(
                usize::try_from(n).map_err(|_| error("parallel dimension must be nonnegative"))?,
            ),
            _ => None,
        };
        let width = if extent.is_some_and(|n| n <= 8) {
            8
        } else {
            128
        };
        let mut sig = SimtSignature {
            definition: format!(
                "{}@{}:{}:{}",
                f.name, self.project.modules[m].artifact_source, f.pos.line, f.pos.column
            ),
            outputs: vec![count],
            ..Default::default()
        };
        let (offsets, sums) = verify(&mut body, count + 2, 1, Some(&[width]), &mut sig, pos, None)?;
        sig.block_width = width;
        check_sums(self.project, &body, &sig, &sums)?;
        let plan = scalar_plan(&body, count, pos)?;
        plan.check(&types)
            .map_err(|why| Diagnostic::new("BackendError", pos, why))?;
        let op = if let Some(ordinal) = ordinal {
            let mlir = crate::gpu::nvvm::lower(&body, &sig, 1, &offsets)?;
            let grid = extent.map(|n| n.div_ceil(width));
            let block = [width];
            let mut accesses =
                access::Model::new(&body, &sig, Some(&block), pos, ordinal, &mlir, None);
            accesses.sums = sums;
            accesses.extents = vec![extent];
            accesses.grid_dim = grid.map(|n| vec![n]);
            accesses.check(self.project, &body, m, f.name, None)?;
            let grid = match grid {
                Some(n) => Instruction::Literal(Value::I64(n as i64)),
                None => {
                    Instruction::Apply(Operator::Tensor(TensorOp::ParallelGrid(width)), vec![dim])
                }
            };
            bound.push(self.push(module, grid, pos)?);
            bound.push(self.push(module, Instruction::Literal(Value::I64(width as i64)), pos)?);
            TensorOp::Simt(mlir, ordinal, sig)
        } else {
            TensorOp::Parallel(plan)
        };
        let result = self.push(module, Instruction::Apply(Operator::Tensor(op), bound), pos)?;
        self.write_reference(module, out, result, names, pos)?;
        self.push(module, Instruction::Literal(Value::Null), pos)
    }
}

fn split_output(body: &mut Checked, source: usize, dest: usize) -> Result<(), Diagnostic> {
    let params = &body.blocks[0].arguments;
    let mut written = false;
    for id in 0..body.steps.len() {
        let s = &body.steps[id];
        match &s.instruction {
            Instruction::Apply(Operator::Tensor(TensorOp::SimtStore), args) => {
                if origin(&body.steps, args[0]) != params[source] || written {
                    return Err(
                        s.simt_error("parallel task requires a single store to the mut output")
                    );
                }
                written = true;
                let mut args = args.clone();
                args[0] = params[dest];
                body.steps[id].instruction =
                    Instruction::Apply(Operator::Tensor(TensorOp::SimtStore), args);
            }
            Instruction::Apply(Operator::Tensor(TensorOp::SimtLoad), args) => {
                if written && origin(&body.steps, args[0]) == params[source] {
                    return Err(
                        s.simt_error("cannot read the updated value after the parallel store")
                    );
                }
            }
            Instruction::BlockArgument(_)
            | Instruction::Alias(_)
            | Instruction::Literal(_)
            | Instruction::Apply(
                Operator::Lt
                | Operator::Add
                | Operator::Sub
                | Operator::Mul
                | Operator::Tensor(TensorOp::GlobalIdx(0) | TensorOp::SimtLiteral(_)),
                _,
            ) => (),
            Instruction::Apply(Operator::Construct(r), args) if r.is_tuple() && args.is_empty() => {
                ()
            }
            _ => return Err(s.simt_error("unsupported operation in parallel task")),
        }
    }
    Ok(())
}

fn scalar_plan(body: &Checked, output: usize, pos: Position) -> Result<ParallelPlan, Diagnostic> {
    use airr_proof_ir::vc::gpu::Op;
    let fail = || {
        Diagnostic::new(
            "BackendError",
            pos,
            "parallel.launch requires one f32 expression per output",
        )
    };
    let mut stores = body.steps.iter().filter_map(|s| match &s.instruction {
        Instruction::Apply(Operator::Tensor(TensorOp::SimtStore), args) => Some(args[2]),
        _ => None,
    });
    let root = stores.next().ok_or_else(fail)?;
    if stores.next().is_some() {
        return Err(fail());
    }
    let f = formula::extract(body, &[root], None)?;
    let steps = f
        .nodes
        .iter()
        .map(|node| {
            Ok(match (node.op, node.operands.as_slice()) {
                (Op::Input(p), []) => ParallelStep::Input(p),
                (Op::Bits(bits), []) => ParallelStep::Bits(bits),
                (Op::Add, &[x, y]) => ParallelStep::Add(x, y),
                (Op::Sub, &[x, y]) => ParallelStep::Sub(x, y),
                (Op::Mul, &[x, y]) => ParallelStep::Mul(x, y),
                _ => return Err(fail()),
            })
        })
        .collect::<Result<_, _>>()?;
    Ok(ParallelPlan {
        steps,
        result: f.results[0],
        output,
    })
}
