//! Pair each store with an independent scalar reference. Only the checked
//! kernel executes. Reference parameters correspond to read-only operands,
//! in declaration order, omitting the launch extent.
use super::*;
use airr_proof_ir::vc::gpu::{Format, Formula, Node, Op, Target};
use std::collections::BTreeMap;

fn error(pos: Position, why: &str) -> Diagnostic {
    Diagnostic::new("VerificationError", pos, why)
}

fn format(ty: &Ty) -> Option<Format> {
    match ty {
        Ty::RustNumber(RustNumber::F32) => Some(Format::F32),
        ty => match ty.float16()? {
            "bf16" => Some(Format::BF16),
            "f16" => Some(Format::FP16),
            _ => None,
        },
    }
}

pub(super) fn extract(
    body: &Checked,
    roots: &[usize],
    reference: Option<&[usize]>,
) -> Result<Formula, Diagnostic> {
    let mut f = Formula::default();
    let mut ids = vec![None; body.steps.len()];
    let params = &body.blocks[0].arguments;
    for (operation, s) in body.steps.iter().enumerate() {
        let fail = || {
            error(
                s.pos,
                "GPU result requires a straight-line floating-point formula",
            )
            .in_file(&s.source)
        };
        let (op, args): (_, &[usize]) = match &s.instruction {
            Instruction::Alias(src) => {
                ids[operation] = ids[*src];
                continue;
            }
            Instruction::BlockArgument(i) if reference.is_some() => {
                (Op::Input(reference.unwrap()[*i]), &[])
            }
            Instruction::BlockArgument(i)
                if format(&s.ty).is_some() && params.get(*i) == Some(&operation) =>
            {
                (Op::Input(*i), &[])
            }
            Instruction::Apply(Operator::Tensor(TensorOp::SimtLoad), args)
                if reference.is_none() =>
            {
                let base = origin(&body.steps, args[0]);
                let p = params.iter().position(|&id| id == base).ok_or_else(fail)?;
                (Op::Input(p), &[])
            }
            Instruction::Apply(Operator::Tensor(TensorOp::SimtLiteral(bits)), _) => {
                (Op::Bits(*bits), &[])
            }
            Instruction::Apply(Operator::Tensor(TensorOp::SimtRound(_)), args) => {
                (Op::RoundEven, args)
            }
            Instruction::Apply(Operator::Tensor(TensorOp::SimtWiden), args) => (Op::Widen, args),
            Instruction::Apply(op @ (Operator::Add | Operator::Sub | Operator::Mul), args)
                if format(&s.ty).is_some() =>
            {
                (
                    match op {
                        Operator::Add => Op::Add,
                        Operator::Sub => Op::Sub,
                        _ => Op::Mul,
                    },
                    args,
                )
            }
            Instruction::Apply(Operator::Construct(record), _) if record.is_tuple() => continue,
            _ if reference.is_none() => continue,
            _ => return Err(fail()),
        };
        let operands = args
            .iter()
            .map(|&a| ids[a].ok_or_else(fail))
            .collect::<Result<_, _>>()?;
        ids[operation] = Some(f.nodes.len());
        f.nodes.push(Node {
            operation,
            op,
            dtype: format(&s.ty).ok_or_else(fail)?,
            operands,
        });
    }
    for &root in roots {
        f.results.push(
            ids[root]
                .ok_or_else(|| error(body.steps[root].pos, "unsupported GPU result formula"))?,
        );
    }
    Ok(f)
}

impl Compiler<'_, '_> {
    pub(super) fn result_formula(
        &self,
        id: usize,
        pos: Position,
        body: &Checked,
        sig: &SimtSignature,
    ) -> Result<Target, Diagnostic> {
        let (owner, index) = self.tensor_function(id, pos, "VerificationError")?;
        let function = FunctionId::Free(owner, index);
        let f = self.project.function(function).1;
        let mut inputs = BTreeMap::new();
        let mut types = vec![];
        let params = &body.blocks[0].arguments;
        for (i, &id) in params.iter().enumerate() {
            if sig.extents.contains(&i) || sig.outputs.contains(&i) {
                continue;
            }
            let t = &body.steps[id].ty;
            let item = t.tensor_parts().map_or(t, |(_, x)| x);
            types.push(item.clone());
            inputs.insert(
                i,
                format(item)
                    .ok_or_else(|| error(pos, "GPU reference expects f32, BF16 or FP16 inputs"))?,
            );
        }
        if f.is_async
            || f.tile
            || f.is_generic()
            || f.raises.is_some()
            || f.return_origins.is_reference()
            || f.parameters.len() != types.len()
            || f.parameters
                .iter()
                .any(|p| p.mutable || p.default.is_some())
        {
            return Err(error(
                pos,
                "GPU reference requires one scalar per read-only input, excluding the extent",
            ));
        }
        let mut checker = Compiler::new(self.project);
        checker.simt = Context::Device;
        checker.tracing_tensor = true;
        let (reference, _) = checker.check_function_body(function, &types, false)?;
        if reference.blocks.len() != 1 {
            return Err(error(
                pos,
                "GPU reference must be a straight-line scalar function",
            ));
        }
        let result = origin(&reference.steps, reference.outputs[0]);
        let results = match &reference.steps[result].instruction {
            Instruction::Apply(Operator::Construct(r), args) if r.is_tuple() => args.as_slice(),
            _ => std::slice::from_ref(&result),
        };
        let mut roots = vec![];
        let mut stores = vec![];
        for &p in &sig.outputs {
            let mut candidates = body.steps.iter().enumerate().filter_map(|(id, s)| {
                if let Instruction::Apply(Operator::Tensor(TensorOp::SimtStore), args) =
                    &s.instruction
                    && origin(&body.steps, args[0]) == params[p]
                {
                    Some((id, args[2]))
                } else {
                    None
                }
            });
            let fail = || {
                error(
                    pos,
                    "GPU reference needs a single floating-point store per output",
                )
            };
            let (store, value) = candidates.next().ok_or_else(fail)?;
            if candidates.next().is_some() {
                return Err(fail());
            }
            stores.push((store, p, format(&body.steps[value].ty).ok_or_else(fail)?));
            roots.push(value);
        }
        let order: Vec<_> = inputs.keys().copied().collect();
        Ok(Target {
            inputs,
            stores,
            device: extract(body, &roots, None)?,
            reference: extract(&reference, results, Some(&order))?,
        })
    }
}
