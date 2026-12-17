use super::{
    Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, Target, Ty, bind_arguments,
};
use crate::{
    modules::Item,
    parser::{Access, Argument},
    value::{ErrorSet, RecordType, ThreadOp},
};
use std::collections::HashSet;

impl Compiler<'_, '_> {
    fn parallel_pipeline(
        &mut self,
        module: usize,
        mut cursor: usize,
        pos: Position,
    ) -> Result<(usize, usize), Diagnostic> {
        let Item::Module(rayon) = self.project.std_item(&["rayon"], pos)? else {
            unreachable!()
        };
        let mut functions = vec![];
        while let Ty::Struct(s) = &self.steps[cursor].ty {
            if s.0.module != self.project.modules[rayon].identity {
                break;
            }
            let last = match &*s.0.name {
                "ParIter" => true,
                "ParMap" => false,
                _ => break,
            };
            if !last {
                let f = self.push(
                    module,
                    Instruction::Apply(Operator::Field("transform".into()), vec![cursor]),
                    pos,
                )?;
                self.parallel_shared(f, pos)?;
                functions.push(f);
            }
            cursor = self.push(
                module,
                Instruction::Apply(Operator::Field("source".into()), vec![cursor]),
                pos,
            )?;
            if last {
                functions.reverse();
                let ty = RecordType::tuple(
                    functions
                        .iter()
                        .map(|&id| self.steps[id].ty.clone())
                        .collect(),
                );
                let transforms = self.push(
                    module,
                    Instruction::Apply(Operator::Construct(ty), functions),
                    pos,
                )?;
                return Ok((cursor, transforms));
            }
        }
        Err(Diagnostic::new(
            "TypeError",
            pos,
            "expected a Rayon vector iterator",
        ))
    }

    fn parallel_shared(&self, id: usize, pos: Position) -> Result<(), Diagnostic> {
        self.check_sync(&self.steps[id].ty, pos)
    }

    pub(super) fn parallel_call(
        &mut self,
        module: usize,
        op: &ThreadOp,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "parallel operation infers its types",
            ));
        }
        if matches!(op, ThreadOp::Apply) {
            let ids = bind_arguments(call.name, &["functions", "x"], call.arguments, ids, pos)?;
            let Ty::Struct(s) = self.steps[ids[0]].ty.clone() else {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "expected a tuple of callbacks",
                ));
            };
            let mut x = ids[1];
            for field in &s.0.fields {
                let f = self.push(
                    module,
                    Instruction::Apply(Operator::Field(field.name.clone()), vec![ids[0]]),
                    pos,
                )?;
                x = self.invoke(
                    module,
                    f,
                    Call {
                        name: "map",
                        arguments: &[Argument::default()],
                        places: &[],
                        types: &[],
                        pos,
                    },
                    vec![x],
                    names,
                )?;
            }
            return Ok(x);
        }
        if matches!(op, ThreadOp::Fork(..)) {
            let ordered = bind_arguments(call.name, &["a", "b"], call.arguments, ids, pos)?;
            let mut jobs = vec![];
            let mut outputs = vec![];
            let mut errors = vec![];
            for &id in &ordered {
                let ty = self.steps[id].ty.clone();
                if !matches!(ty, Ty::Closure(_)) {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "rayon.join expects two functions",
                    ));
                }
                self.check_send(&ty, &mut HashSet::new(), pos)?;
                self.require_owner(id, pos, module);
                let (i, t, e) = self.worker_callback(module, ty, &[], pos)?;
                jobs.push(i);
                outputs.push(t);
                errors.extend(e.0);
            }
            errors.sort();
            errors.dedup();
            self.note_owners();
            return self.push(
                module,
                Instruction::Apply(
                    Operator::Thread(ThreadOp::Fork(
                        jobs[0],
                        jobs[1],
                        self.owner_scope(),
                        RecordType::tuple(outputs),
                        ErrorSet(errors),
                    )),
                    ordered,
                ),
                pos,
            );
        }
        let reduce = matches!(op, ThreadOp::Reduce(..));
        let labels: &[&str] = if reduce {
            &["self", "identity", "op"]
        } else {
            &["self"]
        };
        let ids = bind_arguments(call.name, labels, call.arguments, ids, pos)?;
        let (source, transforms) = self.parallel_pipeline(module, ids[0], pos)?;
        self.parallel_shared(source, pos)?;
        let mut args = vec![source, transforms];
        args.extend_from_slice(&ids[1..]);
        for &id in &ids[1..] {
            self.parallel_shared(id, pos)?;
        }
        let routine = if reduce { "reduce_chunk" } else { "map_chunk" };
        let Item::Module(rayon) = self.project.std_item(&["rayon"], pos)? else {
            unreachable!()
        };
        let item = self
            .project
            .resolve_item(rayon, routine, pos, None)?
            .ok_or_else(|| Diagnostic::compiler("missing Rayon chunk routine"))?;
        let f = self.function_value(module, Target::Item(item), pos)?;
        let params = args
            .iter()
            .map(|&id| (self.steps[id].ty.clone(), Access::Read))
            .collect::<Vec<_>>();
        let (job, output, mut effects) =
            self.worker_callback(module, self.steps[f].ty.clone(), &params, pos)?;
        let op = if reduce {
            let combine = ids[2];
            if !matches!(self.steps[combine].ty, Ty::Closure(_)) {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "reduce requires a binary function",
                ));
            }
            let (reducer, result, other) = self.worker_callback(
                module,
                self.steps[combine].ty.clone(),
                &[
                    (output.clone(), Access::Read),
                    (output.clone(), Access::Read),
                ],
                pos,
            )?;
            if result != output {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "reduce must return the accumulator type",
                ));
            }
            effects.0.extend(other.0);
            effects.0.sort();
            effects.0.dedup();
            ThreadOp::Reduce(job, reducer, output, effects)
        } else {
            let Ty::Vector(el) = output else {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "parallel collection requires a vector element",
                ));
            };
            ThreadOp::Collect(job, el, effects)
        };
        self.push(module, Instruction::Apply(Operator::Thread(op), args), pos)
    }
}
