//! A recursive edge suspends specialization until its concrete child returns.
//! Keep only arguments and completed children on the heap. No checker, Rust
//! stack frame or generated program stays live per level of the recursion.
use super::{
    Budget, Compiler, Diagnostic, Instruction, Locals, Position, Project, Ty, Value, exceeded,
    materializable, prepare,
};
use crate::check::{Argument, Call, FunctionId, InlineSite};
use std::{collections::HashMap, rc::Rc};

struct Request {
    definition: FunctionId,
    module: usize,
    pos: Position,
    depth: usize,
    args: Vec<Value>,
}

// Keep memo keys small and immutable. Floating point bits distinguish signed
// zeros and preserve NaN payloads, just as on the compiled path.
#[derive(PartialEq, Eq, Hash)]
struct MemoKey {
    definition: FunctionId,
    depth: usize,
    args: Vec<Scalar>,
}

#[derive(PartialEq, Eq, Hash)]
enum Scalar {
    I64(i64),
    Usize(usize),
    I32(i32),
    U8(u8),
    Bool(bool),
    F64(u64),
    Text(crate::value::Text),
    Null,
}

impl Request {
    fn key(&self) -> Option<MemoKey> {
        if self.args.len() > 16 {
            return None;
        }
        let args = self
            .args
            .iter()
            .map(|arg| {
                Some(match arg {
                    Value::I64(n) => Scalar::I64(*n),
                    Value::Usize(n) => Scalar::Usize(*n),
                    Value::I32(n) => Scalar::I32(*n),
                    Value::U8(n) => Scalar::U8(*n),
                    Value::Bool(b) => Scalar::Bool(*b),
                    Value::F64(bits) => Scalar::F64(*bits),
                    Value::String(s) => Scalar::Text(s.clone()),
                    Value::Null => Scalar::Null,
                    _ => return None,
                })
            })
            .collect::<Option<_>>()?;
        Some(MemoKey {
            definition: self.definition,
            depth: self.depth,
            args,
        })
    }
}

struct Frame {
    call: Request,
    completed: Vec<Value>,
    paid: usize,
    initial: usize,
}

impl Frame {
    fn new(call: Request, budget: &Budget) -> Self {
        Self {
            call,
            completed: vec![],
            paid: 0,
            initial: budget.remaining.get(),
        }
    }
}

pub(super) struct Replay {
    completed: Vec<Value>,
    next: usize,
    pending: Option<Request>,
}

const SUSPEND: &str = "ConstCallPending";

impl Compiler<'_, '_> {
    pub(super) fn const_depth(&self) -> usize {
        self.const_progress.base_depth
            + self
                .calls
                .iter()
                .filter_map(|call| call.function)
                .filter(|&id| self.project.function(id).1.const_only)
                .count()
    }

    pub(in crate::check) fn check_const_depth(
        &self,
        module: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let limit = self.project.constants.limits.max_depth;
        if self.const_progress.origin.is_some() && self.const_depth() >= limit {
            return Err(exceeded(pos, "const fn call depth", "max_depth", limit)
                .in_file(&self.project.modules[module].source));
        }
        Ok(())
    }

    pub(in crate::check) fn recursive_const(
        &mut self,
        module: usize,
        definition: FunctionId,
        ids: &[usize],
        output: Option<&Ty>,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let (owner, f) = self.project.function(definition);
        if !matches!(definition, FunctionId::Free(..))
            || f.is_generic()
            || f.parameters.iter().any(|p| p.mutable || p.reference)
            || !output.is_some_and(materializable)
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "recursive const fn requires a concrete free function with by-value arguments and an explicit const result type",
            ));
        }
        let Some(budget) = self.const_progress.budget() else {
            // Validate the rest of the declaration without executing it.
            return Ok(self.parameter(owner, output.unwrap().clone(), pos));
        };
        budget.charge(1, pos)?;
        if let Some(replay) = &mut self.const_progress.replay
            && let Some(value) = replay.completed.get(replay.next).cloned()
        {
            replay.next += 1;
            return self.push(module, Instruction::Literal(value), pos);
        }
        let request = Request {
            definition,
            module,
            pos,
            depth: self.const_depth(),
            args: self.const_inputs(ids, pos)?,
        };
        if let Some(replay) = &mut self.const_progress.replay {
            replay.pending = Some(request);
            return Err(Diagnostic::new(
                SUSPEND,
                pos,
                "waiting for recursive constant",
            ));
        }
        let caller = self
            .inline_site
            .as_ref()
            .and_then(|site| site.parent.clone());
        let value = evaluate(self.project, request, budget, caller)?;
        self.push(module, Instruction::Literal(value), pos)
    }
}

fn evaluate(
    project: &Project<'_>,
    root: Request,
    budget: Budget,
    caller: Option<Rc<InlineSite>>,
) -> Result<Value, Diagnostic> {
    let mut stack = vec![Frame::new(root, &budget)];
    // Branching recursion can reach the same subproblem repeatedly. Include
    // depth in the key and charge the full subtree even for a cache hit.
    let mut memo: HashMap<MemoKey, (Value, usize)> = HashMap::new();
    loop {
        let frame = stack.last_mut().unwrap();
        let call = &frame.call;
        let (owner, f) = project.function(call.definition);
        // Specializing a suspended frame again replays its pure prefix. Credit
        // just that prefix, never any work done in a child frame.
        let available = budget.remaining.get() + frame.paid;
        budget.remaining.set(available);
        let mut compiler = Compiler::new(project);
        compiler.const_eval = true;
        compiler.const_progress.start(owner, f.pos, budget.clone());
        compiler.const_progress.base_depth = call.depth;
        compiler.const_progress.replay = Some(Box::new(Replay {
            completed: std::mem::take(&mut frame.completed),
            next: 0,
            pending: None,
        }));
        compiler.inline_site = caller.clone();
        let mut names = Locals::default();
        let ids = call
            .args
            .iter()
            .map(|arg| compiler.push(call.module, Instruction::Literal(arg.clone()), call.pos))
            .collect::<Result<Vec<_>, _>>()?;
        let result = compiler.call_function(
            call.module,
            call.definition,
            None,
            Call {
                name: f.name,
                arguments: &vec![Argument::default(); ids.len()],
                places: &[],
                types: &[],
                pos: call.pos,
            },
            ids,
            &mut names,
        );
        let replay = compiler.const_progress.replay.take().unwrap();
        if let Some(child) = replay.pending
            && matches!(&result, Err(e) if e.kind == SUSPEND)
        {
            frame.paid = available - budget.remaining.get();
            frame.completed = replay.completed;
            if !memo.is_empty()
                && let Some(key) = child.key()
                && let Some((value, cost)) = memo.get(&key)
                && *cost <= budget.remaining.get()
            {
                budget.charge(*cost, child.pos)?;
                frame.completed.push(value.clone());
            } else {
                stack.push(Frame::new(child, &budget));
            }
            continue;
        }
        let source = &project.modules[owner].source;
        let finish = || {
            let program = compiler.finish(result?, 0, &names)?;
            let job = prepare(program, f.pos, compiler.const_progress, project.cfg.editor || project.cfg.resident)?;
            project.constants.compiled.borrow_mut().evaluate(job)
        };
        let value = finish().map_err(|e| e.in_file(source))?;
        let frame = stack.pop().unwrap();
        let Some(parent) = stack.last_mut() else {
            return Ok(value);
        };
        if memo.len() < 512
            && !matches!(
                value,
                Value::Struct(..) | Value::Variant(..) | Value::Vector(..) | Value::Hash(..)
            )
            && let Some(key) = frame.call.key()
        {
            memo.insert(key, (value.clone(), frame.initial - budget.remaining.get()));
        }
        parent.completed.push(value);
    }
}
