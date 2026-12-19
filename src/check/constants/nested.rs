//! Read the enclosing constant at the point where a nested expression needs
//! its value. Never borrow an outer place or specialize on a loop's first trip.
use super::{
    Budget, Checked, Compiler, ConstLiteral, Diagnostic, Execution, Instruction, Interpreter, Locals,
    Position, Statement, Step, Terminator, Ty, Value, assert_const, check_block, index_steps,
    materializable, named_constant, validate_from,
};

// Only the declaration checker creates symbolic arguments in a const context.
// A concrete invocation must always select the arm and check its body.
pub(in crate::check) const DEFERRED: &str = "ConstArgumentRequired";

#[derive(Default)]
pub(in crate::check) struct Progress {
    pub(in crate::check) open_loop: Option<usize>,
    pub(super) origin: Option<(usize, Position)>,
    pub(super) base_depth: usize,
    pub(super) replay: Option<Box<super::recursion::Replay>>,
    // One immutable input for the entire strategy, including nested calls.
    pub(super) proof_hypotheses: Option<usize>,
    // Explicit const blocks run during specialization, before control flow
    // in the enclosing strategy has selected a branch.
    pub(super) nested_block: bool,
    prefix: Option<Box<Prefix>>,
}

#[derive(Default)]
struct Prefix {
    blocks: Vec<Vec<usize>>,
    state: Interpreter,
}

impl Progress {
    pub(super) fn start(&mut self, owner: usize, pos: Position, budget: Budget) {
        self.origin = Some((owner, pos));
        self.prefix
            .get_or_insert_with(Default::default)
            .state
            .budget = budget;
    }

    pub(super) fn budget(&self) -> Option<Budget> {
        self.origin?;
        Some(self.prefix.as_ref()?.state.budget.clone())
    }

    pub(super) fn into_parts(self, program: &Checked) -> (Vec<Vec<usize>>, Interpreter) {
        let mut prefix = self.prefix.unwrap_or_default();
        index_steps(
            &mut prefix.blocks,
            program.blocks.len(),
            &program.steps,
            prefix.state.values.len(),
        );
        (prefix.blocks, prefix.state)
    }
}

impl Interpreter {
    // The interpreter initializes unvisited registers to NULL. Only a
    // register of type Null can actually have that value.
    fn known(&self, steps: &[Step], id: usize) -> bool {
        steps[id].ty == Ty::Null || !matches!(self.values[id], Value::Null)
    }

    // Declarations and open loops have no concrete control-flow path yet.
    // A pure expression independent of their arguments can still be known.
    // Do not follow jumps, guess an argument or raise errors on a skipped path.
    fn fold_independent(&mut self, steps: &[Step], start: usize) {
        self.values.resize(steps.len(), Value::Null);
        for (id, step) in steps.iter().enumerate().skip(start) {
            if !self.known(steps, id)
                // A proof operation can assign a goal. Never speculate in an
                // unselected arm or execute an operation twice during folding.
                && !matches!(step.instruction, Instruction::BlockArgument(_) |
                    Instruction::Apply(super::Operator::ProofContext(..) |
                        super::Operator::ProofQuery(crate::value::GoalOp::Offload, _), _))
                && step
                    .instruction
                    .inputs()
                    .iter()
                    .all(|&i| self.known(steps, i))
                && let Ok(value) = self.step(id, step)
            {
                self.values[id] = value;
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::check) enum Purpose<'s, 'a> {
    Value,
    Assert,
    Select(&'s [(Option<ConstLiteral>, Vec<Statement<'a>>)]),
}

pub(super) struct Scope<'s, 'p, 'a> {
    parent: &'s mut Compiler<'p, 'a>,
    locals: &'s Locals,
    pub(super) purpose: Purpose<'s, 'a>,
}

impl<'a> Compiler<'_, 'a> {
    pub(in crate::check) fn nested_const(
        &mut self,
        owner: usize,
        body: &[Statement<'a>],
        purpose: Purpose<'_, 'a>,
        pos: Position,
        locals: &Locals,
    ) -> Result<Value, Diagnostic> {
        let project = self.project;
        let scope = Scope {
            parent: self,
            locals,
            purpose,
        };
        let Some(job) = check_block(project, owner, body, None, pos, Some(scope))? else {
            return Ok(Value::Null);
        };
        let source = &project.modules[owner].source;
        let value = project
            .constants
            .evaluate(job)
            .map_err(|e| e.in_file(source))?;
        if matches!(purpose, Purpose::Assert) {
            assert_const(value, pos).map_err(|mut e| {
                super::add_callers(&mut e.message, self.inline_site.as_deref());
                e.in_file(source)
            })?;
            return Ok(Value::Null);
        }
        Ok(value)
    }

    fn advance_const(&mut self, symbolic: bool) -> Result<(), Diagnostic> {
        let prefix = self
            .const_progress
            .prefix
            .get_or_insert_with(Default::default);
        let start = prefix.state.values.len();
        validate_from(&self.steps, start)?;
        index_steps(&mut prefix.blocks, self.blocks.len(), &self.steps, start);
        if !symbolic && let Some((owner, pos)) = self.const_progress.origin {
            prefix
                .state
                .run(
                    &self.steps,
                    &self.blocks,
                    &prefix.blocks,
                    Execution::Constant {
                        pos,
                        open_loop: self.const_progress.open_loop,
                        promote_at: None,
                    },
                )
                .map_err(|e| e.in_file(&self.project.modules[owner].source))?;
        }
        if symbolic || prefix.state.current != self.current {
            prefix.state.fold_independent(&self.steps, start);
        }
        Ok(())
    }

    pub(super) fn const_inputs(
        &mut self,
        ids: &[usize],
        pos: Position,
    ) -> Result<Vec<Value>, Diagnostic> {
        self.advance_const(false)?;
        let state = &self.const_progress.prefix.as_ref().unwrap().state;
        if self.const_progress.open_loop.is_some()
            || state.current != self.current
            || ids
                .iter()
                .any(|&id| !materializable(&self.steps[id].ty) || !state.known(&self.steps, id))
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "recursive const fn requires known inputs on a selected path; use const if or const match",
            ));
        }
        Ok(ids.iter().map(|&id| state.values[id].clone()).collect())
    }
}

impl Scope<'_, '_, '_> {
    pub(super) fn budget(&self) -> Option<Budget> {
        self.parent.const_progress.budget()
    }

    pub(super) fn bind(
        self,
        compiler: &mut Compiler<'_, '_>,
        owner: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let outer = self.locals;
        let parent = self.parent;
        compiler.const_progress.nested_block = true;
        compiler.const_progress.base_depth = parent.const_depth();
        let mut args = outer.const_args.clone();
        if parent.const_eval {
            if let Some(id) = parent.const_progress.proof_hypotheses {
                match &parent.steps[id].instruction {
                    Instruction::Literal(table) => {
                        let input =
                            compiler.push(owner, Instruction::Literal(table.clone()), pos)?;
                        compiler.const_progress.proof_hypotheses = Some(input);
                    }
                    Instruction::BlockArgument(_) => compiler.symbolic_hypotheses(owner, pos),
                    _ => return Err(Diagnostic::compiler("invalid proof context")),
                }
            }
            let symbolic = !parent.blocks[0].arguments.is_empty();
            let mut bindings = outer
                .values
                .iter()
                .filter(|(name, id)| {
                    !args.contains_key(*name)
                        && !outer.aliases.contains_key(*name)
                        && named_constant(name).is_none()
                        && super::Destination::Local.accepts(&parent.steps[**id].ty)
                })
                .map(|(name, &id)| (name, parent.original_id(id)))
                .collect::<Vec<_>>();
            // Stable input order lets equivalent specializations share code.
            bindings.sort_unstable_by_key(|(name, _)| *name);
            if bindings
                .iter()
                .any(|(_, id)| !matches!(parent.steps[*id].instruction, Instruction::Literal(_)))
            {
                parent.advance_const(symbolic)?;
            }
            for (name, id) in bindings {
                let step = &parent.steps[id];
                let value = if let Instruction::Literal(value) = &step.instruction {
                    value
                } else if let Some(prefix) = &parent.const_progress.prefix
                    && prefix.state.known(&parent.steps, id)
                {
                    &prefix.state.values[id]
                } else if symbolic {
                    let parameter = compiler.parameter(owner, step.ty.clone(), pos);
                    names.values.insert(name.clone(), parameter);
                    names.readonly.insert(name.clone());
                    continue;
                } else {
                    names.pending_constants.insert(name.clone());
                    continue;
                };
                args.insert(name.clone(), value.clone());
            }
            // Ordinary for items use a synthetic storage root. Diagnose the
            // source-level name without copying the reference into the child.
            for (name, place) in &outer.aliases {
                if place
                    .candidates()
                    .any(|path| names.pending_constants.contains(&path.root))
                {
                    names.pending_constants.insert(name.clone());
                }
            }
        }
        compiler.bind_const_args(owner, names, args, pos)?;
        // Even a hidden runtime name must shadow a same-named module constant.
        names.runtime_names.extend(
            outer
                .values
                .keys()
                .chain(outer.aliases.keys())
                .chain(outer.borrowing_closures.keys())
                .chain(&outer.runtime_names)
                .filter(|name| !names.values.contains_key(*name) && named_constant(name).is_none())
                .cloned(),
        );
        names
            .pending_constants
            .extend(outer.pending_constants.iter().cloned());
        Ok(())
    }
}

pub(super) fn depends_on_parameter(program: &Checked) -> bool {
    let parameters = &program.blocks[0].arguments;
    if parameters.is_empty() {
        return false;
    }
    let uses = |ids: &[usize]| ids.iter().any(|id| parameters.contains(id));
    uses(&program.outputs)
        || program.steps.iter().any(|s| uses(s.instruction.inputs()))
        || program.blocks.iter().any(|b| match &b.end {
            Some(Terminator::Branch { condition, .. }) => parameters.contains(condition),
            Some(Terminator::Jump { args, .. }) => uses(args),
            _ => false,
        })
}
