use super::{
    Checked, Compiler, Diagnostic, Expr, Instruction, LastUses, Locals, Operator, Position,
    Project, Statement, Step, Terminator, Ty, Value, Values, bindings::Bindings, named_constant,
};
use crate::modules::Comptime;
use crate::parser::{ConstLiteral, Function, TypeName};
pub(super) use crate::with_stack;
use indexmap::IndexMap;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use std::time::Instant;

#[cfg(feature = "compiler")]
mod compiled;
mod containers;
mod nested;
mod proof;
pub(super) use proof::is_handle as is_proof_handle;
#[cfg(feature = "compiler")]
pub(crate) use proof::prove_target;
pub(crate) use proof::validate_proofs;
mod recursion;
mod script;
pub(crate) use script::interpret;
mod values;
pub(super) use nested::{DEFERRED, Progress, Purpose};
use values::{Destination, materializable};

/// Owned payloads that can be reconstructed without a live runtime handle.
pub(crate) fn owns_constant_data(ty: &Ty) -> bool {
    ty.owns_resources() && materializable(ty)
}

type Key = (usize, usize);

enum Goal {
    Named(usize, Ty),
    Assert(Position),
}

struct Pending {
    owner: usize,
    goal: Goal,
    job: Evaluation,
}

struct Evaluation {
    program: Checked,
    blocks: Vec<Vec<usize>>,
    pos: Position,
    state: Interpreter,
    #[cfg(feature = "compiler")]
    native: Option<compiled::Native>,
}

#[derive(Default)]
pub(crate) struct Constants {
    limits: Comptime,
    #[cfg(all(feature = "compiler", target_os = "linux"))]
    workers: Rc<proof::Workers>,
    values: RefCell<HashMap<Key, Value>>,
    resolving: RefCell<Vec<Key>>,
    active: RefCell<Vec<(usize, Position)>>,
    // At most one checked standard strategy per source project.
    search_program: RefCell<Option<proof::SearchProgram>>,
    // Contract checking may need a theorem before the declaration pass.
    // Only the current project's kernel solutions can cross that boundary.
    contract_theorems: RefCell<HashMap<Key, Box<airr_proof_ir::Solution>>>,
    #[cfg(feature = "compiler")]
    compiled: RefCell<compiled::Cache>,
    pending: RefCell<Vec<Pending>>,
}

impl Constants {
    pub(crate) fn new(limits: Comptime, _cfg: &crate::cfg::Cfg) -> Self {
        Self {
            limits,
            #[cfg(all(feature = "compiler", target_os = "linux"))]
            workers: Rc::new(proof::Workers::new(_cfg)),
            #[cfg(feature = "compiler")]
            compiled: RefCell::new(compiled::Cache::new(limits.timeout)),
            ..Self::default()
        }
    }

    pub(crate) fn get(&self, key: &Key) -> Option<Value> {
        self.values.borrow().get(key).cloned()
    }

    fn evaluate(&self, mut job: Evaluation) -> Result<Value, Diagnostic> {
        #[cfg(feature = "compiler")]
        if job.native.is_some() {
            return self.compiled.borrow_mut().evaluate(job);
        }
        job.state
            .finish(&job.program, &job.blocks, job.pos, None)?
            .ok_or_else(|| Diagnostic::compiler("unexpected pause in const evaluation"))
    }

    pub(super) fn is_empty(&self) -> bool {
        self.values.borrow().is_empty()
            && self.pending.borrow().is_empty()
            && self.active.borrow().is_empty()
    }
}

// Evaluate even unused definitions, before any script setup or test discovery.
pub(crate) fn evaluate_constants(project: &Project<'_>) -> Result<(), Diagnostic> {
    for owner in 0..project.modules.len() {
        let result = check_module(project, owner);
        // A failure in an earlier initializer takes precedence over a
        // later error, even if the latter was found during checking.
        flush(project)?;
        result?;
    }
    Ok(())
}

fn check_module(project: &Project<'_>, owner: usize) -> Result<(), Diagnostic> {
    let file = &project.modules[owner].file;
    for index in 0..file.constants.len() {
        define(project, owner, index)?;
    }
    for (condition, pos) in &file.assertions {
        if let Some(job) = check_block(
            project,
            owner,
            std::slice::from_ref(condition),
            None,
            *pos,
            None,
        )? {
            submit(project, owner, Goal::Assert(*pos), job)?;
        }
    }
    Ok(())
}

// Dependencies (including array lengths) require a concrete value now.
// Only the ordered walk above can continue without consuming a result.
pub(crate) fn named(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<Value, Diagnostic> {
    let key = (owner, index);
    define(project, owner, index)?;
    if let Some(value) = project.constants.get(&key) {
        return Ok(value);
    }
    flush(project)?;
    Ok(project.constants.get(&key).expect("evaluated initializer"))
}

fn submit(
    project: &Project<'_>,
    owner: usize,
    goal: Goal,
    job: Evaluation,
) -> Result<(), Diagnostic> {
    let item = Pending { owner, goal, job };
    #[cfg(feature = "compiler")]
    if project.constants.compiled.borrow().needs_compile(&item.job) {
        let pending = &project.constants.pending;
        pending.borrow_mut().push(item);
        if pending.borrow().len() >= compiled::BATCH_SIZE {
            flush(project)?;
        }
        return Ok(());
    }
    item.run(project)
}

fn flush(project: &Project<'_>) -> Result<(), Diagnostic> {
    let items = std::mem::take(&mut *project.constants.pending.borrow_mut());
    if items.is_empty() {
        return Ok(());
    }
    #[cfg(feature = "compiler")]
    project
        .constants
        .compiled
        .borrow_mut()
        .compile_batch(items.iter().map(|p| &p.job))?;
    for item in items {
        item.run(project)?;
    }
    Ok(())
}

impl Pending {
    fn run(self, project: &Project<'_>) -> Result<(), Diagnostic> {
        let source = &project.modules[self.owner].source;
        let value = project
            .constants
            .evaluate(self.job)
            .map_err(|e| e.in_file(source))?;
        match self.goal {
            Goal::Named(index, ty) => store(project, (self.owner, index), ty, value),
            Goal::Assert(pos) => assert_const(value, pos).map_err(|e| e.in_file(source)),
        }
    }
}

fn store(project: &Project<'_>, key: Key, ty: Ty, value: Value) -> Result<(), Diagnostic> {
    let actual = value.ty();
    if let Ty::Struct(record) = &ty
        && let Some(tests) = project.refinement(&ty)
        && actual == record.0.fields[0].ty
    {
        let module = &project.modules[key.0];
        let item = &module.file.constants[key.1];
        super::refinements::verify(project, record, tests, &value, item.pos)
            .map_err(|e| e.in_file(&module.source))?;
        project
            .constants
            .values
            .borrow_mut()
            .insert(key, Value::Struct(record.clone(), Values(vec![value])));
        return Ok(());
    }
    if actual != ty {
        let module = &project.modules[key.0];
        let item = &module.file.constants[key.1];
        let kind = match (ty.array_parts(), actual.array_parts()) {
            (Some((_, m)), Some((_, n))) if m != n => "ShapeError",
            _ => "TypeError",
        };
        return Err(Diagnostic::new(
            kind,
            item.pos,
            format!("const {} expects {ty:?}, received {actual:?}", item.name),
        )
        .in_file(&module.source));
    }
    project.constants.values.borrow_mut().insert(key, value);
    Ok(())
}

fn define(project: &Project<'_>, owner: usize, index: usize) -> Result<(), Diagnostic> {
    let key = (owner, index);
    let constants = &project.constants;
    if constants.values.borrow().contains_key(&key)
        || constants
            .pending
            .borrow()
            .iter()
            .any(|p| p.owner == owner && matches!(p.goal, Goal::Named(i, _) if i == index))
    {
        return Ok(());
    }
    let module = &project.modules[owner];
    let item = &module.file.constants[index];
    // A type can itself depend on another constant through an array length,
    // before block evaluation has begun.
    let resolving = &project.constants.resolving;
    if resolving.borrow().contains(&key) {
        return Err(
            Diagnostic::new("TypeError", item.pos, "cyclic constant dependency")
                .in_file(&module.source),
        );
    }
    let limit = constants.limits.max_dependencies;
    if resolving.borrow().len() >= limit {
        return Err(exceeded(
            item.pos,
            "constant dependency depth",
            "max_dependencies",
            limit,
        )
        .in_file(&module.source));
    }
    let evaluate = || {
        if named_constant(item.name).is_some() {
            return Err(Diagnostic::new(
                "NameError",
                item.pos,
                format!("{} is read-only", item.name),
            ));
        }
        let ty = project.resolve_type(owner, &item.ty, item.pos, None)?;
        // Resolve flat dependencies before opening another checker. This keeps
        // long forward chains cheap without inspecting unselected branches.
        let flat = item.expression.iter().all(|(node, _)| {
            matches!(
                node,
                Expr::Number { .. } | Expr::Usize(_) | Expr::Name(_) | Expr::Binary(_)
            )
        });
        if flat {
            for (expr, pos) in &item.expression {
                if let Expr::Name(name) = expr
                    && named_constant(name).is_none()
                    && let Some(super::Item::Constant(m, i)) =
                        project.resolve_item(owner, name, *pos, None)?
                {
                    named(project, m, i)?;
                }
            }
        }
        let mut expression = item.expression.clone();
        // Keep the existing usize context for unsuffixed arithmetic literals.
        if ty == Ty::Usize && flat {
            for (node, _) in &mut expression {
                if let Expr::Number {
                    digits,
                    negative: false,
                } = node
                    && !digits.contains(['.', 'e', 'E'])
                {
                    *node = Expr::Usize(digits);
                }
            }
        }
        let mut body = [Statement::from_expression(expression)];
        if ty == Ty::Nat && flat {
            body[0].annotation = Some(item.ty.clone());
        }
        let initializer = match body[0].expression.as_slice() {
            [
                (
                    Expr::Const {
                        body,
                        assertion: false,
                    },
                    _,
                ),
            ] => body.as_slice(),
            _ => body.as_slice(),
        };
        let Some(job) = check_block(project, owner, initializer, Some(&ty), item.pos, None)? else {
            return store(project, key, ty, Value::Null);
        };
        submit(project, owner, Goal::Named(index, ty), job)
    };
    resolving.borrow_mut().push(key);
    let result = with_stack(evaluate);
    resolving.borrow_mut().pop();
    result.map_err(|e| e.in_file(&module.source))
}

fn assert_const(value: Value, pos: Position) -> Result<(), Diagnostic> {
    match value {
        Value::Bool(true) => Ok(()),
        Value::Bool(false) => Err(Diagnostic::new(
            "AssertionError",
            pos,
            "const assertion failed",
        )),
        _ => Err(Diagnostic::new(
            "TypeError",
            pos,
            "const assert requires a bool",
        )),
    }
}

// A fresh scope keeps runtime parameters, mutable places and loans out of const
// code. Use the normal checker to resolve and inline calls before interpreting.
fn check_block<'a>(
    project: &Project<'a>,
    owner: usize,
    body: &[Statement<'a>],
    expected: Option<&Ty>,
    pos: Position,
    outer: Option<nested::Scope<'_, '_, 'a>>,
) -> Result<Option<Evaluation>, Diagnostic> {
    let active = &project.constants.active;
    if active.borrow().contains(&(owner, pos)) {
        return Err(
            Diagnostic::new("TypeError", pos, "cyclic constant evaluation")
                .in_file(&project.modules[owner].source),
        );
    }
    let limit = project.constants.limits.max_nesting;
    if active.borrow().len() >= limit {
        return Err(exceeded(pos, "const nesting", "max_nesting", limit)
            .in_file(&project.modules[owner].source));
    }
    active.borrow_mut().push((owner, pos));
    let evaluate = || {
        let mut compiler = Compiler::new(project);
        compiler.const_eval = true;
        let budget = outer
            .as_ref()
            .and_then(|scope| scope.budget())
            .unwrap_or_else(|| Budget::new(project.constants.limits));
        compiler.const_progress.start(owner, pos, budget);
        let mut names = Locals::default();
        let purpose = outer.as_ref().map_or(Purpose::Value, |scope| scope.purpose);
        if let Some(outer) = outer {
            outer.bind(&mut compiler, owner, &mut names, pos)?;
        }
        Bindings::new(project, owner, &[]).selected(&names, body)?;
        let Some(result) = compiler.block(owner, body.iter(), &mut names)? else {
            return Ok(None);
        };
        if let Some(expected) = expected
            && (compiler.steps[result].ty.has_inference()
                || compiler.steps[result].empty_group.is_some())
        {
            compiler.require_type(Some(expected.clone()), result, pos, "constant")?;
        }
        let program = compiler.finish(result, 0, &names)?;
        if nested::depends_on_parameter(&program) {
            validate_steps(&program.steps)?;
            let ty = &program.steps[result].ty;
            match purpose {
                Purpose::Assert => {
                    if *ty != Ty::Bool {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            "const assert requires a bool",
                        ));
                    }
                    return Ok(None);
                }
                Purpose::Select(arms) => check_patterns(ty, arms, pos)?,
                Purpose::Value => {}
            }
            return Err(Diagnostic::new(
                nested::DEFERRED,
                pos,
                "const expression requires concrete arguments",
            ));
        }
        prepare(program, pos, compiler.const_progress, &project.cfg).map(Some)
    };
    let result = with_stack(evaluate);
    active.borrow_mut().pop();
    result.map_err(|mut error| {
        if error.kind == "NameError" && !error.message.starts_with("in const evaluation") {
            error.message = format!("in const evaluation: {}", error.message);
        }
        error.in_file(&project.modules[owner].source)
    })
}

fn unsupported(step: &Step) -> Diagnostic {
    let name = match &step.instruction {
        Instruction::Apply(op, _) => format!("{op:?}"),
        Instruction::RustCall(f, _) => f.display.clone(),
        #[cfg(feature = "ts")]
        Instruction::TsCall(..) => "TypeScript call".into(),
        _ => format!("{:?}", step.ty),
    };
    let mut message = format!("{name} is not available in const evaluation");
    add_callers(&mut message, step.caller.as_deref());
    Diagnostic::new("TypeError", step.pos, message).in_file(&step.source)
}

fn add_callers(message: &mut String, mut caller: Option<&super::InlineSite>) {
    while let Some(site) = caller {
        message.push_str(&format!(
            "\n  called from {}:{}:{}",
            site.file, site.pos.line, site.pos.column
        ));
        caller = site.parent.as_deref();
    }
}

// Check every path before either backend runs. Neither backend may dispatch
// to a runtime host or an arbitrary Rust call, even on a skipped path.
pub(super) fn validate_steps(steps: &[Step]) -> Result<(), Diagnostic> {
    validate_from(steps, 0)
}

fn validate_from(steps: &[Step], start: usize) -> Result<(), Diagnostic> {
    use Operator::*;
    for step in &steps[start..] {
        match &step.instruction {
            Instruction::BlockArgument(_) => continue,
            Instruction::Alias(_) | Instruction::Literal(_) => {}
            Instruction::Apply(BoxNew(_), args) if values::boxed_enum(&steps[args[0]].ty) => {
                Destination::Local.check(&steps[args[0]])?;
            }
            Instruction::Apply(BoxRead(_) | BoxTake(..), _) if values::boxed_enum(&step.ty) => {
                Destination::Local.check(step)?;
            }
            // These instructions track the lifetime of runtime allocations.
            // The interpreter owns its payloads and still checks all moves.
            Instruction::Apply(Owners(_), args) if args.iter().all(|&id| {
                let ty = &steps[id].ty;
                Destination::Local.accepts(ty)
                    || matches!(ty, Ty::Struct(s) if s.is_box() && matches!(s.0.arguments.as_slice(), [Ty::Enum(_)]))
            }) => {}
            Instruction::Apply(Index | SetElement, args)
                if steps[args[0]].ty.array_parts().is_some() => {}
            Instruction::Apply(CheckedI64, _) if step.refinement == Some(super::RefinementFact::FiniteConversion) => {}
            Instruction::Apply(op, args) if containers::supported(op, args, steps) => {
                // A map loan may be consumed locally by copied() or cloned().
                // It cannot cross the result boundary in prepare().
                if !matches!(op, Hash(crate::value::HashOp::Get(..))) {
                    Destination::Local.check(step)?;
                }
            }
            Instruction::Apply(op, _) if scalar_operator(op) => {}
            Instruction::Apply(Nat(_) | Field(_) | Discriminant | Payload(..), _) => {}
            Instruction::Apply(Construct(_) | Variant(..) | CheckedInteger(..) | ProofSide(..) | ProofApp(_) | ProofDefEq | ProofQuery(..) | ProofContext(..), _) => {
                Destination::Local.check(step)?;
            }
            _ => return Err(unsupported(step)),
        }
    }
    Ok(())
}

fn scalar_operator(op: &Operator) -> bool {
    use Operator::*;
    matches!(op,
        Add | Sub | Mul | Div | Rem | WrappingAdd | WrappingSub | WrappingMul
        | SaturatingInteger(_) | BitAnd | BitOr | BitXor | BitNot | ShiftLeft | ShiftRight
        | LeadingZeros | TrailingZeros | ScalarCast(_) | Eq | Ne | Lt | Le | Gt | Ge
        | Not | Neg | Pos | IsNan | IsFinite
    )
}

fn prepare(
    program: Checked,
    pos: Position,
    progress: Progress,
    cfg: &crate::cfg::Cfg,
) -> Result<Evaluation, Diagnostic> {
    validate_steps(&program.steps)?;
    let proof = progress.proof_hypotheses.is_some();
    let destination = if proof {
        Destination::Local
    } else {
        Destination::Runtime
    };
    destination.check(&program.steps[program.outputs[0]])?;
    let (blocks, state) = progress.into_parts(&program);
    // A nested selector may return a scalar while using local proof handles.
    // Never send its context or a single-file check to a native worker.
    #[cfg(feature = "compiler")]
    let native = if proof || cfg.single_file || cfg.editor || cfg.resident {
        None
    } else {
        compiled::Native::prepare(&program, &blocks, pos)?
    };
    #[cfg(not(feature = "compiler"))]
    let _ = cfg;
    Ok(Evaluation {
        program,
        blocks,
        pos,
        state,
        #[cfg(feature = "compiler")]
        native,
    })
}

fn index_steps(blocks: &mut Vec<Vec<usize>>, count: usize, steps: &[Step], start: usize) {
    blocks.resize_with(count, Vec::new);
    for (id, step) in steps.iter().enumerate().skip(start) {
        if !matches!(step.instruction, Instruction::BlockArgument(_)) {
            blocks[step.block].push(id);
        }
    }
}

fn exceeded(pos: Position, what: &str, key: &str, limit: usize) -> Diagnostic {
    Diagnostic::new(
        "CompileError",
        pos,
        format!(
            "{what} limit exceeded ({limit})\n  help: native projects can increase comptime.{key} in AirR.toml"
        ),
    )
}

// Each root expression owns one budget, shared by its nested evaluations.
#[derive(Clone)]
struct Budget {
    limit: usize,
    max_value_bytes: usize,
    script: bool,
    remaining: Rc<Cell<usize>>,
    // Keep cancellation and elapsed time outside speculative proof state.
    search: proof::Search,
    // Nested const evaluations share the current tactic's expression arena.
    proof: Option<Rc<RefCell<proof::Context>>>,
    writable: Option<Rc<RefCell<proof::Writable>>>,
}

impl Default for Budget {
    fn default() -> Self {
        Self::new(Comptime::default())
    }
}

impl Budget {
    fn new(limits: Comptime) -> Self {
        Self {
            limit: limits.max_steps,
            max_value_bytes: limits.max_value_bytes,
            script: false,
            remaining: Rc::new(Cell::new(limits.max_steps)),
            search: proof::Search::default(),
            proof: None,
            writable: None,
        }
    }

    fn exhausted(&self, pos: Position) -> Diagnostic {
        exceeded(pos, "const evaluation step", "max_steps", self.limit)
    }

    fn charge(&self, count: usize, pos: Position) -> Result<(), Diagnostic> {
        self.search.check(pos)?;
        let left = self
            .remaining
            .get()
            .checked_sub(count)
            .ok_or_else(|| self.exhausted(pos))?;
        self.remaining.set(left);
        Ok(())
    }
}

// Nested expressions may need a value before the enclosing CFG is complete.
// Resume at the last instruction boundary and charge each terminator once.
#[derive(Default)]
struct Interpreter {
    budget: Budget,
    values: Vec<Value>,
    last: Option<Box<LastUses>>,
    spent: usize,
    current: usize,
    offset: usize,
}

// Only a script can write output. Partial evaluation and native promotion
// are reserved for constants, which can be resumed or replayed safely.
enum Execution<'a> {
    Constant {
        pos: Position,
        open_loop: Option<usize>,
        promote_at: Option<Instant>,
    },
    Script { stdout: &'a mut String, setup_steps: usize },
}

impl Interpreter {
    fn step(&mut self, id: usize, step: &Step) -> Result<Value, Diagnostic> {
        let mut take = |source: usize| {
            (matches!(self.values[source], Value::Vector(..) | Value::Hash(..))
                && self.last.as_ref().is_some_and(|last| last.step(id, source)))
            .then(|| std::mem::replace(&mut self.values[source], Value::Null))
        };
        match &step.instruction {
            Instruction::Literal(value) => {
                if let Value::Nat(n) = value {
                    self.budget.check_bytes(step, n.len())?;
                }
                Ok(value.clone())
            }
            Instruction::Alias(source) => {
                Ok(take(*source).unwrap_or_else(|| self.values[*source].clone()))
            }
            Instruction::Apply(op, args) => {
                let owner = match op {
                    Operator::Append
                    | Operator::ReserveHint
                    | Operator::SetElement
                    | Operator::StoreElement
                    | Operator::Slice
                    | Operator::Hash(_) => args.first().and_then(|&source| take(source)),
                    _ => None,
                };
                apply(step, op, args, &self.values, &self.budget, owner)
                    .map_err(|e| e.in_file(&step.source))
            }
            _ => Err(unsupported(step)),
        }
    }

    fn plan_moves(&mut self, program: &Checked) {
        // Only a completed CFG knows whether an old version is still needed.
        // Prefix evaluation during type checking must preserve every binding.
        if self.last.is_none()
            && program
                .steps
                .iter()
                .any(|s| matches!(s.ty, Ty::Vector(_) | Ty::Hash(_)))
        {
            self.last = Some(Box::new(LastUses::analyze(
                program,
                |i| Some(&program.steps[i].instruction),
                &Default::default(),
            )));
        }
    }

    fn finish(
        &mut self,
        program: &Checked,
        blocks: &[Vec<usize>],
        pos: Position,
        promote_at: Option<Instant>,
    ) -> Result<Option<Value>, Diagnostic> {
        self.plan_moves(program);
        if !self.run(
            &program.steps,
            &program.blocks,
            blocks,
            Execution::Constant { pos, open_loop: None, promote_at },
        )? {
            return Ok(None);
        }
        if !matches!(program.blocks[self.current].end, Some(Terminator::Return)) {
            return Err(Diagnostic::new(
                "CompileError",
                pos,
                "invalid const control flow",
            ));
        }
        Ok(Some(self.values.swap_remove(program.outputs[0])))
    }

    fn run(
        &mut self,
        steps: &[Step],
        flow: &[super::Block],
        blocks: &[Vec<usize>],
        mut execution: Execution<'_>,
    ) -> Result<bool, Diagnostic> {
        self.values.resize(steps.len(), Value::Null);
        let (pos, open_loop, promote_at) = match execution {
            Execution::Constant { pos, open_loop, promote_at } => (pos, open_loop, promote_at),
            Execution::Script { .. } => (Position::START, None, None),
        };
        #[cfg(not(feature = "compiler"))]
        let _ = promote_at;
        #[cfg(feature = "compiler")]
        let mut next_poll = self.spent + 4096;
        loop {
            #[cfg(feature = "compiler")]
            if self.spent >= next_poll
                && let Some(deadline) = promote_at
            {
                if Instant::now() >= deadline {
                    return Ok(false);
                }
                next_poll = self.spent + 4096;
            }
            // Until the back edge exists the initial loop arguments are
            // not constants. Leave the jump for the next resume.
            let end = flow[self.current].end.as_ref().filter(
                |end| !matches!(end, Terminator::Jump { to, .. } if Some(*to) == open_loop),
            );
            let ids = &blocks[self.current];
            let cost = ids.len() - self.offset + usize::from(end.is_some());
            self.budget.charge(cost, pos).map_err(|error| match execution {
                Execution::Constant { .. } => error,
                Execution::Script { .. } => script::step_limit(ids.first().map(|&id| &steps[id])),
            })?;
            self.spent += cost;
            for &id in &ids[self.offset..] {
                self.values[id] = match &mut execution {
                    Execution::Constant { .. } => self.step(id, &steps[id])?,
                    Execution::Script { stdout, setup_steps } => {
                        self.script_step(id, &steps[id], stdout).map_err(|mut error| {
                            error.test_body_error = id >= *setup_steps;
                            error
                        })?
                    }
                };
            }
            self.offset = 0;
            match end {
                None => {
                    self.offset = ids.len();
                    break;
                }
                Some(Terminator::Return) => break,
                Some(Terminator::Branch { condition, yes, no }) => {
                    self.current = if matches!(self.values[*condition], Value::Bool(true)) {
                        *yes
                    } else {
                        *no
                    };
                }
                Some(Terminator::Jump { to, args }) => {
                    // All incoming arguments read the old iteration's values.
                    let incoming = args
                        .iter()
                        .zip(&flow[*to].arguments)
                        .map(|(&id, &target)| {
                            if let Some(last) = &self.last {
                                if last.unused_param(target) {
                                    return Value::Null;
                                }
                                if last.edge(self.current, id) {
                                    return std::mem::replace(&mut self.values[id], Value::Null);
                                }
                            }
                            self.values[id].clone()
                        })
                        .collect::<Vec<_>>();
                    for (&id, value) in flow[*to].arguments.iter().zip(incoming) {
                        self.values[id] = value;
                    }
                    self.current = *to;
                }
                _ => {
                    return Err(Diagnostic::new(
                        "CompileError",
                        pos,
                        "invalid const control flow",
                    ));
                }
            }
        }
        Ok(true)
    }
}

fn equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::F32(x), Value::F32(y)) => f32::from_bits(*x) == f32::from_bits(*y),
        (Value::F64(x), Value::F64(y)) => f64::from_bits(*x) == f64::from_bits(*y),
        (Value::Variant(_, i, _), Value::Variant(_, j, _)) if i != j => false,
        (Value::Hash(t, _, x), Value::Hash(_, _, y)) => containers::maps_equal(x, y, t.0.len()),
        (Value::Struct(_, x), Value::Struct(_, y))
        | (Value::Vector(_, x), Value::Vector(_, y))
        | (Value::Variant(_, _, x), Value::Variant(_, _, y)) => {
            x.0.len() == y.0.len() && x.0.iter().zip(&y.0).all(|(a, b)| equal(a, b))
        }
        _ => a == b,
    }
}

fn overflow(pos: Position) -> Diagnostic {
    Diagnostic::new("OverflowError", pos, "constant outside integer range")
}

fn zero_divisor(pos: Position) -> Diagnostic {
    Diagnostic::new("DivisionByZeroError", pos, "integer divisor is zero")
}

fn precision_loss(pos: Position) -> Diagnostic {
    Diagnostic::new("PrecisionLossError", pos, "inexact conversion to f64")
}

fn index_error(pos: Position, index: &Value, n: usize) -> Diagnostic {
    Diagnostic::new(
        "IndexError",
        pos,
        format!("index {index} outside array of length {n}"),
    )
}

pub(super) fn compare<T: PartialOrd>(op: &Operator, a: T, b: T) -> Option<bool> {
    use Operator::*;
    Some(match op {
        Eq => a == b,
        Ne => a != b,
        Lt => a < b,
        Le => a <= b,
        Gt => a > b,
        Ge => a >= b,
        _ => return None,
    })
}

/// Fold just the scalar arithmetic that feeds a refinement. A caller's
/// argument, a join or a call with effects is never a static premise.
pub(super) fn scalar(steps: &[Step], first: usize, root: usize) -> Option<Value> {
    use Operator::*;
    use crate::value::NatOp;
    if root >= first
        && let Instruction::Literal(v @ (Value::F64(_) | Value::I64(_) | Value::Nat(_))) =
            &steps[root].instruction
    {
        return Some(v.clone());
    }
    let mut pending = vec![root];
    let mut values = HashMap::new();
    let budget = Budget::default();
    while let Some(&id) = pending.last() {
        if id < first {
            return None;
        }
        let step = &steps[id];
        let value = match &step.instruction {
            Instruction::Literal(v @ (Value::F64(_) | Value::I64(_) | Value::Nat(_))) => v.clone(),
            Instruction::Alias(input) => {
                if let Some(v) = values.get(input) {
                    Value::clone(v)
                } else {
                    pending.push(*input);
                    continue;
                }
            }
            Instruction::Apply(
                op @ (Add
                | Sub
                | Mul
                | Div
                | Rem
                | Neg
                | Pos
                | Nat(NatOp::Succ | NatOp::Add | NatOp::Sub | NatOp::Mul | NatOp::Rem)),
                args,
            ) => {
                if let Some(&arg) = args.iter().find(|i| !values.contains_key(*i)) {
                    pending.push(arg);
                    continue;
                }
                let inputs: Vec<_> = args.iter().map(|i| values[i].clone()).collect();
                apply(step, op, &[0, 1][..args.len()], &inputs, &budget, None).ok()?
            }
            _ => return None,
        };
        values.insert(id, value);
        pending.pop();
    }
    values.remove(&root)
}

fn apply(
    step: &Step,
    op: &Operator,
    args: &[usize],
    values: &[Value],
    budget: &Budget,
    owner: Option<Value>,
) -> Result<Value, Diagnostic> {
    use Operator::*;
    let overflow = || overflow(step.pos);
    let fields = || {
        let fields = args.iter().map(|&i| &values[i]);
        budget.check_fields(step, fields.clone())?;
        Ok::<_, Diagnostic>(Values(fields.cloned().collect()))
    };
    if let Some(value) = containers::apply(step, op, args, values, budget, owner)? {
        return Ok(value);
    }
    match op {
        ScalarCast(t) => return values[args[0]].scalar_cast(t).ok_or_else(|| unsupported(step)),
        AsF64 | CheckedF64 => {
            let n = match values[args[0]] {
                Value::F64(bits) => return Ok(Value::F64(bits)),
                Value::U8(n) => f64::from(n),
                Value::Usize(n) => n as f64,
                Value::I64(n) if *op == AsF64 => n as f64,
                Value::I64(n) => crate::host_std::exact_f64(n).ok_or_else(|| {
                    Diagnostic::new("PrecisionLossError", step.pos, "i64 cannot be represented exactly as f64")
                })?,
                _ => return Err(unsupported(step)),
            };
            return Ok(Value::F64(n.to_bits()));
        }
        CheckedI64 => {
            let loss = |message| Diagnostic::new("PrecisionLossError", step.pos, message);
            let n = match values[args[0]] {
                Value::I64(n) => n,
                Value::U8(n) => i64::from(n),
                Value::Char(ch) => i64::from(ch.0 as u32),
                Value::Usize(n) => i64::try_from(n).map_err(|_| loss("usize is outside the i64 range"))?,
                Value::F64(bits) => {
                    let x = f64::from_bits(bits);
                    if !((i64::MIN as f64)..-(i64::MIN as f64)).contains(&x) {
                        return Err(loss("f64 is outside the finite i64 range"));
                    }
                    if x.trunc() != x {
                        return Err(loss("f64 has a fractional part"));
                    }
                    x as i64
                }
                _ => return Err(unsupported(step)),
            };
            return Ok(Value::I64(n));
        }
        ParseIntParts | ParseUsizeParts => {
            let (Value::String(text), Ty::Struct(tuple)) = (&values[args[0]], &step.ty) else {
                return Err(unsupported(step));
            };
            let (number, kind) = if *op == ParseIntParts {
                let (n, kind) = crate::host_std::parse_integer_parts(text);
                (Value::I64(n), kind)
            } else {
                let (n, kind) = crate::host_std::parse_integer_parts(text);
                (Value::Usize(n), kind)
            };
            return Ok(Value::Struct(tuple.clone(), Values(vec![number, Value::I64(kind)])));
        }
        Nat(crate::value::NatOp::FromIndex) => {
            let Value::I64(n) = values[args[0]] else {
                return Err(unsupported(step));
            };
            let digits = u64::try_from(n).map_err(|_| overflow())?.to_string();
            budget.check_bytes(step, digits.len())?;
            return Ok(Value::Nat(digits.into()));
        }
        Nat(op) => {
            use crate::value::NatResult;
            let number = |id: &usize| match &values[*id] {
                Value::Nat(n) => n
                    .as_str()
                    .parse::<num_bigint::BigUint>()
                    .map_err(|_| unsupported(step)),
                _ => Err(unsupported(step)),
            };
            let a = number(&args[0])?;
            let b = args.get(1).map(number).transpose()?;
            return Ok(match op.apply(&a, b.as_ref()) {
                NatResult::Number(n) => {
                    let digits = n.to_string();
                    budget.check_bytes(step, digits.len())?;
                    Value::Nat(digits.into())
                }
                NatResult::Flag(b) => Value::Bool(b),
                NatResult::Tag(t) => Value::I64(t),
                NatResult::Index(i) => Value::Usize(i.ok_or_else(overflow)?),
            });
        }
        Owners(_) => return Ok(Value::Null),
        BoxNew(_) => {
            let Ty::Struct(layout) = &step.ty else { return Err(unsupported(step)) };
            // Keep the value itself. No address or runtime owner id enters a constant.
            let item = &values[args[0]];
            budget.check_box(step, item)?;
            return Ok(Value::Struct(layout.clone(), Values(vec![item.clone()])));
        }
        BoxRead(_) | BoxTake(..) => {
            if let Value::Struct(s, fields) = &values[args[0]]
                && s.is_box()
                && let [item] = fields.0.as_slice()
                && item.ty() == step.ty
            {
                return Ok(item.clone());
            }
            return Err(unsupported(step));
        }
        ProofSide(..) | ProofApp(_) | ProofDefEq | ProofQuery(..) => return proof::query(step, op, args, values, budget),
        ProofContext(op, output) => return proof::operation(step, *op, output, args, values, budget),
        Construct(record) => return Ok(Value::Struct(record.clone(), fields()?)),
        Closure(ty) => return Ok(Value::Closure(ty.clone(), fields()?)),
        Variant(ty, tag) => return Ok(Value::Variant(ty.clone(), *tag, fields()?)),
        _ => {}
    }
    let lhs = &values[args[0]];
    if let (Index | SetElement, Value::Struct(ty, items)) = (op, lhs)
        && ty.is_array()
    {
        let index = &values[args[1]];
        let n = items.0.len();
        let slot = index
            .array_slot(n)
            .ok_or_else(|| index_error(step.pos, index, n))?;
        if let Some(&id) = args.get(2) {
            budget.check_fields(
                step,
                items
                    .0
                    .iter()
                    .enumerate()
                    .map(|(i, v)| if i == slot { &values[id] } else { v }),
            )?;
            let mut updated = items.clone();
            updated.0[slot] = values[id].clone();
            return Ok(Value::Struct(ty.clone(), updated));
        }
        return Ok(items.0[slot].clone());
    }
    if args.len() == 1 {
        if matches!(
            op,
            LeadingZeros | TrailingZeros | BitNot | Not
        ) && let Some(width) = lhs.ty().integer_bits()
        {
            let n = match lhs {
                Value::I64(n) => *n as u64,
                _ => lhs.unsigned().ok_or_else(|| unsupported(step))?,
            };
            let bits = if matches!(op, BitNot | Not) { !n } else { n };
            return Ok(match op {
                LeadingZeros => Value::U32(n.leading_zeros() - (64 - width)),
                TrailingZeros => Value::U32(n.trailing_zeros().min(width)),
                _ => match step.ty {
                    Ty::I64 => Value::I64(bits as i64),
                    Ty::U8 => Value::U8(bits as u8),
                    Ty::Usize => Value::Usize(bits as usize),
                    Ty::RustNumber(crate::value::RustNumber::U64) => Value::U64(bits),
                    Ty::RustNumber(crate::value::RustNumber::U16) => Value::U16(bits as u16),
                    Ty::RustNumber(crate::value::RustNumber::U32) => Value::U32(bits as u32),
                    _ => return Err(unsupported(step)),
                },
            });
        }
        return Ok(match (op, lhs) {
            (Not, Value::Bool(b)) => Value::Bool(!b),
            (Pos, x) => x.clone(),
            (IsNan | IsFinite, Value::I64(_)) => Value::Bool(*op == IsFinite),
            (IsNan, Value::F32(n)) => Value::Bool(f32::from_bits(*n).is_nan()),
            (IsNan, Value::F64(n)) => Value::Bool(f64::from_bits(*n).is_nan()),
            (IsFinite, Value::F32(n)) => Value::Bool(f32::from_bits(*n).is_finite()),
            (IsFinite, Value::F64(n)) => Value::Bool(f64::from_bits(*n).is_finite()),
            (Neg, Value::I64(n)) => Value::I64(n.checked_neg().ok_or_else(overflow)?),
            (Neg, Value::F32(n)) => Value::F32((-f32::from_bits(*n)).to_bits()),
            (Neg, Value::F64(n)) => Value::F64((-f64::from_bits(*n)).to_bits()),
            (Capture(i), Value::Closure(_, fields)) => fields.0[*i].clone(),
            (Field(name), Value::Struct(ty, fields)) => {
                let index =
                    ty.0.fields
                        .iter()
                        .position(|f| f.name == *name)
                        .ok_or_else(|| unsupported(step))?;
                if let Some(ctx) = &budget.writable {
                    ctx.borrow().validate_projection(lhs, &fields.0[index], step.pos)?;
                }
                fields.0[index].clone()
            }
            (Discriminant, Value::Variant(_, tag, _)) => Value::I64(*tag as i64),
            (Payload(tag, i), Value::Variant(_, v, fields)) if tag == v => fields.0[*i].clone(),
            _ => return Err(unsupported(step)),
        });
    }
    let rhs = &values[args[1]];
    if matches!(op, ShiftLeft | ShiftRight) {
        let shift = match rhs {
            Value::I64(n) => u32::try_from(*n).ok(),
            v => v.unsigned().and_then(|n| u32::try_from(n).ok()),
        }
        .ok_or_else(overflow)?;
        macro_rules! shift {
            ($n:expr) => {
                if *op == ShiftLeft {
                    $n.checked_shl(shift)
                } else {
                    $n.checked_shr(shift)
                }
                .ok_or_else(overflow)?
            };
        }
        return Ok(match lhs {
            Value::I64(n) => Value::I64(shift!(n)),
            Value::Usize(n) => Value::Usize(shift!(n)),
            Value::U64(n) => Value::U64(shift!(n)),
            Value::U16(n) => Value::U16(shift!(n)),
            Value::U32(n) => Value::U32(shift!(n)),
            Value::U8(n) => Value::U8(shift!(n)),
            _ => return Err(unsupported(step)),
        });
    }
    if matches!(op, Eq | Ne)
        && matches!(
            lhs,
            Value::Struct(..) | Value::Variant(..) | Value::Hash(..)
        )
    {
        return Ok(Value::Bool(equal(lhs, rhs) == (*op == Eq)));
    }
    use crate::value::IntOp;
    let comparison = |result: Option<bool>| result.map(Value::Bool).ok_or_else(|| unsupported(step));
    macro_rules! integer {
        ($a:expr, $b:expr, $ctor:path) => {
            match op {
                Add => $a.checked_add($b),
                Sub => $a.checked_sub($b),
                Mul => $a.checked_mul($b),
                AddOverflows => return Ok(Value::Bool($a.checked_add($b).is_none())),
                SubOverflows => return Ok(Value::Bool($a.checked_sub($b).is_none())),
                MulOverflows => return Ok(Value::Bool($a.checked_mul($b).is_none())),
                CheckedInteger(method, option) => {
                    let value = match method {
                        IntOp::Add => $a.checked_add($b),
                        IntOp::Sub => $a.checked_sub($b),
                        IntOp::Mul => $a.checked_mul($b),
                    };
                    let tag = usize::from(value.is_none());
                    let fields = Values(value.into_iter().map($ctor).collect());
                    return Ok(Value::Variant(option.clone(), tag, fields));
                }
                SaturatingInteger(IntOp::Add) => Some($a.saturating_add($b)),
                SaturatingInteger(IntOp::Sub) => Some($a.saturating_sub($b)),
                SaturatingInteger(IntOp::Mul) => Some($a.saturating_mul($b)),
                WrappingAdd => Some($a.wrapping_add($b)),
                WrappingSub => Some($a.wrapping_sub($b)),
                WrappingMul => Some($a.wrapping_mul($b)),
                BitAnd => Some($a & $b),
                BitOr => Some($a | $b),
                BitXor => Some($a ^ $b),
                Div | Rem if $b == 0 => return Err(zero_divisor(step.pos)),
                Div => $a.checked_div($b),
                Rem => $a.checked_rem($b),
                _ => return comparison(compare(op, $a, $b)),
            }
            .ok_or_else(overflow)?
        };
    }
    let float = |value: &Value| match value {
        Value::F64(bits) => Ok(f64::from_bits(*bits)),
        Value::I64(n) => crate::host_std::exact_f64(*n).ok_or_else(|| precision_loss(step.pos)),
        _ => Err(precision_loss(step.pos)),
    };
    Ok(match (lhs, rhs) {
        (Value::I64(a), Value::I64(b)) => Value::I64(integer!(*a, *b, Value::I64)),
        (Value::Usize(a), Value::Usize(b)) => Value::Usize(integer!(*a, *b, Value::Usize)),
        (Value::I8(a), Value::I8(b)) => comparison(compare(op, a, b))?,
        (Value::I16(a), Value::I16(b)) => comparison(compare(op, a, b))?,
        (Value::I32(a), Value::I32(b)) => comparison(compare(op, a, b))?,
        (Value::Isize(a), Value::Isize(b)) => comparison(compare(op, a, b))?,
        (Value::I128(a), Value::I128(b)) => comparison(compare(op, a.signed(), b.signed()))?,
        (Value::U128(a), Value::U128(b)) => comparison(compare(op, a.bits(), b.bits()))?,
        (Value::F32(a), Value::F32(b)) => {
            let (a, b) = (f32::from_bits(*a), f32::from_bits(*b));
            Value::F32(
                match op {
                    Add => a + b,
                    Sub => a - b,
                    Mul => a * b,
                    Div => a / b,
                    _ => return comparison(compare(op, a, b)),
                }
                .to_bits(),
            )
        }
        (Value::U8(a), Value::U8(b)) => Value::U8(integer!(*a, *b, Value::U8)),
        (Value::U16(a), Value::U16(b)) => Value::U16(integer!(*a, *b, Value::U16)),
        (Value::U32(a), Value::U32(b)) => Value::U32(integer!(*a, *b, Value::U32)),
        (Value::U64(a), Value::U64(b)) => Value::U64(integer!(*a, *b, Value::U64)),
        (Value::Char(a), Value::Char(b)) => comparison(compare(op, a.0, b.0))?,
        (Value::F64(_), _) | (_, Value::F64(_)) => {
            let (a, b) = (float(lhs)?, float(rhs)?);
            Value::F64(
                match op {
                    Add => a + b,
                    Sub => a - b,
                    Mul => a * b,
                    Div => a / b,
                    _ => return comparison(compare(op, a, b)),
                }
                .to_bits(),
            )
        }
        (Value::String(_), Value::String(_))
        | (Value::Bool(_), Value::Bool(_))
        | (Value::Null, Value::Null) => Value::Bool(match op {
            Eq => lhs == rhs,
            Ne => lhs != rhs,
            _ => return Err(unsupported(step)),
        }),
        _ => return Err(unsupported(step)),
    })
}

impl<'a> Compiler<'_, 'a> {
    // In a constant expression either side of a binary operator may supply
    // the usize context for a bare literal. Never convert an i64 binding.
    pub(super) fn usize_operand(
        &self,
        module: usize,
        rest: &[(Expr<'a>, Position)],
        stack: &[usize],
        names: &Locals,
    ) -> Result<bool, Diagnostic> {
        if !self.const_eval || !self.calls.is_empty() {
            return Ok(false);
        }
        Ok(match rest {
            [(Expr::Binary(_), _), ..] => stack
                .last()
                .is_some_and(|&id| self.steps[id].ty == Ty::Usize),
            [(Expr::Usize(_), _), (Expr::Binary(_), _), ..] => true,
            [(Expr::Name(name), pos), (Expr::Binary(_), _), ..] => {
                if let Some(&id) = names.values.get(name) {
                    self.steps[id].ty == Ty::Usize
                } else if names.runtime_names.contains(name) || named_constant(name).is_some() {
                    false
                } else if let Some(super::Target::Item(super::Item::Constant(owner, i))) =
                    self.target(module, name, *pos)?
                {
                    named(self.project, owner, i)?.ty() == Ty::Usize
                } else {
                    false
                }
            }
            _ => false,
        })
    }

    pub(super) fn unroll(
        &mut self,
        module: usize,
        element: &str,
        bounds: &[Statement<'a>; 2],
        body: &[Statement<'a>],
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if names.location(element).is_some()
            || names.runtime_names.contains(element)
            || named_constant(element).is_some()
        {
            return Err(Diagnostic::new(
                "NameError",
                pos,
                format!("{element} is already declared"),
            ));
        }
        let mut bound =
            |b| self.nested_const(module, std::slice::from_ref(b), Purpose::Value, pos, names);
        let (start, end) = (bound(&bounds[0])?, bound(&bounds[1])?);
        let (lo, hi, unsigned) = match (start, end) {
            (Value::I64(a), Value::I64(b)) => (i128::from(a), i128::from(b), false),
            (Value::Usize(a), Value::Usize(b)) => (a as i128, b as i128, true),
            (Value::I64(a), Value::Usize(b))
                if matches!(
                    bounds[0].expression.as_slice(),
                    [(
                        Expr::Number {
                            negative: false,
                            ..
                        },
                        _
                    )]
                ) =>
            {
                (i128::from(a), b as i128, true)
            }
            _ => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "const for requires matching integer bounds",
                ));
            }
        };
        // Charge nested loops to the same budget before emitting their bodies.
        let limit = self.project.constants.limits.max_unroll;
        let count = (hi - lo).max(0);
        if count > (limit - self.unrolled) as i128 {
            return Err(exceeded(pos, "const for expansion", "max_unroll", limit));
        }
        self.unrolled += count as usize;
        let outer_loops = std::mem::take(&mut self.loops);
        for i in lo..hi {
            let mut local = names.clone();
            let value = if unsigned {
                Value::Usize(i as usize)
            } else {
                Value::I64(i as i64)
            };
            let id = self.push(module, Instruction::Literal(value.clone()), pos)?;
            local.values.insert(element.into(), id);
            local.readonly.insert(element.into());
            local.const_args.insert(element.into(), value);
            Bindings::new(self.project, module, &[]).selected(&local, body)?;
            let result = self.block_with_tail(module, body.iter(), &mut local, false)?;
            names.merge_branch(local);
            if self.blocks[self.current].end.is_some() {
                self.loops = outer_loops;
                return result.ok_or_else(|| Diagnostic::compiler("missing const for exit value"));
            }
        }
        self.loops = outer_loops;
        self.push(module, Instruction::Literal(Value::Null), pos)
    }

    pub(super) fn generic_arguments(
        &self,
        module: usize,
        function: &Function<'_>,
        arguments: &[TypeName],
        ids: &[usize],
        names: &Locals,
        pos: Position,
    ) -> Result<(Vec<Ty>, IndexMap<String, Value>), Diagnostic> {
        let project = self.project;
        let params = &function.const_parameters;
        let arity = function.generics.len() + params.len();
        if !params.is_empty() && arguments.is_empty() {
            return Ok((vec![], self.infer_lengths(function, ids, pos)?));
        }
        if !params.is_empty() && arguments.len() != arity {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "{} requires {arity} explicit generic arguments including const parameters",
                    function.name
                ),
            ));
        }
        let mut types = vec![];
        let mut values = IndexMap::new();
        let mut constants = params.iter().peekable();
        for (index, arg) in arguments.iter().enumerate() {
            let Some(param) = constants.next_if(|param| param.index == index) else {
                types.push(project.bound_type(
                    module,
                    names.with_lengths(arg, pos)?.as_ref(),
                    &self.type_arguments,
                    self.imports(),
                    pos,
                )?);
                continue;
            };
            let invalid = || {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!(
                        "expected a {} const argument for {}, received {arg}",
                        param.ty, param.name
                    ),
                )
            };
            let value = match arg {
                TypeName::Const(ConstLiteral::Integer(n)) if param.ty == "usize" => {
                    Value::Usize(usize::try_from(*n).map_err(|_| invalid())?)
                }
                TypeName::Const(ConstLiteral::Integer(n)) if param.ty == "i64" => {
                    Value::I64(i64::try_from(*n).map_err(|_| invalid())?)
                }
                TypeName::Const(ConstLiteral::Bool(b)) if param.ty == "bool" => Value::Bool(*b),
                TypeName::Named(name) => {
                    let value = if let Some(value) = names.const_args.get(name) {
                        value.clone()
                    } else if names.location(name).is_some() || names.runtime_names.contains(name) {
                        return Err(invalid());
                    } else if let Some(super::Item::Constant(owner, i)) =
                        project.resolve_item(module, name, pos, self.imports())?
                    {
                        named(project, owner, i)?
                    } else {
                        return Err(invalid());
                    };
                    if !matches!(
                        (param.ty, &value),
                        ("usize", Value::Usize(_))
                            | ("i64", Value::I64(_))
                            | ("bool", Value::Bool(_))
                    ) {
                        return Err(invalid());
                    }
                    value
                }
                _ => return Err(invalid()),
            };
            values.insert(param.name.to_string(), value);
        }
        Ok((types, values))
    }

    pub(super) fn bind_const_args(
        &mut self,
        module: usize,
        names: &mut Locals,
        args: IndexMap<String, Value>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for (name, value) in &args {
            let id = self.push(module, Instruction::Literal(value.clone()), pos)?;
            names.values.insert(name.clone(), id);
            names.readonly.insert(name.clone());
        }
        names.const_args = args;
        Ok(())
    }

    // Only the chosen block enters the runtime IR. Changes to outer bindings
    // survive, while a name declared in the selected branch stays local.
    pub(super) fn selected_block(
        &mut self,
        module: usize,
        body: &[Statement<'a>],
        names: &mut Locals,
        pos: Position,
        discard: bool,
        take: bool,
    ) -> Result<usize, Diagnostic> {
        Bindings::new(self.project, module, &[]).selected(names, body)?;
        let mut local = names.clone();
        let result = if discard {
            self.block_with_tail(module, body.iter(), &mut local, false)?
        } else {
            self.value_block(module, body, &mut local, take)?
        };
        let place = if let Some(value) = result
            && !discard
        {
            self.branch_place(module, body, value, &local, pos)?
        } else {
            None
        };
        names.merge_branch(local);
        match (result, place) {
            (Some(id), _) if self.blocks[self.current].end.is_some() => Ok(id),
            (Some(id), Some(place)) => self.reference_result(module, id, place, pos),
            (Some(id), _) if !discard => self.value_result(module, id, pos),
            _ => self.push(module, Instruction::Literal(Value::Null), pos),
        }
    }
}

fn check_patterns(
    ty: &Ty,
    arms: &[(Option<ConstLiteral>, Vec<Statement<'_>>)],
    pos: Position,
) -> Result<(), Diagnostic> {
    if !matches!(ty, Ty::Bool | Ty::I64 | Ty::Usize) {
        return Err(Diagnostic::new(
            "TypeError",
            pos,
            "expected a bool or integer const selector",
        ));
    }
    for (pattern, _) in arms {
        if let Some(pattern) = pattern
            && matches!(pattern, ConstLiteral::Bool(_)) != (*ty == Ty::Bool)
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "const condition or pattern has the wrong type",
            ));
        }
    }
    Ok(())
}

pub(super) fn selected<'s, 'a>(
    value: &Value,
    arms: &'s [(Option<ConstLiteral>, Vec<Statement<'a>>)],
    pos: Position,
) -> Result<&'s [Statement<'a>], Diagnostic> {
    check_patterns(&value.ty(), arms, pos)?;
    let literal = match value {
        Value::Bool(b) => ConstLiteral::Bool(*b),
        Value::I64(n) => ConstLiteral::Integer(i128::from(*n)),
        Value::Usize(n) => ConstLiteral::Integer(*n as i128),
        _ => unreachable!("checked selector type"),
    };
    arms.iter()
        .find(|(pattern, _)| pattern.is_none_or(|p| p == literal))
        .map(|(_, body)| body.as_slice())
        .ok_or_else(|| {
            Diagnostic::new(
                "CompileError",
                pos,
                format!("no const match arm for {literal}"),
            )
        })
}
