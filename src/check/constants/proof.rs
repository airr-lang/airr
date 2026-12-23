//! Goal handles exist only for a single interpreted call. Projections and
//! application construction share the normal const control flow and budget.
use super::{
    Budget, Compiler, Diagnostic, Function, Instruction, Locals, Operator, Position, Project, Ty,
    TypeName, Value, Values, validate_steps,
};
use crate::check::{Argument, Call, FunctionId, Item};
use crate::modules::CheckedProof;
use crate::parser::Access;
use crate::value::{EnumType, Field, GoalOp, Layout, RecordType};
use airr_proof_ir::{EquationEvidence, Goal, Local, Proof, ProofSource, Term};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

mod arithmetic;
mod offload;
pub(super) use offload::Search;
#[cfg(all(feature = "compiler", target_os = "linux"))]
pub(super) use offload::Workers;
mod writable;
pub(super) use writable::{Writable, operation};

const MODULE: &str = "<proof>";

fn record(name: &str, fields: &[(&str, Ty)]) -> RecordType {
    RecordType(Arc::new(Layout {
        module: MODULE.into(),
        name: name.into(),
        arguments: vec![],
        fields: fields
            .iter()
            .map(|(name, ty)| Field {
                name: (*name).into(),
                ty: ty.clone(),
            })
            .collect(),
    }))
}

fn expr() -> RecordType {
    record("Expr", &[("#slot", Ty::Usize)])
}

fn is_expr(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.0.module == MODULE && s.0.name == "Expr")
}

pub(in crate::check) fn is_handle(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.0.module == MODULE)
}

fn hypothesis() -> RecordType {
    let ty = Ty::Struct(expr());
    record("Hypothesis", &[("#ty", ty.clone()), ("#term", ty)])
}

fn goal() -> RecordType {
    // Keep the count symbolic while checking the declaration. An empty
    // placeholder array's static length would select the wrong const if arm.
    record(
        "Goal",
        &[("#target", Ty::Struct(expr())), ("#count", Ty::I64)],
    )
}

impl Project<'_> {
    pub(crate) fn is_goal_strategy(
        &self,
        owner: usize,
        f: &Function<'_>,
    ) -> Result<bool, Diagnostic> {
        // Do not reserve Goal or Expr for programs with their own definitions.
        if !f.const_only
            || f.generics.contains(&"Goal")
            || !matches!(f.parameters.first().and_then(|p| p.ty.as_ref()), Some(TypeName::Named(n)) if n == "Goal")
            || self.resolve_item(owner, "Goal", f.pos, None)?.is_some()
        {
            return Ok(false);
        }
        let p = &f.parameters[0];
        let returns_candidate = match &f.returns {
            Some(TypeName::Applied {
                constructor,
                arguments,
            }) if matches!(arguments.as_slice(), [TypeName::Named(n)] if n == "Expr") => {
                self.resolve_item(owner, constructor, f.pos, None)?
                    == Some(self.std_item(&["option", "Option"], f.pos)?)
            }
            _ => false,
        };
        if f.parameters.len() != 1
            || p.reference
            || p.mutable
            || p.default.is_some()
            || f.is_generic()
            || f.raises.is_some()
            || f.infer_raises
            || f.return_origins.is_reference()
            || !returns_candidate
        {
            return Err(Diagnostic::new(
                "TypeError",
                f.pos,
                "proof strategy requires const fn name(goal: Goal) -> Option<Expr>",
            ));
        }
        Ok(true)
    }

    pub(crate) fn bind_proof_types(
        &self,
        owner: usize,
        f: &Function<'_>,
        actual: Option<&Ty>,
        bindings: &mut HashMap<String, Ty>,
    ) -> Result<(), Diagnostic> {
        let writable = self.is_context_helper(owner, f)?;
        let meta = self.is_meta_tactic(owner, f)?;
        if writable || meta || self.is_goal_strategy(owner, f)? {
            let input = Ty::Struct(if meta {
                writable::meta()
            } else if writable {
                writable::context()
            } else {
                goal()
            });
            if actual.is_some_and(|ty| *ty != input) {
                return Err(Diagnostic::new(
                    "TypeError",
                    f.pos,
                    if meta {
                        "expected ProofMeta from lift_meta_tactic"
                    } else if writable {
                        "expected a ProofContext from a by block"
                    } else {
                        "a proof strategy requires a Goal from a by block"
                    },
                ));
            }
            if writable || meta {
                bindings.insert(
                    if meta { "ProofMeta" } else { "ProofContext" }.into(),
                    input,
                );
                bindings.insert("ProofError".into(), Ty::Struct(writable::error_type()));
                bindings.insert("MVarId".into(), Ty::Struct(writable::mvar()));
                if writable {
                    bindings.insert("SavedState".into(), Ty::Struct(writable::saved()));
                    bindings.insert("ProofCandidate".into(), Ty::Struct(writable::candidate()));
                }
            } else {
                bindings.insert("Goal".into(), input);
            }
            bindings.insert("Expr".into(), Ty::Struct(expr()));
        }
        Ok(())
    }
}

impl Compiler<'_, '_> {
    // Both the goal and its lookup table are unknown during declaration checks.
    // Make the table an input so nested selectors using just two hypotheses
    // also wait for a concrete goal.
    pub(in crate::check) fn symbolic_hypotheses(&mut self, module: usize, pos: Position) {
        let array = RecordType::array(Ty::Struct(hypothesis()), 0).unwrap();
        self.const_progress.proof_hypotheses = Some(self.parameter(module, Ty::Struct(array), pos));
    }

    pub(in crate::check) fn proof_method(
        &mut self,
        module: usize,
        receiver: usize,
        call: Call<'_>,
        args: &[usize],
    ) -> Result<Option<usize>, Diagnostic> {
        let Ty::Struct(s) = &self.steps[receiver].ty else {
            return Ok(None);
        };
        if s.0.module != MODULE {
            return Ok(None);
        }
        call.check_read_arguments()?;
        let pos = call.pos;
        let invalid = || {
            Diagnostic::new(
                "TypeError",
                pos,
                format!("invalid proof query {}", call.name),
            )
        };
        if !call.types.is_empty() {
            return Err(invalid());
        }
        if matches!(s.0.name.as_str(), "Goal" | "ProofContext") && call.name == "offload" {
            return self
                .proof_offload(module, receiver, call, args, s.0.name == "ProofContext")
                .map(Some);
        }
        if call.arguments.iter().any(|a| a.label.is_some()) {
            return Err(invalid());
        }
        if matches!(s.0.name.as_str(), "ProofContext" | "ProofMeta")
            || s.0.name == "Expr" && call.name == "as_eq"
            || s.0.name == "ProofCandidate"
                && matches!(
                    call.name,
                    "value" | "values" | "bytes" | "entry" | "scaled_values" | "expr"
                )
        {
            return self.context_method(module, receiver, call, args).map(Some);
        }
        let project = |compiler: &mut Self, id, name: &str| {
            compiler.push(
                module,
                Instruction::Apply(Operator::Field(name.into()), vec![id]),
                pos,
            )
        };
        let id = match (s.0.name.as_str(), call.name, args) {
            ("Goal", "nat_value" | "mk_nat" | "mk_nat_add" | "mk_nat_mul", _) => {
                let (op, output) = match call.name {
                    "nat_value" => (GoalOp::NatValue, Ty::I64),
                    "mk_nat" => (GoalOp::NatLit, Ty::Struct(expr())),
                    "mk_nat_add" => (GoalOp::NatAdd, Ty::Struct(expr())),
                    _ => (GoalOp::NatMul, Ty::Struct(expr())),
                };
                let op = Operator::ProofQuery(op, self.option_of(output, pos)?);
                let mut operands = vec![receiver];
                operands.extend(args);
                self.push(module, Instruction::Apply(op, operands), pos)?
            }
            ("Goal", "target", []) => project(self, receiver, "#target")?,
            ("Goal", "hypothesis_count", []) => project(self, receiver, "#count")?,
            ("Goal", "is_def_eq", &[a, b])
                if is_expr(&self.steps[a].ty) && is_expr(&self.steps[b].ty) =>
            {
                self.push(
                    module,
                    Instruction::Apply(Operator::ProofDefEq, vec![receiver, a, b]),
                    pos,
                )?
            }
            ("Goal", "eq_lhs" | "eq_rhs", []) => {
                let option = self.option_of(Ty::Struct(expr()), pos)?;
                let op = Operator::ProofSide(call.name == "eq_rhs", option);
                self.push(module, Instruction::Apply(op, vec![receiver]), pos)?
            }
            ("Goal", "mk_app", &[name, arg])
                if self.steps[name].ty == Ty::String && is_expr(&self.steps[arg].ty) =>
            {
                let option = self.option_of(Ty::Struct(expr()), pos)?;
                let op = Operator::ProofApp(option);
                self.push(
                    module,
                    Instruction::Apply(op, vec![receiver, name, arg]),
                    pos,
                )?
            }
            ("Goal", "hypothesis", &[index]) => {
                let array = self.const_progress.proof_hypotheses.ok_or_else(invalid)?;
                self.push(
                    module,
                    Instruction::Apply(Operator::Index, vec![array, index]),
                    pos,
                )?
            }
            ("Hypothesis", "ty", []) => project(self, receiver, "#ty")?,
            ("Hypothesis", "term", []) => project(self, receiver, "#term")?,
            ("Expr", "same_expr", &[other]) if is_expr(&self.steps[other].ty) => {
                let left = project(self, receiver, "#slot")?;
                let right = project(self, other, "#slot")?;
                self.push(
                    module,
                    Instruction::Apply(Operator::Eq, vec![left, right]),
                    pos,
                )?
            }
            _ => return Err(invalid()),
        };
        Ok(Some(id))
    }
}

pub(super) struct Context {
    goal: Goal,
    handles: HashMap<usize, Term>,
}

fn handle(slot: usize) -> Value {
    Value::Struct(expr(), Values(vec![Value::Usize(slot)]))
}

pub(super) fn query(
    step: &super::Step,
    op: &Operator,
    args: &[usize],
    values: &[Value],
    budget: &Budget,
) -> Result<Value, Diagnostic> {
    let error = |message| Diagnostic::new("ProofError", step.pos, message);
    let invalid = || error("invalid tactic argument".to_owned());
    let shared = budget.proof.as_ref().ok_or_else(invalid)?;
    let Context { goal, handles } = &mut *shared.borrow_mut();
    let argument = |index: usize| {
        let Value::Struct(_, fields) = &values[args[index]] else {
            return Err(invalid());
        };
        let [Value::Usize(slot)] = fields.0.as_slice() else {
            return Err(invalid());
        };
        handles.get(slot).ok_or_else(invalid)
    };
    let (option, term) = match op {
        Operator::ProofQuery(GoalOp::Offload, output) => {
            let (Value::String(name), Value::I64(input), Value::String(device)) =
                (&values[args[1]], &values[args[2]], &values[args[3]])
            else {
                return Err(invalid());
            };
            let code = budget
                .search
                .request(name, device, *input)
                .map_err(|e| offload::diagnostic(step.pos, e))?;
            return Ok(optional(output, code.map(Value::I64)));
        }
        Operator::ProofQuery(GoalOp::NatValue, output) => {
            let n = goal
                .nat_value(argument(1)?)
                .map_err(|e| error(e.to_string()))?;
            return Ok(optional(output, n.map(Value::I64)));
        }
        Operator::ProofQuery(GoalOp::NatLit, output) => {
            let Value::I64(n) = values[args[1]] else {
                return Err(invalid());
            };
            (output, goal.mk_nat(n).map_err(|e| error(e.to_string()))?)
        }
        Operator::ProofQuery(op @ (GoalOp::NatAdd | GoalOp::NatMul), output) => {
            let name = if *op == GoalOp::NatAdd {
                "Nat.add"
            } else {
                "Nat.mul"
            };
            let term = goal
                .mk_nat_binary(name, argument(1)?, argument(2)?)
                .map_err(|e| error(e.to_string()))?;
            (output, term)
        }
        Operator::ProofDefEq => {
            let equal = goal
                .is_def_eq(argument(1)?, argument(2)?)
                .map_err(|e| error(format!("{e:#}")))?;
            return Ok(Value::Bool(equal));
        }
        Operator::ProofSide(right, option) => (
            option,
            goal.equality_sides()
                .map(|[a, b]| if *right { b } else { a }),
        ),
        Operator::ProofApp(option) => {
            let Value::String(name) = &values[args[1]] else {
                return Err(invalid());
            };
            let term = goal
                .mk_app(name, argument(2)?)
                .map_err(|e| error(e.to_string()))?;
            (option, term)
        }
        _ => return Err(invalid()),
    };
    let result = term.map(|term| {
        let slot = term.index();
        handles.insert(slot, term);
        handle(slot)
    });
    Ok(optional(option, result))
}

fn optional(option: &EnumType, result: Option<Value>) -> Value {
    // Both proof query signatures validate the Some, None variant order.
    Value::Variant(
        option.clone(),
        usize::from(result.is_none()),
        Values(result.into_iter().collect()),
    )
}

#[cfg(feature = "compiler")]
pub(crate) fn prove_target(
    project: &Project<'_>,
    goal: Goal,
    theorem: &str,
    strategy: &str,
) -> Result<String, Diagnostic> {
    let pos = Position::START;
    let (goal, term) = execute(project, 0, goal, theorem, strategy, pos)?;
    goal.solve(&term)
        .and_then(|proof| {
            let text = proof.emit()?;
            project.report_axioms(proof.axiom_report());
            Ok(text)
        })
        .inspect_err(|e| project.rejected_proof(theorem, e))
        .map_err(|e| Diagnostic::new("ProofError", pos, format!("{theorem}: {e:#}")))
}

fn run<'g>(
    project: &Project<'_>,
    owner: usize,
    proof: &'g Proof<'_>,
    name: &str,
    pos: Position,
) -> Result<Local<'g>, Diagnostic> {
    let goal = proof
        .open_goal()
        .map_err(|e| Diagnostic::new("ProofError", pos, format!("{e:#}")))?;
    let description = format!("{} in {}", proof.target_name(), proof.name());
    let (goal, term) = execute(project, owner, goal, &description, name, pos)?;
    // A propositional proof can only refer back to a source binding.
    if goal.target().index() == term.index() {
        return Ok(proof.target());
    }
    for ((ty, x), (local_ty, local_x)) in goal.hypotheses().zip(proof.hypotheses()) {
        if term.index() == ty.index() {
            return Ok(local_ty);
        }
        if term.index() == x.index() {
            return Ok(local_x);
        }
    }
    Err(Diagnostic::new(
        "ProofError",
        pos,
        "invalid proof candidate",
    ))
}

fn execute(
    project: &Project<'_>,
    owner: usize,
    goal: Goal,
    description: &str,
    name: &str,
    pos: Position,
) -> Result<(Goal, Term), Diagnostic> {
    #[cfg(feature = "query")]
    if let Some(query) = project.goal_query(owner) {
        query.observe(pos, goal.declaration(), name, || goal.proof_state());
    }
    let (goal, term) = try_execute(project, owner, goal, name, pos)?;
    let term = term.ok_or_else(|| {
        Diagnostic::new(
            "ProofError",
            pos,
            format!("{name} returned None, unsolved goal {description}"),
        )
        .with_proof_state(goal.proof_state())
    })?;
    Ok((goal, term))
}

impl Project<'_> {
    pub(crate) fn select_hypothesis(
        &self,
        owner: usize,
        goal: Goal,
        name: &str,
        pos: Position,
    ) -> anyhow::Result<Option<usize>> {
        let (goal, term) = try_execute(self, owner, goal, name, pos)
            .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[owner].source)))?;
        term.as_ref().map(|t| goal.hypothesis_slot(t)).transpose()
    }
}

fn try_execute(
    project: &Project<'_>,
    owner: usize,
    goal: Goal,
    name: &str,
    pos: Position,
) -> Result<(Goal, Option<Term>), Diagnostic> {
    let error = |message: String| Diagnostic::new("ProofError", pos, message);
    if let Some(Item::Function(m, i)) = project.resolve_item(owner, name, pos, None)?
        && project.is_context_strategy(m, &project.modules[m].file.functions[i])?
    {
        return writable::single(project, owner, goal, name, pos, FunctionId::Free(m, i));
    }
    let context = Rc::new(RefCell::new(Context {
        goal,
        handles: HashMap::new(),
    }));
    let slot = evaluate(project, owner, context.clone(), name, pos)?;
    let mut context = Rc::try_unwrap(context)
        .map_err(|_| error("tactic context escaped".to_owned()))?
        .into_inner();
    let term = slot
        .map(|id| {
            context
                .handles
                .remove(&id)
                .ok_or_else(|| error("invalid proof candidate".to_owned()))
        })
        .transpose()?;
    Ok((context.goal, term))
}

fn unknown_strategy(name: &str) -> String {
    let mut message = format!("unknown proof strategy {name}");
    if matches!(name, "auto" | "grind" | "omega") {
        message.push_str(
            ". This tactic belongs in a local proof block inside fn. In proof fn use exact, rw or an imported proof strategy",
        );
    }
    message
}

fn evaluate(
    project: &Project<'_>,
    owner: usize,
    context: Rc<RefCell<Context>>,
    name: &str,
    pos: Position,
) -> Result<Option<usize>, Diagnostic> {
    let error = |message: String| Diagnostic::new("ProofError", pos, message);
    let Some(Item::Function(m, i)) = project.resolve_item(owner, name, pos, None)? else {
        return Err(error(unknown_strategy(name)));
    };
    if !project.is_goal_strategy(m, &project.modules[m].file.functions[i])? {
        return Err(error(format!(
            "{name} must be a const fn from Goal to Option<Expr>"
        )));
    }
    let expr_ty = expr();
    let hypothesis_ty = hypothesis();
    let (target, items) = {
        let Context { goal, handles, .. } = &mut *context.borrow_mut();
        let mut register = |term: Term| {
            let slot = term.index();
            handles.insert(slot, term);
            handle(slot)
        };
        let target = register(goal.target());
        let items = goal
            .hypotheses()
            .map(|(ty, term)| {
                Value::Struct(
                    hypothesis_ty.clone(),
                    Values(vec![register(ty), register(term)]),
                )
            })
            .collect::<Vec<_>>();
        (target, items)
    };
    let goal = Value::Struct(goal(), Values(vec![target, Value::I64(items.len() as i64)]));

    let mut budget = Budget::new(project.constants.limits);
    budget.proof = Some(context);
    let value = interpret(
        project,
        owner,
        FunctionId::Free(m, i),
        name,
        pos,
        budget,
        items,
        vec![goal],
    )?;
    if let Value::Variant(ty, tag, fields) = value {
        match (ty.0.variants[tag].name.as_str(), fields.0.as_slice()) {
            ("None", []) => return Ok(None),
            ("Some", [Value::Struct(s, v)]) if *s == expr_ty => {
                if let [Value::Usize(slot)] = v.0.as_slice() {
                    return Ok(Some(*slot));
                }
            }
            _ => {}
        }
    }
    Err(error("invalid proof candidate".into()))
}

// The standard search loop is a fixed program. Its parameters, local
// hypotheses, rules and limits are runtime inputs. Never retain the
// interpreter, its expression handles, any answer or a solver callback.
pub(super) struct SearchProgram {
    owner: usize,
    function: FunctionId,
    program: super::Checked,
    blocks: Vec<Vec<usize>>,
    inputs: Vec<usize>,
    expected: Ty,
}

impl SearchProgram {
    fn accepts(&self, owner: usize, function: FunctionId, args: &[Value]) -> bool {
        self.owner == owner
            && self.function == function
            && self.inputs.len() == args.len()
            && self
                .inputs
                .iter()
                .zip(args)
                .all(|(&id, value)| self.program.steps[id].ty == value.ty())
    }

    fn clear_inputs(&mut self) {
        for &id in &self.inputs {
            self.program.steps[id].instruction = Instruction::Literal(Value::Null);
        }
    }
}

fn run_proof(
    program: &super::Checked,
    blocks: &[Vec<usize>],
    mut state: super::Interpreter,
    pos: Position,
    expected: &Ty,
) -> Result<Value, Diagnostic> {
    let result = state.finish(program, blocks, pos, None)?;
    // A final primitive may have completed after the last block was charged.
    state.budget.search.check(pos)?;
    result
        .filter(|v| v.ty() == *expected)
        .ok_or_else(|| Diagnostic::new("ProofError", pos, "invalid proof strategy result"))
}

// Both signatures use the same const interpreter, limits and result checks.
// The hypothesis table also marks nested proof calls as interpreter-only.
fn interpret(
    project: &Project<'_>,
    owner: usize,
    function: FunctionId,
    name: &str,
    pos: Position,
    mut budget: Budget,
    items: Vec<Value>,
    arguments: Vec<Value>,
) -> Result<Value, Diagnostic> {
    let error = |message: &str| Diagnostic::new("ProofError", pos, message);
    let writable = budget.writable.is_some();
    budget.search = Search::new(project);
    // Nested const expressions can specialize user code, and try_solvers
    // can inline arbitrary functions. Only reuse the bundled vector entry
    // point without solver callbacks and without a pre-evaluated prefix.
    let reusable = items.is_empty()
        && matches!(function, FunctionId::Free(m, i) if project.is_standard(m)
            && project.modules[m].file.functions[i].name == "aesop")
        && budget
            .writable
            .as_ref()
            .is_some_and(|shared| shared.borrow().reusable_search());
    if reusable
        && let Some(mut cached) = project.constants.search_program.take()
        && cached.accepts(owner, function, &arguments)
    {
        budget
            .writable
            .as_ref()
            .unwrap()
            .borrow_mut()
            .record_program_cache(true);
        for (&id, value) in cached.inputs.iter().zip(arguments) {
            cached.program.steps[id].instruction = Instruction::Literal(value);
            cached.program.steps[id].pos = pos;
        }
        let state = super::Interpreter {
            budget,
            ..Default::default()
        };
        let result = run_proof(
            &cached.program,
            &cached.blocks,
            state,
            pos,
            &cached.expected,
        );
        cached.clear_inputs();
        project.constants.search_program.replace(Some(cached));
        return result;
    }
    if reusable {
        budget
            .writable
            .as_ref()
            .unwrap()
            .borrow_mut()
            .record_program_cache(false);
    }
    let mut compiler = Compiler::new(project);
    compiler.const_eval = true;
    compiler.const_progress.start(owner, pos, budget);
    // Load once before entering any loop. Projecting an array field at each
    // lookup would copy all of the hypotheses on every iteration.
    let array = RecordType::array(Ty::Struct(hypothesis()), items.len()).map_err(error)?;
    let table = Instruction::Literal(Value::Struct(array, Values(items)));
    compiler.const_progress.proof_hypotheses = Some(compiler.push(owner, table, pos)?);
    let inputs = arguments
        .into_iter()
        .map(|arg| compiler.push(owner, Instruction::Literal(arg), pos))
        .collect::<Result<Vec<_>, _>>()?;
    let mut labels = vec![Argument::default(); inputs.len()];
    if writable {
        labels[0].access = Access::Receiver;
    }
    let places = vec![None; inputs.len()];
    let mut names = Locals::default();
    let call = Call {
        name,
        pos,
        arguments: &labels,
        places: &places,
        types: &[],
    };
    let parameters = reusable.then(|| inputs.clone());
    let result = compiler.call_function(owner, function, None, call, inputs, &mut names)?;
    let expected = if writable {
        project.result_type(Ty::Null, Ty::Struct(writable::error_type()), pos)?
    } else {
        Ty::Enum(compiler.option_of(Ty::Struct(expr()), pos)?)
    };
    compiler.require_type(Some(expected.clone()), result, pos, name)?;
    let program = compiler.finish(result, 0, &names)?;
    validate_steps(&program.steps)?;
    let (blocks, state) = compiler.const_progress.into_parts(&program);
    let fresh = state.values.is_empty() && state.spent == 0;
    let result = run_proof(&program, &blocks, state, pos, &expected)?;
    if fresh && let Some(inputs) = parameters {
        let mut cached = SearchProgram {
            owner,
            function,
            program,
            blocks,
            inputs,
            expected,
        };
        cached.clear_inputs();
        project.constants.search_program.replace(Some(cached));
    }
    Ok(result)
}

fn proof_error(project: &Project<'_>, owner: usize, index: usize, e: anyhow::Error) -> Diagnostic {
    let module = &project.modules[owner];
    let decl = &module.file.proofs[index];
    let proof = &decl.proof;
    let step = e
        .downcast_ref::<airr_proof_ir::ProofStepLocation>()
        .filter(|s| s.declaration == project.proof_name(owner, proof.name()));
    let at = step
        .and_then(|s| decl.positions.get(s.token))
        .copied()
        .unwrap_or(decl.evidence);
    let reason = e.root_cause().to_string();
    let mut diagnostic = Diagnostic::new("ProofError", at, format!("{}: {reason}", proof.name()))
        .in_file(&module.source)
        .with_worker_hint(e.downcast_ref::<airr_proof_ir::WorkerHint>());
    if reason == "declaration frames limit exceeded" {
        diagnostic.message.push_str(
            ". The kernel exhausted its per-declaration budget. Split this proof or replace large constants with bounded parameters",
        );
    } else if let Some(name) = reason.strip_prefix("unknown proof declaration Nat.") {
        // Suggest an accessible theorem without changing name resolution or imports.
        let name = if name == "lt_of_not_ge" {
            "lt_of_not_le"
        } else {
            name
        };
        let path = format!("airr_math::Nat::{name}");
        if matches!(
            project.resolve_item(owner, &path, at, None),
            Ok(Some(Item::Proof(..)))
        ) {
            diagnostic.message.push_str(&format!(". Try {path}"));
        }
    }
    if let Some(search) = e.downcast_ref::<airr_proof_ir::SearchReport>() {
        diagnostic
            .details
            .get_or_insert_with(Default::default)
            .proof_search = Some(Box::new(search.clone()));
    }
    match step.and_then(|s| s.state.as_ref()) {
        Some(state) => {
            arithmetic::explain(project, owner, &mut diagnostic, state);
            let mut diagnostic = diagnostic.with_proof_state(state.clone());
            if step.is_some_and(|s| s.insertion) {
                diagnostic.details.as_mut().unwrap().insertion = true;
            }
            diagnostic
        }
        None if let ProofSource::Local(local) = proof => {
            diagnostic.with_proof_state(local.proof_state())
        }
        None if let Some(state) = e.downcast_ref::<airr_proof_ir::ProofState>() => {
            #[cfg(feature = "query")]
            if let Some(query) = project.goal_query(owner) {
                query.observe(at, proof.name(), "goal", || state.clone());
            }
            diagnostic.with_proof_state(state.clone())
        }
        None => diagnostic,
    }
}

fn check_claim<'a>(
    project: &Project<'a>,
    owner: usize,
    index: usize,
) -> Result<CheckedProof<'a>, Diagnostic> {
    let decl = &project.modules[owner].file.proofs[index];
    let proof = &decl.proof;
    let error = |e| proof_error(project, owner, index, e);
    use airr_proof_ir::ClaimEvidence;
    let claim = project
        .resolve_claim(owner, index)
        .inspect_err(|e| project.rejected_proof(&project.proof_name(owner, proof.name()), e))
        .map_err(error)?;
    let options = project.proof_options();
    let name = claim.root.as_str();
    let reject = |e: &anyhow::Error| project.rejected_proof(name, e);
    #[cfg(feature = "compiler")]
    if project.cfg.preview.conditional {
        let hypotheses = project.conditional_hypotheses(&claim);
        if !hypotheses.is_empty() {
            project.build_claim(&claim)
                .and_then(|env| env.check_conditional(name, &hypotheses, options))
                .map_err(error)?;
            return Ok(CheckedProof::Pending);
        }
    }
    let solved = match claim.evidence() {
        ClaimEvidence::Axiom => {
            project
                .build_claim(&claim)
                .and_then(|env| env.check_custom_axiom(name, options.policy))
                .inspect_err(reject)
                .map_err(error)?;
            return Ok(CheckedProof::Axiom);
        }
        ClaimEvidence::Strategy(strategy) => {
            let goal = project
                .build_claim(&claim)
                .and_then(|env| env.into_goal_with_policy(name, options))
                .inspect_err(reject)
                .map_err(error)?;
            let (goal, term) = execute(project, owner, goal, name, strategy, decl.evidence)?;
            goal.solve(&term)
        }
        _ => project.solve_source_claim(&claim, options),
    }
    .inspect_err(reject)
    .map_err(error)?;
    project.report_axioms(solved.axiom_report());
    Ok(CheckedProof::Solved(Box::new(solved)))
}

impl Project<'_> {
    pub(in crate::check) fn integer_theorem(
        &self,
        owner: usize,
        index: usize,
        args: &[airr_proof_ir::vc::V],
        at: Position,
    ) -> Result<(String, Vec<airr_proof_ir::vc::V>, airr_proof_ir::vc::V), Diagnostic> {
        #[cfg(feature = "compiler")]
        if self.cfg.preview.conditional && self.cfg.preview.proof(owner, &self.modules[owner].file.proofs[index]) {
            let (name, (premises, conclusion)) = self.claim_environment(owner, index)
                .and_then(|(env, name)| {
                    let goal = env.into_goal_with_policy(&name, self.proof_options())?;
                    Ok((name, goal.integer_obligation(args)?))
                }).map_err(|why| proof_error(self, owner, index, why))?;
            return Ok((name, premises, conclusion));
        }
        let Some(root) = self.contract_theorem(owner, index)? else {
            return Err(Diagnostic::new(
                "VerificationError",
                at,
                "expected a checked, axiom-free integer theorem",
            ));
        };
        let checked = self.constants.contract_theorems.borrow();
        let (premises, conclusion) =
            checked[&(owner, index)]
                .integer_instance(args)
                .map_err(|why| {
                    Diagnostic::new("VerificationError", at, format!("applying {root}: {why}"))
                })?;
        Ok((root, premises, conclusion))
    }

    // Check an explicit proof on demand. A strategy may need executable
    // constants, which are evaluated after contracts. Keep its ordinary VC.
    pub(in crate::check) fn contract_theorem(
        &self,
        owner: usize,
        index: usize,
    ) -> Result<Option<String>, Diagnostic> {
        use airr_proof_ir::ClaimEvidence;
        // A lock update runs before the package has an axiom policy.
        // During that review only the concrete VC may certify a contract.
        if self.contracts.borrow().reviewing_axioms {
            return Ok(None);
        }
        let equation;
        let claim = match &self.modules[owner].file.proofs[index].proof {
            ProofSource::Claim(c) => c,
            ProofSource::Equation(eq) => {
                let Ok(c) = airr_proof_ir::Claim::from_equation(eq) else { return Ok(None) };
                equation = c;
                &equation
            }
            _ => return Ok(None),
        };
        // A single call such as ring() initially looks like a whole-term
        // strategy. Resolution can lower it to ordinary kernel proof steps.
        // Do not execute a runtime-dependent strategy during contract checking.
        if matches!(claim.evidence, ClaimEvidence::Axiom)
            || matches!(claim.evidence, ClaimEvidence::Strategy(_))
                && !matches!(
                    self.resolve_claim(owner, index)
                        .map_err(|why| proof_error(self, owner, index, why))?
                        .evidence(),
                    ClaimEvidence::Term(_) | ClaimEvidence::Steps(_)
                )
        {
            return Ok(None);
        }
        let key = (owner, index);
        let proofs = &self.constants.contract_theorems;
        if !proofs.borrow().contains_key(&key) {
            let CheckedProof::Solved(solution) = check_claim(self, owner, index)? else {
                return Ok(None);
            };
            proofs.borrow_mut().insert(key, solution);
        }
        let checked = proofs.borrow();
        let report = checked[&key].axiom_report();
        // Runtime contracts must remain valid without mathematical axioms,
        // even in a package that explicitly grants some to its proof library.
        Ok(matches!(report.used.as_deref(), Some([])).then(|| report.root.clone()))
    }
}

pub(crate) fn validate_proofs(
    project: &mut Project<'_>,
    verified_math: bool,
) -> Result<(), Diagnostic> {
    for owner in 0..project.modules.len() {
        let module = &project.modules[owner];
        // Single-file mode and explicit local --used-proofs previews check
        // math dependencies through resolve_claim at the point of use.
        // A preview batch may already have verified this exact dependency.
        // Owned declarations and certificate export always start fresh.
        if module.file.proofs.is_empty()
            || project.check_math_on_demand(owner)
            || (verified_math && project.imported_math(owner))
        {
            continue;
        }
        let mut checked = Vec::new();
        // A solution owns its entire proof environment. The single-file
        // frontend never exports evidence, so release it after validation.
        let mut retain = |proof| {
            if !project.cfg.single_file {
                checked.push(proof);
            }
        };
        for (index, decl) in module.file.proofs.iter().enumerate() {
            let proof = &decl.proof;
            let error = |e| proof_error(project, owner, index, e);
            #[cfg(feature = "compiler")]
            if project.cfg.preview.proof(owner, decl) {
                // Open the statement just as a strategy would, then discard
                // the goal. No tactic runs and no term is available for reuse.
                match proof {
                    ProofSource::Claim(_) => {
                        let (env, name) = project.claim_environment(owner, index).map_err(error)?;
                        env.into_goal_with_policy(&name, project.proof_options())
                            .map_err(error)?;
                    }
                    ProofSource::Local(proof) => {
                        proof.open_goal().map_err(error)?;
                    }
                    ProofSource::Dependent(eq) => {
                        let name = project.proof_name(owner, eq.name);
                        project
                            .open_dependent(owner, &name, &decl.positions, eq)
                            .map_err(error)?;
                    }
                    ProofSource::Equation(eq) => {
                        crate::check::inductive::open_equation(project, owner, decl, eq)
                            .map_err(|e| e.in_file(&module.source))?;
                    }
                    ProofSource::Indexed(_) => {
                        return Err(error(anyhow::anyhow!(
                            "plan() is unsupported for indexed evidence"
                        )));
                    }
                }
                retain(CheckedProof::Pending);
                continue;
            }
            if matches!(proof, ProofSource::Claim(_)) || project.source_application(owner, index)? {
                let prior = project
                    .constants
                    .contract_theorems
                    .borrow_mut()
                    .remove(&(owner, index));
                retain(match prior {
                    Some(solution) => CheckedProof::Solved(solution),
                    None => check_claim(project, owner, index)?,
                });
                continue;
            }
            let proof = match proof {
                ProofSource::Claim(_) => unreachable!("handled above"),
                ProofSource::Local(proof) => proof,
                ProofSource::Dependent(eq) => {
                    let name = project.proof_name(owner, eq.name);
                    let reject = |e: &anyhow::Error| project.rejected_proof(&name, e);
                    #[cfg(feature = "compiler")]
                    let opened = project.open_dependent(owner, &name, &decl.positions, eq);
                    #[cfg(not(feature = "compiler"))]
                    let opened = eq.open(&name, project.proof_options(), |_| {
                        anyhow::bail!("external proof libraries require the native compiler")
                    });
                    let (goal, explicit) = opened.inspect_err(reject).map_err(error)?;
                    let (goal, term) = if let Some(strategy) = eq.strategy() {
                        execute(project, owner, goal, &name, strategy, decl.evidence)
                            .map_err(|e| e.in_file(&module.source))?
                    } else {
                        #[cfg(feature = "query")]
                        if let Some(query) = project.goal_query(owner) {
                            query.observe(decl.evidence, eq.name, "term", || goal.proof_state());
                        }
                        (goal, explicit.expect("explicit dependent proof"))
                    };
                    let solved = goal.solve(&term).inspect_err(reject).map_err(error)?;
                    project.report_axioms(solved.axiom_report());
                    retain(CheckedProof::Solved(Box::new(solved)));
                    continue;
                }
                ProofSource::Indexed(proof) => {
                    let solution =
                        crate::check::inductive::prove_indexed(project, owner, decl, proof)
                            .map_err(|e| e.in_file(&module.source))?;
                    project.report_axioms(solution.axiom_report());
                    retain(CheckedProof::Solved(Box::new(solution)));
                    continue;
                }
                ProofSource::Equation(eq) => {
                    if let EquationEvidence::Apply(_) = &eq.evidence {
                        let solution =
                            crate::check::inductive::prove_application(project, owner, decl)
                                .map_err(|e| e.in_file(&module.source))?;
                        project.report_axioms(solution.axiom_report());
                        retain(CheckedProof::Solved(Box::new(solution)));
                        continue;
                    }
                    let (goal, explicit) =
                        crate::check::inductive::open_equation(project, owner, decl, eq)
                            .map_err(|e| e.in_file(&module.source))?;
                    let (goal, term) = match &eq.evidence {
                        EquationEvidence::Strategy(name) => {
                            execute(project, owner, goal, eq.name, name, decl.evidence)
                                .map_err(|e| e.in_file(&module.source))?
                        }
                        EquationEvidence::Apply(_) => unreachable!("handled above"),
                        EquationEvidence::Refl(_) => {
                            #[cfg(feature = "query")]
                            if let Some(query) = project.goal_query(owner) {
                                query.observe(decl.evidence, eq.name, "Eq::refl", || {
                                    goal.proof_state()
                                });
                            }
                            (goal, explicit.expect("explicit Eq::refl"))
                        }
                    };
                    let solution = goal.solve(&term).map_err(error)?;
                    project.report_axioms(solution.axiom_report());
                    retain(CheckedProof::Solved(Box::new(solution)));
                    continue;
                }
            };
            let resolved = if let Some(name) = proof.strategy() {
                let term = run(project, owner, proof, name, decl.evidence)
                    .map_err(|e| e.in_file(&module.source))?;
                proof.with_candidate(term).map_err(error)?
            } else {
                #[cfg(feature = "query")]
                if let Some(query) = project.goal_query(owner) {
                    query.observe(decl.evidence, proof.name(), "term", || proof.proof_state());
                }
                proof.clone()
            };
            let report = resolved
                .check_with_policy(project.proof_policy.clone())
                .inspect_err(|e| project.rejected_proof(resolved.name(), e))
                .map_err(error)?;
            project.report_axioms(&report);
            retain(CheckedProof::Local(resolved));
        }
        project.modules[owner].checked_proofs = checked;
    }
    Ok(())
}
