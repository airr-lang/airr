//! Writable tactics use the ordinary const interpreter. Only this invocation
//! owns the goal, its expression handles, and any speculative assignments.
use super::*;
use crate::value::{Element, EnumType, ProofOp};
use airr_proof_ir::{ProofCall, Refinement};
use anyhow::{Context as _, Result as Checked, bail, ensure};

mod state;
use state::Backend;
pub(in crate::check::constants) use state::Writable;

pub(super) fn context() -> RecordType {
    record("ProofContext", &[("#context", Ty::Null)])
}

pub(super) fn error_type() -> RecordType {
    record("ProofError", &[("#message", Ty::String)])
}

pub(super) fn saved() -> RecordType {
    record("SavedState", &[("#slot", Ty::Usize)])
}

pub(super) fn mvar() -> RecordType {
    record("MVarId", &[("#slot", Ty::Usize)])
}

pub(super) fn candidate() -> RecordType {
    record("ProofCandidate", &[("#slot", Ty::Usize)])
}

impl Function<'_> {
    // At a by-block call the entire list of proof arguments can be collected
    // into one vector. Ordinary AirR calls still pass the vector explicitly.
    pub(crate) fn takes_proof_list(&self) -> bool {
        self.parameters.len() == 2
            && matches!(&self.parameters[1].ty,
                Some(TypeName::Applied { constructor, arguments })
                    if constructor == "Vec"
                        && matches!(arguments.as_slice(), [TypeName::Named(n)] if n == "Expr"))
    }
}

impl Project<'_> {
    pub(crate) fn is_context_strategy(
        &self,
        owner: usize,
        f: &Function<'_>,
    ) -> Result<bool, Diagnostic> {
        if !f.const_only
            || f.generics.contains(&"ProofContext")
            || !matches!(f.parameters.first().and_then(|p| p.ty.as_ref()), Some(TypeName::Named(n)) if n == "ProofContext")
            || self
                .resolve_item(owner, "ProofContext", f.pos, None)?
                .is_some()
        {
            return Ok(false);
        }
        let p = &f.parameters[0];
        let result = match &f.returns {
            Some(TypeName::Applied {
                constructor,
                arguments,
            }) if matches!(arguments.as_slice(), [TypeName::Named(ok),TypeName::Named(err)] if ok=="Null" && err=="ProofError") => {
                self.resolve_item(owner, constructor, f.pos, None)?
                    == Some(self.std_item(&["result", "Result"], f.pos)?)
            }
            _ => false,
        };
        if !p.mutable
            || p.reference
            || p.default.is_some()
            || !result
            || f.is_generic()
            || f.raises.is_some()
            || f.infer_raises
            || f.return_origins.is_reference()
            || f.parameters[1..].iter().any(|a| {
                a.mutable
                    || a.reference
                    || a.default.is_some()
                    || (!f.takes_proof_list()
                        && !matches!(&a.ty, Some(TypeName::Named(n)) if n=="Expr"))
            })
        {
            return Err(Diagnostic::new(
                "TypeError",
                f.pos,
                "expected const fn name(mut ctx: ProofContext, ...) -> Result<Null, ProofError> with Expr arguments or one Vec<Expr>",
            ));
        }
        Ok(true)
    }
}

impl Compiler<'_, '_> {
    pub(super) fn context_method(
        &mut self,
        module: usize,
        receiver: usize,
        call: Call<'_>,
        args: &[usize],
    ) -> Result<usize, Diagnostic> {
        use ProofOp::*;
        if self.const_progress.nested_block {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                "use ProofContext in the strategy body, outside nested const evaluation",
            ));
        }
        if matches!(call.name, "apply" | "close_main_goal" | "rewrite")
            && let [arg] = args
            && let Ty::Struct(ty) = &self.steps[*arg].ty
            && ty.0.module == MODULE
            && ty.0.name == "ProofCandidate"
        {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                "expected a proof expression, got ProofCandidate. Read candidate.value()? and construct evidence",
            ));
        }
        let e = Ty::Struct(expr());
        let (op, ty) = match call.name {
            "value" => (CandidateValue, Ty::I64),
            "nat_value" => (NatValue, Ty::I64),
            "witness" => (Witness, Ty::Null),
            "get_main_target" => (Target, e),
            "get_target" => (GoalTarget, e),
            "get_main_goal" => (MainGoal, Ty::Struct(mvar())),
            "get_goals" | "get_unsolved_goals" => (Goals, Ty::Vector(Element::Struct(mvar()))),
            "get_lctx" => (Locals, Ty::Vector(Element::Struct(hypothesis()))),
            "find_local_decl_with_type" => (
                FindLocal,
                Ty::Enum(self.option_of(Ty::Struct(hypothesis()), call.pos)?),
            ),
            "as_eq" => (AsEq, Ty::Struct(RecordType::tuple(vec![e; 2]))),
            "is_def_eq" => (DefEq, Ty::Bool),
            "mk_eq_refl" => (Refl, e),
            "lemma" => (Lemma, e),
            "normalize_nat" => (NormalizeNat, Ty::Null),
            "nat_linear_rows" => (NatLinearRows, Ty::Vector(Element::I64)),
            "nat_combination" => (NatCombination, Ty::Null),
            "apply" => (Apply, Ty::Null),
            "rewrite" => (Rewrite, Ty::Bool),
            "simplify" => (Simplify, Ty::Bool),
            "same_target" => (SameTarget, Ty::Bool),
            "close_main_goal" => (Close, Ty::Null),
            "done" => (Done, Ty::Null),
            "fail" => (Fail, Ty::Null),
            "save_state" => (Save, Ty::Struct(saved())),
            "restore" => (Restore, Ty::Null),
            _ => {
                return Err(Diagnostic::new(
                    "TypeError",
                    call.pos,
                    format!("invalid proof operation {}", call.name),
                ));
            }
        };
        let Ty::Enum(out) = self
            .project
            .result_type(ty, Ty::Struct(error_type()), call.pos)?
        else {
            unreachable!()
        };
        let mut operands = vec![receiver];
        operands.extend(args);
        self.push(
            module,
            Instruction::Apply(Operator::ProofContext(op, out), operands),
            call.pos,
        )
    }
}

impl Project<'_> {
    pub(crate) fn execute_context_step(
        &self,
        owner: usize,
        call: &ProofCall,
        pos: Position,
        steps: Refinement,
    ) -> Checked<(Refinement, Result<(), String>)> {
        let diagnostic = |e: Diagnostic| anyhow::anyhow!("{}", e.at(&self.modules[owner].source));
        let name = &call.action.text;
        let Some(Item::Function(m, i)) = self
            .resolve_item(owner, name, pos, None)
            .map_err(diagnostic)?
        else {
            bail!("unknown proof strategy {name}");
        };
        let mut context = Writable::new(Backend::Steps(steps), self);
        let arguments = context.arguments(call)?;
        let (context, outcome) = evaluate_context(
            self,
            owner,
            name,
            pos,
            FunctionId::Free(m, i),
            context,
            arguments,
        )
        .map_err(diagnostic)?;
        let Backend::Steps(steps) = context.backend else {
            unreachable!()
        };
        Ok((steps, outcome))
    }
}

pub(super) fn single(
    project: &Project<'_>,
    owner: usize,
    goal: Goal,
    name: &str,
    pos: Position,
    function: FunctionId,
) -> Result<(Goal, Option<Term>), Diagnostic> {
    let context = Writable::new(Backend::Single(goal), project);
    let (context, outcome) =
        evaluate_context(project, owner, name, pos, function, context, vec![])?;
    let Backend::Single(goal) = context.backend else {
        unreachable!()
    };
    if let Err(message) = outcome {
        return Err(
            Diagnostic::new("ProofError", pos, format!("{name}: {message}"))
                .with_proof_state(goal.proof_state()),
        );
    }
    if context.closed.is_none() {
        return Err(
            Diagnostic::new("ProofError", pos, format!("{name}: unsolved proof goal"))
                .with_proof_state(goal.proof_state()),
        );
    }
    Ok((goal, context.closed))
}

fn variant(ty: &EnumType, name: &str, values: Vec<Value>) -> Value {
    let tag =
        ty.0.variants
            .iter()
            .position(|v| v.name == name)
            .expect("checked proof result");
    Value::Variant(ty.clone(), tag, Values(values))
}
pub(in crate::check::constants) fn operation(
    step: &super::super::Step,
    op: ProofOp,
    output: &EnumType,
    args: &[usize],
    values: &[Value],
    budget: &Budget,
) -> Result<Value, Diagnostic> {
    let error = |s: String| Diagnostic::new("ProofError", step.pos, s);
    let ctx = budget
        .writable
        .as_ref()
        .ok_or_else(|| error("missing writable proof context".into()))?;
    let args: Vec<_> = args.iter().map(|&i| &values[i]).collect();
    let mut ctx = ctx.borrow_mut();
    budget.charge(ctx.work(op), step.pos)?;
    let result = ctx
        .run(op, &output.0.arguments[0], &args)
        .map_err(|e| error(format!("{e:#}")))?;
    Ok(match result {
        Ok(v) => {
            budget.check_fields(step, std::iter::once(&v))?;
            variant(output, "Ok", vec![v])
        }
        Err(msg) => variant(
            output,
            "Err",
            vec![Value::Struct(
                error_type(),
                Values(vec![Value::String(msg.into())]),
            )],
        ),
    })
}

fn evaluate_context(
    project: &Project<'_>,
    owner: usize,
    name: &str,
    pos: Position,
    function: FunctionId,
    context: Writable,
    mut arguments: Vec<Value>,
) -> Result<(Writable, Result<(), String>), Diagnostic> {
    let error = |message: &str| Diagnostic::new("ProofError", pos, message);
    let mut budget = Budget::new(project.constants.limits);
    let shared = Rc::new(RefCell::new(context));
    budget.writable = Some(shared.clone());
    if let FunctionId::Free(m, i) = function
        && project.modules[m].file.functions[i].takes_proof_list()
    {
        arguments = vec![Value::Vector(Element::Struct(expr()), Values(arguments))];
    }
    arguments.insert(0, Value::Struct(self::context(), Values(vec![Value::Null])));
    let value = interpret(
        project,
        owner,
        function,
        name,
        pos,
        budget,
        vec![],
        arguments,
    )?;
    let Value::Variant(ty, tag, payload) = value else {
        return Err(error("expected a proof strategy result"));
    };
    let outcome = match (ty.0.variants[tag].name.as_str(), &payload.0[..]) {
        ("Ok", [Value::Null]) => Ok(()),
        ("Err", [Value::Struct(_, fields)]) if let [Value::String(msg)] = &fields.0[..] => {
            Err(msg.to_string())
        }
        _ => return Err(error("invalid proof strategy result")),
    };
    let ctx = Rc::try_unwrap(shared)
        .map_err(|_| error("proof context escaped"))?
        .into_inner();
    Ok((ctx, outcome))
}
