//! Writable tactics use the ordinary const interpreter. Only this invocation
//! owns the goal, its expression handles, and any speculative assignments.
use super::*;
use crate::value::{Element, EnumType, ProofOp};
use airr_proof_ir::{ProofCall, Refinement, WorkerHint};
use anyhow::{Context as _, Result as Checked, bail, ensure};
#[cfg(all(feature = "wasm", target_arch = "wasm32", target_os = "unknown"))]
use crate::wasm::SearchInstant;
#[cfg(not(all(feature = "wasm", target_arch = "wasm32", target_os = "unknown")))]
use std::time::Instant as SearchInstant;

mod callbacks;
mod hints;
mod state;
use state::Backend;
pub(in crate::check::constants) use state::Writable;

pub(super) fn context() -> RecordType {
    record("ProofContext", &[("#context", Ty::Null)])
}

pub(super) fn meta() -> RecordType {
    record("ProofMeta", &[("#meta", Ty::Null)])
}

pub(super) fn error_type() -> RecordType {
    record(
        "ProofError",
        &[
            ("#message", Ty::String),
            ("#hint", Ty::Vector(Element::String)),
        ],
    )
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
        if !self.is_context_helper(owner, f)? {
            return Ok(false);
        }
        // A by-block supplies proof terms only. Ordinary const callers and
        // named callbacks can also pass typed configuration values.
        if !f.takes_proof_list()
            && f.parameters[1..]
                .iter()
                .any(|a| !matches!(&a.ty, Some(TypeName::Named(n)) if n == "Expr"))
        {
            return Err(context_signature_error(f.pos));
        }
        Ok(true)
    }

    pub(crate) fn is_context_helper(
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
            || f.parameters[1..]
                .iter()
                .any(|a| a.mutable || a.reference || a.default.is_some() || a.ty.is_none())
        {
            return Err(context_signature_error(f.pos));
        }
        Ok(true)
    }
}

fn context_signature_error(pos: Position) -> Diagnostic {
    Diagnostic::new(
        "TypeError",
        pos,
        "expected const fn name(mut ctx: ProofContext, ...) -> Result<Null, ProofError> with Expr arguments or one Vec<Expr>",
    )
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
        if matches!(
            call.name,
            "apply" | "apply_inferred" | "close_main_goal" | "rewrite"
        ) && let [arg] = args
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
        let is_meta = matches!(&self.steps[receiver].ty, Ty::Struct(s) if s.0.name == "ProofMeta");
        let e = Ty::Struct(expr());
        let (op, ty) = match call.name {
            "value" => (CandidateValue, Ty::I64),
            "values" => (CandidateValues, Ty::Vector(Element::I64)),
            "bytes" => (CandidateBytes, Ty::Vector(Element::U8)),
            "entry" => (
                CandidateEntry,
                Ty::Struct(RecordType::tuple(vec![Ty::Bool, Ty::Nat, Ty::Nat])),
            ),
            "scaled_values" => (CandidateScaledValues, Ty::Vector(Element::I64)),
            "expr" => (CandidateExpr, e),
            "offload_vector" => (OffloadVector, Ty::Struct(candidate())),
            "offload_bytes" => (OffloadBytes, Ty::Struct(candidate())),
            "offload_matrix" => (OffloadMatrix, Ty::Struct(candidate())),
            "offload_sparse" => (OffloadSparse, Ty::Struct(candidate())),
            "offload_expr" => (OffloadExpr, Ty::Struct(candidate())),
            "has_worker" => (HasWorker, Ty::Bool),
            "fail_with_worker" => (FailWithWorker, Ty::Null),
            "nat_value" => (NatValue, Ty::I64),
            "witness" => (Witness, Ty::Null),
            "get_main_target" => (Target, e),
            "get_target" => (GoalTarget, e),
            "get_main_goal" => (MainGoal, Ty::Struct(mvar())),
            "get_goals" => (Goals, Ty::Vector(Element::Struct(mvar()))),
            "get_unsolved_goals" => (UnsolvedGoals, Ty::Vector(Element::Struct(mvar()))),
            "new_goal" => (NewGoal, Ty::Struct(mvar())),
            "mk_fresh_expr_mvar" => (MkFreshExprMVar, e),
            "mk_mvar" => (MkMVar, e),
            "checked_assign" => (CheckedAssign, Ty::Null),
            "finish" => (Finish, Ty::Vector(Element::Struct(mvar()))),
            "get_lctx" => (Locals, Ty::Vector(Element::Struct(hypothesis()))),
            "get_local_decls" => (LocalDecls, Ty::Vector(Element::Struct(hypothesis()))),
            "get_local_instances" => (LocalInstances, Ty::Vector(Element::Struct(hypothesis()))),
            "find_local_decl_with_type" => (
                FindLocal,
                Ty::Enum(self.option_of(Ty::Struct(hypothesis()), call.pos)?),
            ),
            "as_eq" => (AsEq, Ty::Struct(RecordType::tuple(vec![e; 2]))),
            "as_app" => (AsApp, Ty::Struct(RecordType::tuple(vec![e; 2]))),
            "infer_type" => (InferType, e),
            "const_name" => (ConstName, Ty::String),
            "mk_const" => (MkConst, e),
            "mk_nat" => (MkNat, e),
            "mk_app" => (MkApp, e),
            "forall_domain" => (ForallDomain, e),
            "exists_domain" => (ExistsDomain, e),
            "instantiate_forall" => (InstantiateForall, e),
            "instantiate_exists" => (InstantiateExists, e),
            "mk_forall" => (MkForall, e),
            "mk_lambda" => (MkLambda, e),
            "instantiate_mvars" => (InstantiateMVars, e),
            "is_def_eq" => (DefEq, Ty::Bool),
            "is_def_eq_readonly" => (DefEqReadonly, Ty::Bool),
            "can_unify" => (CanUnify, Ty::Bool),
            "mk_eq_refl" => (Refl, e),
            "lemma" => (Lemma, e),
            "normalize_nat" => (NormalizeNat, Ty::Null),
            "integer_elimination" => (IntegerElimination, Ty::Null),
            "nat_polynomial_elimination" => (NatPolynomialElimination, Ty::Null),
            "nat_linear_rows" => (NatLinearRows, Ty::Vector(Element::I64)),
            "nat_combination" => (NatCombination, Ty::Null),
            "nat_scaled_combination" => (NatScaledCombination, Ty::Null),
            "nat_lp_combination" => (NatLpCombination, Ty::Null),
            "nat_sos" => (NatSos, Ty::Null),
            "apply" => (Apply, Ty::Null),
            "apply_inferred" => (ApplyInferred, Ty::Null),
            "rewrite" => (Rewrite, Ty::Bool),
            "simp_rule" => (SimpRule, Ty::Bool),
            "is_simp_rule" => (IsSimpRule, Ty::Bool),
            "index_rules" => (IndexRules, Ty::Null),
            "next_rule" => (NextRule, Ty::I64),
            "search_node" => (
                SearchNode,
                Ty::Struct(RecordType::tuple(vec![Ty::I64, Ty::Vector(Element::I64)])),
            ),
            "resume_node" => (ResumeNode, Ty::Null),
            "rule_penalties" => (RulePenalties, Ty::Vector(Element::I64)),
            "search_option" => (
                SearchOption,
                args.get(1)
                    .map(|&i| self.steps[i].ty.clone())
                    .unwrap_or(Ty::I64),
            ),
            "simplify" => (Simplify, Ty::Bool),
            "same_target" => (SameTarget, Ty::Bool),
            "same_goals" => (SameGoals, Ty::Bool),
            "same_rule" => (SameRule, Ty::Bool),
            "same_term" => (SameTerm, Ty::Bool),
            "has_mvars" => (HasMVars, Ty::Bool),
            "close_main_goal" => (Close, Ty::Null),
            "done" => (Done, Ty::Null),
            "fail" if is_meta => (Fail, Ty::Vector(Element::Struct(mvar()))),
            "fail" => (Fail, Ty::Null),
            "save_state" => (Save, Ty::Struct(saved())),
            "restore" => (Restore, Ty::Null),
            "focus"
            | "focus_and_done"
            | "intros_and_done"
            | "search_tree"
            | "try_solvers"
            | "all_goals"
            | "or_else"
            | "lift_meta_tactic"
            | "without_modifying_state" => {
                return self.proof_callbacks(module, receiver, call, args);
            }
            _ => {
                return Err(Diagnostic::new(
                    "TypeError",
                    call.pos,
                    format!("invalid proof operation {}", call.name),
                ));
            }
        };
        if is_meta && !op.meta_method() || !is_meta && op.requires_meta() {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                if is_meta {
                    format!("{} cannot be used in a ProofMeta callback", call.name)
                } else {
                    format!(
                        "{} requires a ProofMeta callback in lift_meta_tactic",
                        call.name
                    )
                },
            ));
        }
        self.push_proof_op(module, receiver, op, ty, args, call.pos)
    }

    fn push_proof_op(
        &mut self,
        module: usize,
        receiver: usize,
        op: ProofOp,
        ty: Ty,
        args: &[usize],
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let Ty::Enum(out) = self
            .project
            .result_type(ty, Ty::Struct(error_type()), pos)?
        else {
            unreachable!()
        };
        let mut operands = vec![receiver];
        if matches!(op, ProofOp::Lemma | ProofOp::MkConst) {
            let owner = self.project.modules[module].identity.clone();
            operands.push(self.push(
                module,
                Instruction::Literal(Value::String(owner.into())),
                pos,
            )?);
        }
        operands.extend(args);
        self.push(
            module,
            Instruction::Apply(Operator::ProofContext(op, out), operands),
            pos,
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
        report: Option<&str>,
    ) -> Checked<(Refinement, Result<(), String>)> {
        let diagnostic = |mut e: Diagnostic| {
            let hint = e.details.as_mut().and_then(|d| d.proof_worker.take());
            let error = anyhow::anyhow!("{}", e.at(&self.modules[owner].source));
            match hint {
                Some(hint) => error.context(hint),
                None => error,
            }
        };
        let name = &call.action.text;
        let Some(Item::Function(m, i)) = self
            .resolve_item(owner, name, pos, None)
            .map_err(diagnostic)?
        else {
            bail!(unknown_strategy(name));
        };
        let mut context = Writable::new(Backend::Steps(steps));
        let arguments = context.arguments(call)?;
        if context.tracing {
            context.solver_names = context
                .options
                .solvers
                .iter()
                .map(|&(m, i)| self.modules[m].file.functions[i].name.to_owned())
                .collect();
        }
        let goal = (context.options.suggest && report.is_some())
            .then(|| {
                let Backend::Steps(steps) = &context.backend else {
                    unreachable!()
                };
                steps.goals().next().zip(steps.target())
            })
            .flatten();
        let timer = context
            .options
            .config
            .iter()
            .any(|(k, v)| k == "timing" && *v == 1)
            .then(SearchInstant::now);
        let (mut context, outcome) = evaluate_context(
            self,
            owner,
            name,
            pos,
            FunctionId::Free(m, i),
            context,
            arguments,
        )
        .map_err(diagnostic)?;
        // A custom strategy can recover from a failed search. Only attach
        // the search diagnostic if its error reached the caller.
        if let Some(search) = &context.search {
            let matches_outcome = match (&search.reason, &outcome) {
                (Some(reason), Err(failure)) => failure.message == format!("{reason}{search}"),
                (None, Ok(())) => true,
                _ => false,
            };
            if !matches_outcome {
                context.search = None;
            }
        }
        if let Some(start) = timer {
            let ns = start.elapsed().as_nanos() as u64;
            context.report.push_str(&format!("  tactic_ns={ns}\n"));
            if let Some(search) = &mut context.search {
                search.tactic_ns = Some(ns);
            }
        }
        let print = !self.cfg.editor && !self.cfg.single_file;
        if print
            && !context.report.is_empty()
            && let Some(path) = report
        {
            self.report_search(format!(
                "search {path} ({name})\n{}",
                context.report.trim_end()
            ));
        }
        let Backend::Steps(mut steps) = context.backend else {
            unreachable!()
        };
        if let Some((slot, goal)) = goal
            && outcome.is_ok()
        {
            let suggestion = steps.checked_suggestion(slot, goal, &context.options.aliases);
            if print {
                let hint = match &suggestion {
                    Some(step) => format!("try {step}"),
                    None => "no short script passed replay".into(),
                };
                self.report_search(format!("{name}? {hint}"));
            }
            if let Some(search) = &mut context.search {
                search.suggestion = suggestion;
            }
        }
        if let Some(search) = &mut context.search {
            if context.tracing {
                search.trace = Some(context.report);
            }
            #[cfg(feature = "query")]
            if let Some(path) = report
                && let Some(query) = self.goal_query(owner)
            {
                query.search_report(path, pos, call.action.token, search);
            }
        }
        let outcome = outcome.map_err(|failure| {
            if let Some(hint) = failure.hint {
                steps.set_failure_hint(hint);
            }
            if let Some(search) = context.search {
                steps.set_failure_search(search);
            }
            failure.message
        });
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
    let context = Writable::new(Backend::Single(goal));
    let (context, outcome) =
        evaluate_context(project, owner, name, pos, function, context, vec![])?;
    let Backend::Single(goal) = context.backend else {
        unreachable!()
    };
    if let Err(failure) = outcome {
        return Err(
            Diagnostic::new("ProofError", pos, format!("{name}: {}", failure.message))
                .with_worker_hint(failure.hint.as_ref())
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
    ctx.check_search(op, values)
        .map_err(|e| error(e.to_string()))?;
    let hint = match op {
        ProofOp::FailWithWorker => {
            hints::suggestion(&args, &budget.search).map_err(|e| error(e.to_string()))?
        }
        ProofOp::EndScope => ctx.callback_hint(),
        _ => None,
    };
    let result = ctx
        .run(op, &output.0.arguments[0], &args, budget, step.pos)
        .map_err(|e| offload::diagnostic(step.pos, e))?;
    if ctx.tracing {
        ctx.trace_step(op, &args, &result)
            .map_err(|e| error(e.to_string()))?;
    }
    Ok(match result {
        Ok(v) => {
            budget.check_fields(step, std::iter::once(&v))?;
            variant(output, "Ok", vec![v])
        }
        Err(message) => variant(
            output,
            "Err",
            vec![hints::Failure { message, hint }.value()],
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
) -> Result<(Writable, Result<(), hints::Failure>), Diagnostic> {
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
        ("Err", [Value::Struct(_, fields)]) => Err(hints::Failure::from_fields(fields)
            .ok_or_else(|| error("invalid proof strategy error"))?),
        _ => return Err(error("invalid proof strategy result")),
    };
    let ctx = Rc::try_unwrap(shared)
        .map_err(|_| error("proof context escaped"))?
        .into_inner();
    Ok((ctx, outcome))
}
