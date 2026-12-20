//! Keep propositions off the runtime expression stack. A checked decision
//! produces one bool. Constructing a refined record consumes evidence only
//! in the checker, then passes just its data to the ordinary record layout.
use super::{
    Compiler, Diagnostic, Expr, Instruction, Item, Locals, Operator, Position, Target, Ty, Value,
};
use crate::parser::DirectCall;
use crate::value::NatOp;
use airr_proof_ir::{PredicateConstructor, ProofSource};

type Family = (usize, usize);
type Nodes<'s, 'a> = &'s [(Expr<'a>, Position)];

fn error(pos: Position, why: impl Into<String>) -> Diagnostic {
    Diagnostic::new("ProofError", pos, why)
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn proof_call(
        &mut self,
        module: usize,
        name: &str,
        target: Option<&Target>,
        nodes: Nodes<'_, 'a>,
        names: &mut Locals,
    ) -> Result<Option<(usize, usize)>, Diagnostic> {
        let pos = nodes[0].1;
        let (call, id, target) = match target {
            None if name == "decide" => {
                let invalid = || {
                    error(
                        pos,
                        "decide expects a proposition with an executable decision",
                    )
                };
                let call = DirectCall::prefix(nodes).ok_or_else(invalid)?;
                let prop = call
                    .single()
                    .and_then(DirectCall::exact)
                    .ok_or_else(invalid)?;
                let arg = prop.single().ok_or_else(invalid)?;
                if names.location(prop.name).is_some()
                    || names.borrowing_closures.contains_key(prop.name)
                {
                    return Err(invalid());
                }
                let Some(Item::Predicate(m, i)) =
                    self.project
                        .resolve_item(module, prop.name, pos, self.imports())?
                else {
                    return Err(invalid());
                };
                if !self.project.modules[m].file.predicates[i]
                    .family
                    .as_nat()
                    .is_some_and(|p| p.is_parity())
                {
                    return Err(error(
                        pos,
                        format!("no executable decision for {}", prop.name),
                    ));
                }
                let n = self.natural_input(module, arg, names)?;
                let op = Operator::Nat(NatOp::Even);
                let result = self.push(module, Instruction::Apply(op.clone(), vec![n]), pos)?;
                self.decisions.insert(result, (m, i));
                (call, result, Target::Builtin(op))
            }
            Some(target @ Target::Item(Item::Struct(owner, index)))
                if let Some(decl) = self.project.modules[*owner].file.structs.get(*index)
                    && decl.proof_field.is_some()
                    && decl.nat_bound().is_none() =>
            {
                let call = DirectCall::prefix(nodes)
                    .ok_or_else(|| error(pos, "expected named value and proof fields"))?;
                let id = self.proof_record(module, (*owner, *index), &call, names, pos)?;
                (call, id, target.clone())
            }
            _ => return Ok(None),
        };
        self.source_site(module, pos, id, Some(target));
        Ok(Some((id, call.len)))
    }

    fn natural_input(
        &mut self,
        module: usize,
        expr: Nodes<'_, 'a>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let flat = expr
            .iter()
            .all(|(node, _)| matches!(node, Expr::Number { .. } | Expr::Name(_) | Expr::Binary(_)));
        let id = self.value_expression(module, expr, names, false, flat)?;
        self.require_type(Some(Ty::Nat), id, expr[0].1, "predicate index")?;
        Ok(id)
    }

    pub(super) fn assume_decision(&self, condition: usize, names: &mut Locals) {
        let id = self.original_id(condition);
        if let Some(&family) = self.decisions.get(&id)
            && let Instruction::Apply(Operator::Nat(NatOp::Even), args) =
                &self.steps[id].instruction
        {
            names.proven.push((family, self.original_id(args[0])));
        }
    }

    fn proof_record(
        &mut self,
        module: usize,
        (owner, index): (usize, usize),
        call: &DirectCall<'_, 'a>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let project = self.project;
        project.check_public_fields(module, owner, index, None, pos)?;
        let decl = &project.modules[owner].file.structs[index];
        let field = decl.proof_field.as_ref().expect("checked proof record");
        let crate::parser::FieldClaim::Predicate(predicate) = &field.claim else {
            return Err(error(pos, "expected a predicate proof field"));
        };
        let family = project.field_predicate(owner, predicate, field.pos)?;
        let mut data = None;
        let mut evidence = None;
        for &(name, expr) in &call.args {
            match name {
                Some(n) if n == field.index && data.is_none() => data = Some(expr),
                Some(n) if n == field.name && evidence.is_none() => evidence = Some(expr),
                _ => {
                    return Err(error(
                        pos,
                        format!("expected fields {} and {}", field.index, field.name),
                    ));
                }
            }
        }
        let expr = data.ok_or_else(|| error(pos, format!("missing field {}", field.index)))?;
        let value = self.natural_input(module, expr, names)?;
        if let Some(proof) = evidence {
            let n = self.proof_index(value).ok_or_else(|| {
                error(
                    pos,
                    "a literal proof needs a known Nat index, use decide on a dynamic value",
                )
            })?;
            self.check_evidence(module, family, n, proof, names)?;
        } else if !names.proven.contains(&(family, self.original_id(value))) {
            return Err(error(
                pos,
                format!(
                    "missing proof {} for {}({})",
                    field.name, predicate, field.index
                ),
            ));
        }
        let layout = project.record_type(owner, index, vec![], &mut vec![])?;
        self.push(
            module,
            Instruction::Apply(Operator::Construct(layout), vec![value]),
            pos,
        )
    }

    fn proof_index(&self, mut id: usize) -> Option<usize> {
        let mut offset = 0usize;
        loop {
            match &self.original(id).instruction {
                Instruction::Literal(Value::Nat(n)) => {
                    return n.as_str().parse::<usize>().ok()?.checked_add(offset);
                }
                Instruction::Apply(Operator::Nat(NatOp::Succ), args) => {
                    offset += 1;
                    id = args[0];
                }
                _ => return None,
            }
        }
    }

    fn check_evidence(
        &self,
        module: usize,
        family: Family,
        n: usize,
        mut term: Nodes<'_, 'a>,
        names: &Locals,
    ) -> Result<(), Diagnostic> {
        let project = self.project;
        let predicate = &project.modules[family.0].file.predicates[family.1];
        let invalid = |pos| error(pos, format!("expected a proof of {}({n})", predicate.name));
        let pos = term[0].1;
        let nat = predicate.family.as_nat().ok_or_else(|| invalid(pos))?;
        let mut steps = vec![];
        loop {
            let at = term[0].1;
            let call = DirectCall::exact(term);
            let name = match (term, &call) {
                ([(Expr::Name(name), _)], _) => name.as_str(),
                (_, Some(call)) => call.name,
                _ => return Err(invalid(at)),
            };
            if names.location(name).is_some() || names.borrowing_closures.contains_key(name) {
                return Err(invalid(at));
            }
            let item = project.resolve_item(module, name, at, self.imports())?;
            if let Some(Item::Proof(m, i)) = item
                && steps.is_empty()
                && call.as_ref().is_some_and(|c| c.args.is_empty())
            {
                let decl = &project.modules[m].file.proofs[i];
                let ProofSource::Indexed(proof) = &decl.proof else {
                    return Err(invalid(at));
                };
                let [target, index] = proof.target.as_slice() else {
                    return Err(invalid(at));
                };
                if !proof.parameters.is_empty()
                    || project.resolve_item(m, &target.text, decl.pos, None)?
                        != Some(Item::Predicate(family.0, family.1))
                    || index.text.parse::<usize>().ok() != Some(n)
                {
                    return Err(invalid(at));
                }
                // Constant initializers run before module-wide proof validation.
                if project.modules[m].checked_proofs.get(i).is_none() {
                    super::inductive::prove_indexed(project, m, decl, proof)?;
                }
                return Ok(());
            }
            let Some(Item::ProofConstructor(m, i, tag)) = item else {
                return Err(invalid(at));
            };
            if (m, i) != family {
                return Err(invalid(at));
            }
            match (nat.constructors[tag], call) {
                (PredicateConstructor::Base(..), None) => break,
                (PredicateConstructor::Step { .. }, Some(call)) => {
                    let [(None, index), (None, inner)] = call.args.as_slice() else {
                        return Err(invalid(at));
                    };
                    let [
                        (
                            Expr::Number {
                                digits,
                                negative: false,
                            },
                            _,
                        ),
                    ] = *index
                    else {
                        return Err(invalid(at));
                    };
                    steps.push(digits.parse().map_err(|_| invalid(at))?);
                    term = inner;
                }
                _ => return Err(invalid(at)),
            }
        }
        let path = project.proof_name(family.0, predicate.name);
        nat.prove(&path, &format!("{path}.fieldEvidence"), n, &steps)
            .map_err(|e| {
                error(
                    pos,
                    format!("cannot prove {}({n}): {}", predicate.name, e.root_cause()),
                )
            })?;
        Ok(())
    }
}
