//! Specialize a read-only trait law to the record parameters of a lemma.
//! A matching impl identifies the operations. Only checked implementations
//! of the entire trait hierarchy can instantiate a kernel theorem.
use super::*;
use crate::modules::{ReadReceiver, TraitId, instances::ReadValue};
use crate::parser::{Exact, ExactArg};

struct ReadArgument<'a> {
    formal: &'a str,
    actual: &'a str,
    ty: &'a str,
}

struct Bindings {
    source: (usize, usize),
    arguments: Env,
}

impl Verifier<'_, '_> {
    // An explicit trait law has a single Self type.
    fn bind_observations(
        &mut self,
        s: &State,
        f: &Function<'_>,
        id: TraitId,
        args: &[ReadArgument<'_>],
        at: Position,
    ) -> Result<Bindings, Diagnostic> {
        let project = self.project;
        let required = project
            .validate_algebraic(id)
            .map_err(|e| error(at, format!("invalid observation trait: {e}")))?;
        if !required.contains(&id) {
            return Err(error(at, "expected a read-only trait"));
        }
        let mut receiver = None;
        for arg in args.iter().filter(|a| a.ty == "Self") {
            let Some(Term::Record(r)) = s.vars.get(arg.actual) else {
                return Err(error(at, "expected a record for Self"));
            };
            let (.., first) = receiver.get_or_insert((arg.actual, r));
            if r.decl != first.decl || r.arguments != first.arguments {
                return Err(error(
                    at,
                    "expected the same record type for every Self argument",
                ));
            }
        }
        let ty = receiver
            .and_then(|(name, _)| f.parameters.iter().find(|p| p.name == name))
            .and_then(|p| p.ty.as_ref())
            .ok_or_else(|| error(at, "expected a record parameter for the trait instance"))?;
        let selected =
            project.law_methods(ReadReceiver::proof(self.owner, f, ty), id, &required, at)?;
        let item = selected
            .item
            .as_ref()
            .map(|ty| {
                let ty = record::resolve(project, self.owner, ty, &f.generics, at)?;
                record::element_key(project, &ty, at)
            })
            .transpose()?;
        let mut arguments = Env::new();
        for arg in args {
            let mut value = s.get(arg.actual, at)?;
            if arg.ty == "Self::Item"
                && let Term::Record(r) = &value
                && let Some(x) = r.element()
            {
                value = x;
            }
            let valid = match (arg.ty, &value) {
                ("Self", Term::Record(_)) => true,
                ("i64", Term::Int(_)) | ("bool", Term::Bool(_)) => f.parameters.iter().any(|p| {
                    p.name == arg.actual && matches!(&p.ty, Some(TypeName::Named(n)) if n == arg.ty)
                }),
                ("Self::Item", Term::Element(element, _)) => item.as_ref() == Some(element),
                ("Self::Item", _) => {
                    accepts(&selected.item, &value)
                        && f.parameters
                            .iter()
                            .any(|p| p.name == arg.actual && p.ty == selected.item)
                }
                _ => false,
            };
            if !valid {
                return Err(error(
                    at,
                    format!(
                        "invalid argument {} for law parameter {}",
                        arg.actual, arg.formal
                    ),
                ));
            }
            arguments.insert(arg.formal.into(), value);
        }
        for target in selected.definitions {
            let (_, method) = project.function(target.definition);
            self.reads.operations.insert(method.name.into(), target);
        }
        Ok(Bindings {
            source: selected.source,
            arguments,
        })
    }

    fn exact_arguments(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
        exact: &Exact<'_>,
        values: Vec<(&str, usize, ReadValue)>,
    ) -> Result<Env, Diagnostic> {
        let at = exact.pos;
        let mut arguments = Env::new();
        // Check arguments even when the theorem never mentions them in its
        // conclusion. A kernel proof cannot grant a read or a method call.
        for (formal, slot, kind) in values {
            let ExactArg::Value(nodes) = &exact.arguments[slot] else {
                unreachable!()
            };
            let mut value = self.read_expression(s, |v, s| v.eval(s, nodes, true))?;
            let valid = match kind {
                ReadValue::Carrier => matches!(value, Term::Record(_)),
                ReadValue::Bool => matches!(value, Term::Bool(_)),
                ReadValue::Int => matches!(value, Term::Int(_)),
                ReadValue::Item(ty) => {
                    let ty = record::resolve(self.project, self.owner, &ty, &f.generics, at)?;
                    let key = record::element_key(self.project, &ty, at)?;
                    value = value.into_element();
                    match &value {
                        Term::Element(name, _) => name == &key,
                        Term::Int(n) if ty == Ty::I64 => {
                            if !matches!(nodes.as_slice(), [(Expr::Name(_), _)]) {
                                self.solver.prove(
                                    s,
                                    nodes[0].1,
                                    "element argument range",
                                    &n.between(i64::MIN, i64::MAX),
                                );
                            }
                            true
                        }
                        Term::Bool(_) => ty == Ty::Bool,
                        Term::Word(t, _) => *t == ty,
                        _ => false,
                    }
                }
            };
            if !valid {
                let arg = match nodes.as_slice() {
                    [(Expr::Name(n), _)] => n.as_str(),
                    _ => "expression",
                };
                return Err(error(
                    at,
                    format!("invalid argument {arg} for law parameter {formal}"),
                ));
            }
            arguments.insert(formal.into(), value);
        }
        Ok(arguments)
    }

    pub(super) fn apply_exact(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
        exact: &Exact<'_>,
    ) -> Result<(), Diagnostic> {
        use airr_proof_ir::{ClaimEvidence, ProofSource};
        let at = exact.pos;
        let name = exact.name.clone();
        let project = self.project;
        let bad = || {
            error(
                at,
                format!("expected a generic read-only theorem, found {name}"),
            )
        };
        let Some(Item::Proof(owner, index)) = project.resolve_item(self.owner, &name, at, None)?
        else {
            return Err(bad());
        };
        let decl = &project.modules[owner].file.proofs[index];
        let ProofSource::Claim(claim) = &decl.proof else {
            return Err(bad());
        };
        if matches!(claim.evidence, ClaimEvidence::Axiom) {
            return Err(bad());
        }
        let matched = project
            .match_read_claim(owner, claim, self.owner, exact, f)
            .map_err(|e| error(at, format!("exact({name}): {e:#}")))?;
        self.conditions(f, s, None)?;
        let start = self.solver.mark();
        let instances = matched.instances;
        let arguments = self.exact_arguments(s, f, exact, matched.arguments)?;
        let post = &f.contract.ensures[0];
        let goal = self.law_clause(s, post)?;
        self.open_contract_goal(s, post, &goal)?;
        let definition = decl.pos;
        let premises = matched.premises;
        let checked = {
            let session = project.contracts.borrow();
            instances.iter().all(|&(m, b)| {
                project.modules[m].file.implementations[b].laws.is_empty()
                    || session.proved_laws.contains(&(m, b))
            })
        };
        if checked && let Some(root) = project.contract_theorem(owner, index)? {
            // These formulas will not go through the ordinary goal checker.
            // Type-check them independently, even if there are no side VCs.
            let guards = &self.checked.guards.conditions;
            for formula in guards.iter().chain([&goal]) {
                self.solver
                    .conditions
                    .check_expression(formula, Sort::Bool, &mut self.formula_fuel)
                    .map_err(|e| error(at, format!("exact({name}): {e}")))?;
            }
            self.solver.theorem = Some(Theorem {
                name,
                root,
                owner,
                definition,
                call: at,
                instances,
                arguments,
                premises: premises
                    .into_iter()
                    .map(|i| (i, guards[i].clone()))
                    .collect(),
                conclusion: goal,
                applied_goal: None,
            });
        } else {
            // An unfinished impl, strategy, or axiom-dependent theorem
            // cannot discharge a program obligation by itself.
            let conclusion = self.solver.prove(s, post.pos, "ensures", &goal);
            self.solver.lemma_goal = Some((self.owner, conclusion));
            self.solver.lemmas.push(Use {
                name,
                owner,
                definition,
                call: at,
                arguments,
                requires: vec![],
                premises,
                conclusion,
            });
        }
        self.solver.site(start, post.pos, "ensures");
        Ok(())
    }

    pub(super) fn apply_observation(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
        post: &Clause<'_>,
        apply: &Application<'_>,
        id: TraitId,
        member: &str,
    ) -> Result<usize, Diagnostic> {
        let project = self.project;
        let at = apply.pos;
        let bad = || {
            error(
                at,
                format!("expected a read-only trait law, found {}", apply.name),
            )
        };
        let law = project
            .trait_decl(id)
            .laws
            .iter()
            .find(|p| p.name == member)
            .ok_or_else(bad)?;
        let mut supplied = HashMap::new();
        for (name, nodes) in &apply.arguments {
            let [(Expr::Name(n), _)] = nodes.as_slice() else {
                return Err(error(
                    at,
                    "expected a lemma parameter for a trait law argument",
                ));
            };
            if !law.parameters.iter().any(|p| p.name == *name)
                || supplied.insert(*name, n.as_str()).is_some()
            {
                return Err(error(
                    at,
                    format!("unknown or duplicate law parameter {name}"),
                ));
            }
        }
        let mut names = Vec::new();
        let mut args = Vec::new();
        for p in &law.parameters {
            let is_self = matches!(&p.ty, Some(TypeName::Named(n)) if n == "Self");
            let explicit = supplied.get(p.name).copied();
            let name = explicit.unwrap_or(p.name);
            let mut actual = f.parameters.iter().find(|a| a.name == name);
            if explicit.is_none() && is_self && !matches!(s.vars.get(name), Some(Term::Record(_))) {
                let mut records = f
                    .parameters
                    .iter()
                    .filter(|a| matches!(s.vars[a.name], Term::Record(_)));
                actual = records.next().filter(|_| records.next().is_none());
            }
            let arg = actual.ok_or_else(|| {
                error(
                    at,
                    format!("expected a binding for law parameter {}", p.name),
                )
            })?;
            let Some(TypeName::Named(ty)) = &p.ty else {
                return Err(bad());
            };
            args.push(ReadArgument {
                formal: p.name,
                actual: arg.name,
                ty,
            });
            names.push(arg.name);
        }
        let Bindings {
            source: (owner, block),
            arguments,
            ..
        } = self.bind_observations(s, f, id, &args, at)?;
        let imp = &project.modules[owner].file.implementations[block];
        let proof = imp.laws.iter().find(|p| p.name == member).ok_or_else(bad)?;
        project
            .match_observation_goal(id, law, &names, post)
            .map_err(|e| {
                error(
                    at,
                    format!("conclusion of {} does not match the goal: {e}", apply.name),
                )
            })?;

        let mut scope = s.scope();
        for (name, arg) in &arguments {
            let value = match arg {
                Term::Record(r) => Term::Observations {
                    receiver: r.clone(),
                    fields: Env::new(),
                },
                _ => arg.clone(),
            };
            scope.vars.insert(name.clone(), value);
        }
        let start = self.solver.mark();
        let mut requires = Vec::new();
        let caller = std::mem::replace(&mut self.owner, id.owner);
        for (slot, premise) in law.contract.requires.iter().enumerate() {
            let need = self.law_clause(&mut scope, premise)?;
            requires.push(self.solver.mark());
            self.solver
                .require(&mut scope, Some(at), need, "law premise", slot);
        }
        self.owner = caller;
        s.facts = scope.facts;
        s.origins = scope.origins;
        let goal = self.law_clause(s, post)?;
        let conclusion = self.solver.prove(s, post.pos, "ensures", &goal);
        self.solver.site(start, at, "apply");
        self.solver.lemmas.push(Use {
            name: apply.name.clone(),
            owner,
            definition: proof.pos,
            call: at,
            arguments,
            requires,
            premises: vec![],
            conclusion,
        });
        Ok(conclusion)
    }
}
