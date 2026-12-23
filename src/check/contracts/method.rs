//! An override must work for every call allowed by the trait. Bind the
//! public parameter names by slot, including their entry snapshots.
use super::*;
use crate::modules::{FunctionId, Project, TraitId};

pub(super) struct Method {
    pub(super) receiver: TypeName,
    pub(super) definition: FunctionId,
    pub(super) signature: Option<FunctionId>,
}

pub(super) fn register(
    project: &Project<'_>,
    owner: usize,
    receiver: &TypeName,
    methods: &[Function<'_>],
    block: usize,
    trait_id: Option<TraitId>,
) -> Result<(), Diagnostic> {
    let writes = |f: &Function<'_>| {
        f.parameters
            .first()
            .is_some_and(|p| p.name == "self" && p.mutable)
    };
    let invariant = if project.contracts.borrow().has_invariants
        && let Some(f) = methods.iter().find(|f| writes(f))
    {
        record::declaration(project, owner, receiver, f.pos)?
            .is_some_and(|(m, i)| !project.modules[m].file.structs[i].invariants.is_empty())
    } else {
        false
    };
    for (slot, f) in methods.iter().enumerate() {
        let signature = trait_id.and_then(|id| {
            project
                .trait_decl(id)
                .methods
                .iter()
                .position(|m| m.function.name == f.name)
                .filter(|&slot| {
                    project.trait_decl(id).methods[slot]
                        .function
                        .contract
                        .active()
                        || !f.contract.requires.is_empty()
                        || project.contracts.borrow().trait_reads.contains(&(id, slot))
                })
                .map(|slot| FunctionId::Default(id, slot))
        });
        if f.contract.active() || signature.is_some() || invariant && writes(f) {
            project.contracts.borrow_mut().methods.insert(
                (owner, f.pos),
                Method {
                    receiver: receiver.clone(),
                    definition: if trait_id.is_some() {
                        FunctionId::Override(owner, block, slot)
                    } else {
                        FunctionId::Inherent(owner, block, slot)
                    },
                    signature,
                },
            );
        }
    }
    Ok(())
}

pub(super) fn public<'p, 'a>(
    project: &'p Project<'a>,
    owner: usize,
    f: &Function<'_>,
) -> Option<(usize, &'p Function<'a>)> {
    let id = project
        .contracts
        .borrow()
        .methods
        .get(&(owner, f.pos))?
        .signature?;
    Some(project.function(id))
}

impl Verifier<'_, '_> {
    // A public getter can be used in a proof even if there is no runtime
    // call and its contract only specifies when the read is allowed.
    pub(super) fn check_override_result(
        &self,
        f: &Function<'_>,
        s: &State,
        value: &Term,
    ) -> Result<(), Diagnostic> {
        let Some(FunctionId::Override(m, block, _)) = self.method else {
            return Ok(());
        };
        let imp = &self.project.modules[m].file.implementations[block];
        if let Some(TypeName::Named(n)) = &f.returns
            && (n == "Self::Item" || imp.generics.contains(&n.as_str()) || bound::scalar(n))
            && value.element_type().as_deref() != Some(s.elements.get(n).unwrap_or(n).as_str())
        {
            return Err(error(f.pos, "incompatible trait method return type"));
        }
        Ok(())
    }

    fn public_goals(
        &mut self,
        f: &Function<'_>,
        s: &State,
        post: bool,
    ) -> Result<Option<Vec<V>>, Diagnostic> {
        let Some((owner, signature)) = public(self.project, self.owner, f) else {
            return Ok(None);
        };
        let mut scope = s.scope();
        let mut entry = Env::new();
        for (p, arg) in signature.parameters.iter().zip(&f.parameters) {
            if p.name == "result"
                || entry
                    .insert(p.name.into(), self.old[arg.name].clone())
                    .is_some()
            {
                return Err(error(signature.pos, "invalid trait contract parameter"));
            }
            // A by-value parameter can be reassigned locally. The caller
            // only sees its entry value, even in a public postcondition.
            let value = if p.mutable {
                s.get(arg.name, f.pos)?
            } else {
                self.old[arg.name].clone()
            };
            scope.vars.insert(p.name.into(), value);
        }
        let clauses = if post {
            scope.vars.insert("result".into(), s.get("result", f.pos)?);
            &signature.contract.ensures
        } else {
            &signature.contract.requires
        };
        let old = std::mem::replace(&mut self.old, entry);
        let module = std::mem::replace(&mut self.owner, owner);
        self.public_contract = true;
        let mut goals = Vec::new();
        for clause in clauses {
            let goal = self
                .clause(&scope, clause)
                .map_err(|e| e.in_file(&self.project.modules[owner].source))?;
            scope.facts.push(goal.clone());
            goals.push(goal);
        }
        self.owner = module;
        self.public_contract = false;
        self.old = old;
        Ok(Some(goals))
    }

    pub(super) fn method_conditions(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        caller: Option<Position>,
    ) -> Result<bool, Diagnostic> {
        let Some(goals) = self.public_goals(f, s, false)? else {
            return Ok(false);
        };
        for (slot, goal) in goals.into_iter().enumerate() {
            self.solver.require(s, caller, goal, "requires", slot);
        }
        // A caller relies only on the public contract. Any additional
        // assumption must first follow from that contract and the invariant.
        if caller.is_none() {
            for clause in &f.contract.requires {
                let goal = self.clause(s, clause)?;
                let id = self.solver.prove(s, clause.pos, "impl requires", &goal);
                s.assume(goal, Some(Origin::Goal(id)));
            }
        }
        Ok(true)
    }

    pub(super) fn method_postconditions(
        &mut self,
        f: &Function<'_>,
        s: &State,
    ) -> Result<(), Diagnostic> {
        if let Some(goals) = self.public_goals(f, s, true)? {
            for goal in goals {
                let start = self.solver.prove(s, f.pos, "trait ensures", &goal);
                self.solver.site(start, f.pos, "trait ensures");
            }
        }
        Ok(())
    }
}
