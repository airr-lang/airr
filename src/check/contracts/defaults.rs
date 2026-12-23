//! Prove a default body once for an abstract Self. Only the operations it
//! depends on can contribute facts. In particular its own postcondition
//! cannot discharge a goal, directly or through another default.
use super::*;
use crate::modules::{FunctionId, Project, TraitId};

#[derive(Default)]
struct Uses(HashSet<String>);

impl Uses {
    fn body(&mut self, body: &[Statement<'_>]) {
        for statement in body {
            self.expr(&statement.expression);
        }
    }

    fn expr(&mut self, nodes: &Nodes<'_>) {
        for (expr, _) in nodes {
            match expr {
                Expr::Method { name, .. } => {
                    self.0.insert((*name).into());
                }
                Expr::Call {
                    name, dotted: true, ..
                } => {
                    if let Some((_, name)) = name.rsplit_once("::") {
                        self.0.insert(name.into());
                    }
                }
                Expr::If { yes, no } => {
                    self.body(yes);
                    self.body(no.as_deref().unwrap_or_default());
                }
                Expr::While { condition, body } => {
                    self.expr(condition);
                    self.body(body);
                }
                Expr::Logical { rhs, .. } => self.expr(&rhs.expression),
                Expr::Implies(rhs) => self.expr(rhs),
                Expr::Exists { domain, goal, .. } => {
                    self.expr(domain);
                    self.expr(goal);
                }
                Expr::Match(arms) => {
                    for arm in arms {
                        self.body(&arm.body);
                    }
                }
                _ => (),
            }
        }
    }

    fn clauses(&mut self, clauses: &[Clause<'_>]) {
        for c in clauses {
            if let Some((_, domain)) = &c.quantifier {
                self.expr(domain);
            }
            self.expr(&c.goal);
        }
    }

    fn function(&mut self, f: &Function<'_>) {
        self.clauses(&f.contract.requires);
        self.clauses(&f.contract.ensures);
        for (invariants, variant) in f.contract.loops.values() {
            self.clauses(invariants);
            self.expr(variant);
        }
        for proof in f.contract.proofs.values() {
            self.clauses(proof);
        }
        self.body(&f.body);
    }
}

pub(super) fn register(project: &Project<'_>) -> Result<(), Diagnostic> {
    let mut session = project.contracts.borrow_mut();
    for (owner, module) in project.modules.iter().enumerate() {
        for (index, tr) in module.file.traits.iter().enumerate() {
            let id = TraitId { owner, index };
            let mut used = Uses::default();
            for (slot, method) in tr.methods.iter().enumerate() {
                let f = &method.function;
                if !f.contract.active() {
                    continue;
                }
                used.function(f);
                if method.provided {
                    if !bound::supported(tr, f) {
                        return Err(error(
                            f.pos,
                            "expected a borrowed default method with scalar or trait parameter types",
                        )
                        .in_file(&module.source));
                    }
                    session.methods.insert(
                        (owner, f.pos),
                        method::Method {
                            receiver: TypeName::Named("Self".into()),
                            definition: FunctionId::Default(id, slot),
                            signature: None,
                        },
                    );
                }
            }
            // An unannotated required getter has an arbitrary but stable
            // result. Its implementations must pass the same purity checks.
            for (slot, method) in tr.methods.iter().enumerate() {
                let f = &method.function;
                if used.0.contains(f.name)
                    && !method.provided
                    && !f.contract.active()
                    && (matches!(&f.parameters[..], [p] if p.reference && !p.mutable)
                        || bound::indexed_read(f))
                    && f.returns.is_some()
                    && bound::supported(tr, f)
                {
                    session.trait_reads.insert((id, slot));
                }
            }
        }
    }
    Ok(())
}

impl Verifier<'_, '_> {
    pub(super) fn default_receiver(
        &mut self,
        s: &mut State,
        f: &Function<'_>,
        id: TraitId,
    ) -> Result<Term, Diagnostic> {
        let mut used = Uses::default();
        used.function(f);
        // Include observations named by a callee's public signature, but
        // never inline its body. A separate verification checks that body.
        let tr = self.project.trait_decl(id);
        let types = bound::parameters(tr, "Self");
        s.elements.extend(types.clone());
        let mut methods = std::collections::BTreeMap::new();
        loop {
            let before = methods.len();
            for (slot, method) in tr.methods.iter().enumerate() {
                let sig = &method.function;
                if !used.0.contains(sig.name) || methods.contains_key(sig.name) {
                    continue;
                }
                if !self.contract_operation(id, slot)? {
                    return Err(error(
                        f.pos,
                        format!("expected a public trait contract for {}", sig.name),
                    ));
                }
                methods.insert(
                    sig.name.to_string(),
                    bound::Operation(id, slot, types.clone()),
                );
                used.clauses(&sig.contract.requires);
                used.clauses(&sig.contract.ensures);
            }
            if before == methods.len() {
                break;
            }
        }
        let receiver = bound::Receiver {
            ty: "Self".into(),
            methods,
            fields: Env::new(),
            indexed: Default::default(),
        };
        self.fresh_receiver(s, &receiver, f.pos)
    }
}
