//! Resolve proposition fields in the module that declares the constructor.
//! A negative or quantified premise can use only an independent family.
use super::{Item, Project, parser::PredicateFamily};
use airr_proof_ir::{ListField, ListIndexKind, ListPredicate};
use anyhow::{Result, bail, ensure};

impl Project<'_> {
    pub(super) fn collect_list_predicate(
        &self,
        owner: usize,
        index: usize,
        out: &mut Vec<(String, ListPredicate)>,
        active: &mut Vec<(usize, usize)>,
    ) -> Result<()> {
        let module = &self.modules[owner];
        let decl = &module.file.predicates[index];
        let path = self.proof_name(owner, decl.name);
        if out.iter().any(|(name, _)| *name == path) {
            return Ok(());
        }
        ensure!(
            !active.contains(&(owner, index)),
            "nonpositive or cyclic premise in {path}"
        );
        ensure!(
            active.len() < 64,
            "list predicate dependency depth exceeded"
        );
        active.push((owner, index));
        let PredicateFamily::Lists(source) = &decl.family else {
            bail!("expected a list predicate in {path}");
        };
        let mut predicate = source.clone();
        for branch in &mut predicate.constructors {
            let mut types = Vec::new();
            for (_, field) in &mut branch.fields {
                let quantified = matches!(field, ListField::Forall { .. });
                let kind = match field {
                    ListField::Element => Some(ListIndexKind::Element),
                    ListField::Tail | ListField::Index => Some(ListIndexKind::List),
                    ListField::Proof(_) => None,
                    ListField::Not { family, args } | ListField::Forall { family, args, .. } => {
                        let Some(Item::Predicate(m, i)) = self
                            .resolve_item(owner, family, decl.pos, None)
                            .map_err(|e| anyhow::anyhow!("{}", e.at(&module.source)))?
                        else {
                            bail!("expected an independent list predicate {family}");
                        };
                        let premise = &self.modules[m].file.predicates[i];
                        let PredicateFamily::Lists(shape) = &premise.family else {
                            bail!("expected a list predicate {family}");
                        };
                        ensure!(
                            shape.relation.is_none()
                                && shape.indices.len() == args.len()
                                && args
                                    .iter()
                                    .zip(&shape.indices)
                                    .all(|(&slot, (_, expected))| {
                                        if quantified && slot == types.len() {
                                            *expected == ListIndexKind::Element
                                        } else {
                                            types.get(slot) == Some(&Some(*expected))
                                        }
                                    }),
                            "wrong premise indices for {family}"
                        );
                        self.collect_list_predicate(m, i, out, active)?;
                        *family = self.proof_name(m, premise.name);
                        None
                    }
                };
                types.push(kind);
            }
        }
        active.pop();
        out.push((path, predicate));
        Ok(())
    }

    pub(crate) fn with_list_predicate<T>(
        &self,
        owner: usize,
        index: usize,
        run: impl FnOnce(&ListPredicate, &str, &[(String, ListPredicate)]) -> Result<T>,
    ) -> Result<T> {
        let mut group = Vec::new();
        self.collect_list_predicate(owner, index, &mut group, &mut vec![])?;
        let (path, root) = group.pop().expect("the root follows its dependencies");
        run(&root, &path, &group)
    }
}
