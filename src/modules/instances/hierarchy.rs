//! An algebraic parent contributes one set of operations and one block
//! of laws, even when a diamond reaches it through several parents.
use super::{Item, Project, TraitId, observations, operations::Forward, static_operations};
use crate::parser::{Function, Trait};
use anyhow::{Result, ensure};
use std::collections::{HashMap, HashSet};

pub(super) struct Algebra<'p, 'a> {
    pub methods: Vec<&'p Function<'a>>,
    pub item: bool,
    pub forwards: HashMap<&'a str, Forward<'a>>,
    pub blocks: Vec<(TraitId, &'p Trait<'a>)>,
    pub distance: HashMap<TraitId, usize>,
}

impl<'a> Project<'a> {
    pub(super) fn algebra(&self, root: TraitId) -> Result<Algebra<'_, 'a>> {
        let mut active = HashSet::new();
        let mut parents = HashMap::new();
        let mut order = vec![];
        let mut item = false;
        let mut stack = vec![(root, false)];
        while let Some((id, exit)) = stack.pop() {
            if exit {
                active.remove(&id);
                order.push(id);
                continue;
            }
            let tr = self.trait_decl(id);
            ensure!(!active.contains(&id), "cyclic algebraic parent {}", tr.name);
            if parents.contains_key(&id) {
                continue;
            }
            // A proof can also take just an operation, such as One or Mul.
            // The telescope checks its static signature and adds no evidence.
            ensure!(
                (!tr.parents.is_empty()
                    || static_operations(tr)
                    || observations(tr)
                    || super::equality_schema(tr))
                    && tr.parameters.is_empty(),
                "expected an algebraic trait with static operations, got {}",
                tr.name
            );
            if !tr.associated.is_empty() {
                ensure!(
                    observations(tr) && tr.has_single_item(),
                    "expected a single associated value type Item on a read-only trait, got {}",
                    tr.name
                );
                ensure!(!item, "conflicting associated type Item");
                item = true;
            }
            active.insert(id);
            stack.push((id, true));
            let mut direct = HashSet::new();
            for path in tr.parents.iter().rev() {
                let parent = self.proof_trait(id.owner, path, tr.pos)?;
                ensure!(direct.insert(parent), "duplicate algebraic parent {path}");
                stack.push((parent, false));
            }
            parents.insert(id, direct);
        }
        let mut distance = HashMap::from([(root, 0)]);
        for id in order.iter().rev() {
            let depth = distance[id] + 1;
            for &parent in &parents[id] {
                let d = distance.entry(parent).or_insert(depth);
                *d = depth.min(*d);
            }
        }

        let mut names = HashSet::new();
        if item {
            names.insert("Item".to_owned());
        }
        let mut methods = vec![];
        let mut blocks = vec![];
        let mut forwards = HashMap::new();
        for id in order {
            let tr = self.trait_decl(id);
            if id != root {
                let key = format!("to{}", tr.name);
                ensure!(
                    names.insert(key),
                    "conflicting algebraic projection to{}",
                    tr.name
                );
            }
            for f in tr.methods.iter().map(|m| &m.function).chain(&tr.laws) {
                ensure!(
                    names.insert(f.name.to_owned()),
                    "conflicting algebraic member {}",
                    f.name
                );
            }
            for method in &tr.methods {
                // A verified getter remains a separate operation because
                // its default body can be overridden by the selected impl.
                if method.provided && !super::read_operation(method) {
                    let forward = Forward::check(tr, &method.function)?;
                    forwards.insert(method.function.name, forward);
                } else {
                    methods.push(&method.function);
                }
            }
            if !tr.laws.is_empty() {
                blocks.push((id, tr));
            }
        }
        Ok(Algebra {
            methods,
            item,
            forwards,
            blocks,
            distance,
        })
    }

    // Prefer the declaring module's registry, then its package root. A root
    // registry can prioritize a derived trait without an import in Init.
    pub(super) fn preferred_sources(&self, target: TraitId) -> Vec<TraitId> {
        let name = format!("to{}", self.trait_decl(target).name);
        let Some(module) = [target.owner, self.package(target.owner)]
            .into_iter()
            .find_map(|owner| {
                self.proof_instances(owner)
                    .and_then(|m| self.modules[m].child(&name))
            })
        else {
            return vec![];
        };
        let registry = &self.modules[module];
        registry
            .file
            .imports
            .iter()
            .filter(|import| import.public)
            .filter_map(|import| match registry.exports.get(import.alias) {
                Some(Item::Trait(id)) => Some(*id),
                _ => None,
            })
            .collect()
    }
}
