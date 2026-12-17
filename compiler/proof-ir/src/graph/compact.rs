//! Keep the selected raw export in memory without building a second term table.
use super::*;
use anyhow::{Context, Result, ensure};

impl Pending {
    pub(crate) fn expression_mask(&self, deps: &HashSet<NameId>) -> Vec<u64> {
        let mut selected = vec![0u64; self.exprs.len().div_ceil(64)];
        let mut todo = Vec::new();
        for name in deps {
            todo.extend(self.declarations[name].roots());
            while let Some(id) = todo.pop() {
                let word = &mut selected[id.0 / 64];
                let bit = 1u64 << (id.0 % 64);
                if *word & bit == 0 {
                    *word |= bit;
                    todo.extend(self.expr(id).children());
                }
            }
        }
        selected
    }

    /// Restrict a decoded input to a diagnostic workload. Expression handles
    /// change, but names, levels, source lines and relative order do not.
    pub fn into_diagnostic_closure(mut self, names: &str) -> Result<Self> {
        let mut roots = HashSet::new();
        for name in names.lines() {
            ensure!(!name.is_empty(), "empty root in root list");
            let d = self
                .diagnostic_root(name)
                .with_context(|| format!("unknown declaration {name}"))?;
            ensure!(roots.insert(d.name), "duplicate root {name}");
        }
        ensure!(!roots.is_empty(), "empty root list");
        // diagnostic_survey checks the shape of allowed axioms even when
        // unused. Keep their declarations without authorizing any of them.
        roots.extend(
            AxiomPolicy::LeanCompatible
                .allowed()
                .iter()
                .filter_map(|s| self.find(s).map(|d| d.name)),
        );
        let deps = self.required_declarations(roots);
        let mask = self.expression_mask(&deps);
        self.group_index.take();
        self.groups.retain(|g| deps.contains(&g.types[0]));
        self.declarations.retain(|n, _| deps.contains(n));
        drop(deps);

        // The new index is the number of selected predecessors. Store one
        // prefix count per 64 terms instead of one forwarding ID per term.
        let mut count = 0;
        let mut offsets = Vec::with_capacity(mask.len());
        for word in &mask {
            offsets.push(count);
            count += word.count_ones() as usize;
        }
        let remap = |id: &mut ExprId| {
            let index = id.0 / 64;
            let bit = 1u64 << (id.0 % 64);
            let word = mask[index];
            debug_assert_ne!(word & bit, 0);
            id.0 = offsets[index] + (word & (bit - 1)).count_ones() as usize;
        };
        let mut old = 0;
        self.exprs.retain_mut(|e| {
            let keep = mask[old / 64] & (1u64 << (old % 64)) != 0;
            old += 1;
            if keep {
                match e {
                    Expr::App(f, x) => {
                        remap(f);
                        remap(x);
                    }
                    Expr::Lam(b) | Expr::Forall(b) => {
                        remap(&mut b.domain);
                        remap(&mut b.body);
                    }
                    Expr::Let {
                        ty, value, body, ..
                    } => {
                        remap(ty);
                        remap(value);
                        remap(body);
                    }
                    Expr::Proj { value, .. } => remap(value),
                    Expr::BVar(_)
                    | Expr::Sort(_)
                    | Expr::Const(..)
                    | Expr::Nat(_)
                    | Expr::Str(_) => {}
                }
            }
            keep
        });
        debug_assert_eq!(self.exprs.len(), count);
        self.exprs.shrink_to_fit();
        for d in self.declarations.values_mut() {
            remap(&mut d.ty);
            match &mut d.kind {
                Kind::Definition { value, .. }
                | Kind::Opaque { value, .. }
                | Kind::Theorem { value, .. } => remap(value),
                Kind::Recursor { rules, .. } => {
                    for rule in rules {
                        remap(&mut rule.rhs);
                    }
                }
                Kind::Axiom { .. }
                | Kind::Quotient(_)
                | Kind::Inductive { .. }
                | Kind::Constructor { .. } => {}
            }
        }
        Ok(self)
    }
}
