use super::*;
use anyhow::{Result, ensure};
use std::collections::{BTreeMap, HashSet};

#[derive(Debug)]
pub struct Dependencies {
    /// Constants transitively referenced by the statement or body, excluding the root.
    pub names: HashSet<NameId>,
    /// Reachable axioms, including the root if it is itself an axiom.
    pub axioms: HashSet<NameId>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Statistics {
    pub declarations: usize,
    pub names: usize,
    pub levels: usize,
    pub expressions: usize,
    pub kinds: BTreeMap<&'static str, usize>,
    pub max_depth: usize,
    /// Number of expression nodes with at least two incoming references,
    /// counting both child edges and declaration roots.
    pub shared: usize,
}

impl Expr {
    pub(super) fn constant(&self) -> Option<NameId> {
        match self {
            Self::Const(name, _)
            | Self::Proj {
                type_name: name, ..
            } => Some(*name),
            _ => None,
        }
    }

    pub fn children(&self) -> impl Iterator<Item = ExprId> {
        match *self {
            Self::App(f, x) => [Some(f), Some(x), None],
            Self::Lam(ref b) | Self::Forall(ref b) => [Some(b.domain), Some(b.body), None],
            Self::Let {
                ty, value, body, ..
            } => [Some(ty), Some(value), Some(body)],
            Self::Proj { value, .. } => [Some(value), None, None],
            _ => [None; 3],
        }
        .into_iter()
        .flatten()
    }

    pub(super) fn remap_children(&mut self, mut remap: impl FnMut(&mut ExprId)) {
        match self {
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
            Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Nat(_) | Expr::Str(_) => {}
        }
    }

    fn kind(&self) -> &'static str {
        match self {
            Self::BVar(_) => "bvar",
            Self::Sort(_) => "sort",
            Self::Const(..) => "const",
            Self::Lam(_) => "lam",
            Self::Forall(_) => "forallE",
            Self::Let { .. } => "letE",
            Self::App(..) => "app",
            Self::Proj { .. } => "proj",
            Self::Nat(_) => "natVal",
            Self::Str(_) => "strVal",
        }
    }
}

impl Pending {
    /// Visit each reachable node once, without unfolding shared subtrees.
    pub fn walk(&self, root: ExprId) -> impl Iterator<Item = (ExprId, &Expr)> {
        let mut stack = vec![root];
        let mut visited = HashSet::new();
        std::iter::from_fn(move || {
            while let Some(id) = stack.pop() {
                if visited.insert(id) {
                    let expr = self.expr(id);
                    stack.extend(expr.children());
                    return Some((id, expr));
                }
            }
            None
        })
    }

    pub fn constants(&self, root: ExprId) -> impl Iterator<Item = NameId> {
        self.walk(root).filter_map(|(_, e)| e.constant())
    }

    pub(super) fn check_groups(&self) -> Result<()> {
        self.check_group_members()?;
        // Auxiliary recursors for nested inductives may refer to a
        // constructor of the enclosing container in another fragment.
        for g in &self.groups {
            for &n in &g.recs {
                let d = &self.declarations[&n];
                let Kind::Recursor { rules, .. } = &d.kind else {
                    unreachable!()
                };
                ensure!(
                    rules.iter().all(|rule| matches!(
                        self.declaration(rule.ctor).map(|d| &d.kind),
                        Some(Kind::Constructor { .. })
                    )),
                    "line {}: {}: invalid inductive group references",
                    d.line,
                    self.display_name(n)
                );
            }
        }
        Ok(())
    }

    // These references must be local even before a fragment is linked.
    pub(super) fn check_group_members(&self) -> Result<()> {
        for g in &self.groups {
            for &n in g.members() {
                let d = &self.declarations[&n];
                let valid = match &d.kind {
                    Kind::Inductive { all, ctors, .. } => {
                        all == &g.types
                            && ctors.iter().all(|c| {
                                g.ctors.contains(c)
                                    && matches!(
                                        self.declarations[c].kind,
                                        Kind::Constructor { induct, .. } if induct == n
                                    )
                            })
                    }
                    Kind::Constructor { induct, .. } => {
                        g.types.contains(induct)
                            && matches!(
                                &self.declarations[induct].kind,
                                Kind::Inductive { ctors, .. } if ctors.contains(&n)
                            )
                    }
                    Kind::Recursor { all, .. } => all == &g.types,
                    _ => unreachable!(),
                };
                ensure!(
                    valid,
                    "line {}: {}: invalid inductive group references",
                    d.line,
                    self.display_name(n)
                );
            }
        }
        Ok(())
    }

    /// Follow Lean's ConstantInfo.getUsedConstantsAsSet. Inductives depend on
    /// their constructors, but importing an inductive does not make every
    /// recursor in its export block a dependency.
    pub fn dependencies(&self, root: NameId) -> Option<Dependencies> {
        self.declaration(root)?;
        let mut names = HashSet::new();
        let mut axioms = HashSet::new();
        let mut stack = vec![root];
        while let Some(n) = stack.pop() {
            if !names.insert(n) {
                continue;
            }
            let d = &self.declarations[&n];
            match &d.kind {
                Kind::Axiom { .. } => {
                    axioms.insert(n);
                }
                Kind::Inductive { ctors, .. } => stack.extend(ctors),
                Kind::Recursor { all, .. } => stack.extend(all),
                _ => {}
            }
            stack.extend(self.constants(d.ty));
            if let Some(value) = d.value() {
                stack.extend(self.constants(value));
            }
        }
        names.remove(&root);
        Some(Dependencies { names, axioms })
    }

    pub fn statistics(&self) -> Statistics {
        let mut kinds = BTreeMap::new();
        let mut refs = vec![0u8; self.exprs.len()];
        let mut depth = Vec::<usize>::with_capacity(self.exprs.len());
        let mut count = |id: ExprId| refs[id.0] = refs[id.0].saturating_add(1);
        for d in self.declarations.values() {
            d.roots().for_each(&mut count);
        }
        // Every node refers only to earlier nodes in insertion order.
        for expr in &self.exprs {
            *kinds.entry(expr.kind()).or_default() += 1;
            let mut height = 0;
            for child in expr.children() {
                count(child);
                height = height.max(depth[child.0]);
            }
            depth.push(height + 1);
        }
        Statistics {
            declarations: self.declarations.len(),
            names: self.names.len(),
            levels: self.levels.len(),
            expressions: self.exprs.len(),
            kinds,
            max_depth: depth.into_iter().max().unwrap_or(0),
            shared: refs.into_iter().filter(|&n| n >= 2).count(),
        }
    }
}
