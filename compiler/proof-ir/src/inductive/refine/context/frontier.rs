//! An index and detached proof states for a single fixed telescope. The
//! strategy chooses priorities and the next node. No state survives the call.
use super::*;
use std::collections::HashMap;
use std::mem::size_of_val;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Head {
    Local(usize),
    Constant(NameId),
}

// Store structural keys, not just hashes or pretty-printed expressions.
// The same hole number in two pending goals means a shared witness.
#[derive(PartialEq, Eq, Hash)]
enum Atom {
    Goal(usize),
    Shared,
    Hole(usize),
    Local(usize),
    Bound(usize),
    Leaf(Expr),
    App,
    Arrow,
    Forall(bool),
    Exists(Option<LevelId>),
    Lambda,
}

struct Branch {
    state: Snapshot,
    // Only the suffix after the index checkpoint is branch-specific.
    exprs: Vec<Expr>,
    names: Vec<Name>,
    levels: Vec<Level>,
}

#[derive(Default)]
pub(super) struct Frontier {
    index: HashMap<Head, Vec<i64>>,
    fallback: Vec<i64>,
    count: usize,
    facts: usize,
    shared: Vec<Id>,
    seen: HashMap<Vec<Atom>, Vec<(i64, i64)>>,
    nodes: HashMap<usize, Branch>,
    bytes: usize,
}

impl Attempt<'_> {
    fn rigid_head(&mut self, mut term: Id, conclusion: bool) -> Result<Option<Head>> {
        loop {
            self.tick()?;
            let id = self.root(term)?;
            match self.parts[id] {
                Part::Arrow(_, body) if conclusion => term = body,
                Part::Quantified(q, _, _, body) if conclusion && !q.is_exists() => term = body,
                Part::App(f, _) => term = f,
                Part::Local(i) => return Ok(Some(Head::Local(i))),
                Part::Leaf(id) => {
                    if let Expr::Const(name, _) = self.b.exprs[id.0] {
                        return Ok(Some(Head::Constant(name)));
                    }
                    return Ok(None);
                }
                _ => return Ok(None),
            }
        }
    }

    fn declaration_head(&mut self, path: &str) -> Result<Option<Head>> {
        let Ok(name) = self.global(&path.replace("::", ".")) else {
            return Ok(None);
        };
        let Some(decl) = self.b.declarations.get(&name) else {
            return Ok(None);
        };
        let mut ty = decl.ty;
        loop {
            self.tick()?;
            ty = match &self.b.exprs[ty.0] {
                Expr::Forall(b) => b.body,
                Expr::App(f, _) => *f,
                Expr::Const(n, _) => return Ok(Some(Head::Constant(*n))),
                _ => return Ok(None),
            };
        }
    }

    fn goal_key(&mut self, shared: &[Id], base: &Snapshot) -> Result<Option<Vec<Atom>>> {
        let mut key = Vec::new();
        let mut holes = HashMap::new();
        let mut todo = Vec::new();
        for i in 0..self.goals.len() + shared.len() {
            if i < self.goals.len() {
                // A data argument may itself be a pending goal as well as
                // occurring in the types of other premises.
                let (slot, ty) = self.goals[i];
                let next = holes.len();
                key.push(Atom::Goal(*holes.entry(slot).or_insert(next)));
                todo.push(ty);
            } else {
                key.push(Atom::Shared);
                todo.push(shared[i - self.goals.len()]);
            }
            while let Some(t) = todo.pop() {
                // Very large DAGs can have exponentially large unfolded trees.
                // Forgo caching rather than truncating a key.
                if key.len() >= 8192 {
                    return Ok(None);
                }
                self.tick()?;
                let id = self.root(t)?;
                let token = match self.parts[id] {
                    Part::Hole(None) => {
                        let next = holes.len();
                        Atom::Hole(*holes.entry(id).or_insert(next))
                    }
                    Part::Local(i) => Atom::Local(i),
                    Part::Bound(i) => Atom::Bound(i),
                    Part::Leaf(e) => {
                        // A branch-local arena index may be reused on restore.
                        match &self.b.exprs[e.0] {
                            Expr::Const(n, u)
                                if n.0 < base.names && u.iter().all(|l| l.0 < base.levels) =>
                            {
                                ()
                            }
                            Expr::Sort(l) if l.0 < base.levels => (),
                            Expr::Nat(_) | Expr::BVar(_) => (),
                            _ => return Ok(None),
                        }
                        Atom::Leaf(self.b.exprs[e.0].clone())
                    }
                    Part::App(x, y)
                    | Part::Arrow(x, y)
                    | Part::Lambda(x, y)
                    | Part::Quantified(_, _, x, y) => {
                        todo.extend([y, x]);
                        match self.parts[id] {
                            Part::App(..) => Atom::App,
                            Part::Arrow(..) => Atom::Arrow,
                            Part::Lambda(..) => Atom::Lambda,
                            Part::Quantified(Quantifier::Exists, ..) => Atom::Exists(None),
                            Part::Quantified(Quantifier::ExistsAt(l), ..) if l.0 < base.levels => {
                                Atom::Exists(Some(l))
                            }
                            Part::Quantified(q, ..) if !q.is_exists() => {
                                Atom::Forall(q == Quantifier::StrictForall)
                            }
                            _ => return Ok(None),
                        }
                    }
                    _ => return Ok(None),
                };
                key.push(token);
            }
        }
        Ok(Some(key))
    }
}

fn expr_bytes(expr: &Expr) -> usize {
    size_of::<Expr>()
        + match expr {
            Expr::Const(_, levels) => size_of_val(&**levels),
            Expr::Nat(s) | Expr::Str(s) => s.len(),
            _ => 0,
        }
}

impl Snapshot {
    fn bytes(&self) -> usize {
        size_of::<Self>() + size_of_val(self.parts.as_slice()) + size_of_val(self.goals.as_slice())
    }
}

impl Branch {
    fn bytes(&self) -> usize {
        self.state.bytes()
            + self.exprs.iter().map(expr_bytes).sum::<usize>()
            + size_of_val(self.names.as_slice())
            + size_of_val(self.levels.as_slice())
            + size_of::<Branch>()
            - size_of::<Snapshot>()
    }
}

impl Refinement {
    /// Only inspect the conclusion. A guard may be unprovable, so this
    /// classifies a possible rewrite without accepting or applying it.
    pub fn is_equality_rule(&mut self, term: Option<Id>, name: &str) -> Result<bool> {
        self.with_attempt(|a, slots| {
            let key = if let Some(id) = term {
                ensure!(id < a.parts.len(), "invalid proof expression");
                let ty = a.infer(id, slots, &mut vec![], 0)?;
                a.rigid_head(ty, true)?
            } else {
                a.declaration_head(name)?
            };
            Ok(matches!(key, Some(Head::Constant(c)) if Some(c) == a.global("Eq").ok()))
        })
    }

    pub fn clear_frontier(&mut self) {
        self.frontier = None;
    }

    // Rewrites can match below the head. Dependent conclusions, partially
    // applied constants and unification variables also need a fallback.
    pub fn index_rules(
        &mut self,
        rules: &[(Option<Id>, Option<&str>)],
        facts: usize,
    ) -> Result<()> {
        ensure!(facts <= rules.len(), "invalid number of local facts");
        let mut table = Box::<Frontier>::default();
        table.facts = facts;
        table.count = rules.len();
        self.with_attempt(|a, slots| {
            for (i, &(term, path)) in rules.iter().enumerate() {
                let key = if let Some(id) = term {
                    ensure!(id < a.parts.len(), "invalid indexed rule");
                    let ty = a.infer(id, slots, &mut vec![], 0)?;
                    a.rigid_head(ty, true)?
                } else if let Some(path) = path {
                    a.declaration_head(path)?
                } else {
                    None
                };
                let entries = match key {
                    Some(key) => table.index.entry(key).or_default(),
                    None => &mut table.fallback,
                };
                entries.push(i as i64);
            }
            // Inference variables present on entry may occur in an enclosing
            // focus. Preserve their bindings even after their local goal closes.
            for i in 0..a.goals.len() {
                a.visit_proof(a.goals[i].1, |id, part| {
                    if matches!(part, Part::Hole(None)) {
                        table.shared.push(id);
                    }
                    Ok(())
                })?;
            }
            Ok(())
        })?;
        table.shared.sort_unstable();
        table.shared.dedup();
        table.bytes = size_of::<Frontier>()
            + rules.len() * size_of::<i64>()
            + table.index.len() * size_of::<(Head, Vec<i64>)>()
            + size_of_val(table.shared.as_slice());
        self.frontier = Some(table);
        Ok(())
    }

    // A lower cost at a greater depth cannot subsume a shallower path.
    // None means dominated. An empty list means a new but dead state.
    pub fn search_candidates(
        &mut self,
        base: usize,
        cost: i64,
        depth: i64,
    ) -> Result<Option<Vec<i64>>> {
        let target = self.target().context("missing search goal")?;
        let open = self.has_mvars(target)?;
        let mut table = self.frontier.take().context("no rule index")?;
        let saved = std::mem::take(&mut self.saved);
        let result = self.with_attempt(|a, _| {
            let base = saved.get(base).context("invalid index checkpoint")?;
            if let Some(key) = a.goal_key(&table.shared, base)? {
                let bytes = size_of_val(key.as_slice())
                    + key
                        .iter()
                        .map(|atom| match atom {
                            Atom::Leaf(e) => expr_bytes(e) - size_of::<Expr>(),
                            _ => 0,
                        })
                        .sum::<usize>();
                let paths = table.seen.entry(key).or_insert_with(|| {
                    table.bytes += bytes + size_of::<Vec<(i64, i64)>>();
                    Vec::new()
                });
                if paths.iter().any(|&(c, d)| c <= cost && d <= depth) {
                    return Ok(None);
                }
                paths.retain(|&(c, d)| c < cost || d < depth);
                paths.push((cost, depth));
                table.bytes += size_of::<(i64, i64)>();
            }
            let start = if open { 0 } else { table.facts as i64 };
            let Some(head) = a.rigid_head(target, false)? else {
                return Ok(Some((start..table.count as i64).collect()));
            };
            let mut candidates = table.fallback.clone();
            if let Some(group) = table.index.get(&head) {
                candidates.extend_from_slice(group);
                candidates.sort_unstable();
            }
            candidates.retain(|&i| i >= start);
            Ok(Some(candidates))
        });
        self.saved = saved;
        self.frontier = Some(table);
        result
    }

    pub fn save_branch(&mut self, base: usize, id: usize) -> Result<()> {
        let state = self.snapshot()?;
        let mark = self.saved.get(base).context("invalid index checkpoint")?;
        let table = self.frontier.as_mut().context("no rule index")?;
        let branch = Branch {
            state,
            exprs: self.b.exprs[mark.exprs..].to_vec(),
            names: self.b.names.iter().skip(mark.names).cloned().collect(),
            levels: self.b.levels[mark.levels..].to_vec(),
        };
        table.bytes += branch.bytes();
        table.nodes.insert(id, branch);
        Ok(())
    }

    /// Once the last candidate is active, only the deduplication key
    /// is still needed. The live graph is independent of the snapshot.
    pub fn discard_branch(&mut self, id: usize) -> Result<()> {
        let table = self.frontier.as_mut().context("no rule index")?;
        let branch = table.nodes.remove(&id).context("invalid search node")?;
        table.bytes -= branch.bytes();
        Ok(())
    }

    // The host first restores the index checkpoint and expires all handles
    // created after it. Only the internal proof graph crosses a branch switch.
    pub fn resume_branch(&mut self, base: usize, id: usize) -> Result<()> {
        let table = self.frontier.as_ref().context("no rule index")?;
        let branch = table
            .nodes
            .get(&id)
            .context("invalid or expired search node")?;
        let mark = self.saved.get(base).context("invalid index checkpoint")?;
        ensure!(
            self.b.exprs.len() == mark.exprs
                && self.b.levels.len() == mark.levels
                && self.b.names.len() == mark.names,
            "expected the index checkpoint"
        );
        let s = &branch.state;
        self.fuel = self
            .fuel
            .checked_sub(s.parts.len() + s.goals.len() + branch.exprs.len())
            .context("proof refinement work limit exceeded")?;
        self.b.names.extend(branch.names.iter().cloned());
        self.b.levels.extend_from_slice(&branch.levels);
        self.b.exprs.extend_from_slice(&branch.exprs);
        self.parts.clone_from(&s.parts);
        self.goals.clone_from(&s.goals);
        Ok(())
    }

    /// Logical payload retained by the active proof and search checkpoints.
    /// The immutable library predating the callback is shared.
    pub fn search_bytes(&self, start: usize) -> Result<usize> {
        let mark = self.saved.get(start).context("missing search checkpoint")?;
        Ok(self.saved[start..]
            .iter()
            .map(Snapshot::bytes)
            .sum::<usize>()
            + self.frontier.as_ref().map_or(0, |f| f.bytes)
            + size_of_val(self.parts.as_slice())
            + size_of_val(self.goals.as_slice())
            + size_of_val(self.slots.as_slice())
            + size_of_val(self.hypotheses.as_slice())
            + self.b.exprs[mark.exprs..]
                .iter()
                .map(expr_bytes)
                .sum::<usize>()
            + size_of_val(&self.b.levels[mark.levels..])
            + self.focused.iter().map(|f| f.bytes()).sum::<usize>())
    }
}
