//! One search budget spans all case splits, including abandoned alternatives.
//! None of these counters is part of a restorable proof snapshot.
use super::*;
use std::time::{Duration, Instant};

pub(super) struct Tree {
    pub(super) depth: usize,
    pub(super) exhausted: Option<&'static str>,
    start: Instant,
    timeout: Duration,
    max_bytes: usize,
    nodes: usize,
    attempts: usize,
    checkpoint: usize,
    index: Option<usize>,
    first_node: bool,
    stack_bytes: usize,
}

impl Tree {
    fn charge_node(&mut self) -> bool {
        if self.nodes == 0 {
            self.exhausted = Some("search node limit reached");
            return false;
        }
        self.nodes -= 1;
        true
    }
}

impl Writable {
    pub(super) fn begin_search(&mut self, args: &[&Value]) -> Checked<bool> {
        ensure!(self.tree.is_none(), "nested search tree");
        let [
            _,
            Value::I64(nodes),
            Value::I64(attempts),
            Value::I64(ms),
            Value::I64(bytes),
        ] = args
        else {
            bail!("expected four search limits")
        };
        let start = Instant::now();
        ensure!(
            *nodes > 0 && *attempts >= 0 && *ms >= 0 && *bytes >= 0,
            "invalid search limits"
        );
        let ready = self.begin_scope(ProofOp::SearchTree)?;
        let mark = self.scopes.last().unwrap().mark;
        self.tree = Some(Tree {
            depth: 0,
            exhausted: None,
            start,
            timeout: Duration::from_millis(*ms as u64),
            max_bytes: *bytes as usize,
            nodes: *nodes as usize - 1,
            attempts: *attempts as usize,
            checkpoint: self.states[&mark]
                .state
                .context("missing search checkpoint")?,
            index: None,
            first_node: true,
            stack_bytes: 0,
        });
        Ok(ready)
    }

    pub(in super::super) fn check_search(&mut self, op: ProofOp, values: &[Value]) -> Checked<()> {
        let Some(tree) = self.tree.as_mut() else {
            return Ok(());
        };
        if tree.exhausted.is_some() || op == ProofOp::EndScope {
            return Ok(());
        }
        if tree.start.elapsed() >= tree.timeout {
            tree.exhausted = Some("search time limit reached");
            return Ok(());
        }
        let Backend::Steps(ctx) = &self.backend else {
            bail!("missing proof step")
        };
        // Include interpreter containers at allocation boundaries. Proof graph
        // and snapshot charges use the current live payload after each step.
        if matches!(
            op,
            ProofOp::IndexRules
                | ProofOp::ResumeNode
                | ProofOp::SearchNode
                | ProofOp::Save
                | ProofOp::CallbackResult
        ) {
            tree.stack_bytes = crate::check::constants::containers::size(
                values.iter().filter(|v| !matches!(v, Value::Null)),
            );
        }
        let bytes = ctx
            .search_bytes(tree.checkpoint)?
            .saturating_add(tree.stack_bytes)
            .saturating_add(self.handles.len() * size_of::<(usize, Handle)>())
            .saturating_add(self.states.len() * size_of::<(usize, Snapshot)>());
        if bytes > tree.max_bytes {
            tree.exhausted = Some("search memory limit reached");
        }
        Ok(())
    }

    // Re-enter the same typed callback on each newly created child. A
    // sibling is entered only after all of the current child's descendants
    // have closed. The outer caller's pending goals never enter this loop.
    pub(super) fn advance_search(&mut self) -> Checked<bool> {
        let tree = self.tree.as_mut().context("missing search tree")?;
        tree.index = None;
        tree.first_node = true;
        let Backend::Steps(ctx) = &mut self.backend else {
            bail!("missing proof step")
        };
        ctx.prune_solved_goals(true);
        if ctx.target().is_some() {
            ensure!(ctx.begin_focus(), "missing child goal");
            tree.depth += 1;
        } else {
            loop {
                if tree.depth == 0 {
                    return Ok(false);
                }
                if ctx.next_focus() {
                    break;
                }
                ctx.end_focus();
                tree.depth -= 1;
            }
        }
        if !tree.charge_node() {
            let goal = ctx.describe_target()?.unwrap_or_default();
            self.scopes.last_mut().unwrap().failure = Some(hints::Failure::plain(format!(
                "search node limit reached\n  search: ⊢ {goal}"
            )));
            return Ok(false);
        }
        ctx.introduce_all()?;
        Ok(true)
    }

    pub(super) fn frontier_operation(
        &mut self,
        op: ProofOp,
        args: &[&Value],
        out: &Ty,
    ) -> Checked<Result<Value, String>> {
        ensure!(
            self.scopes
                .last()
                .is_some_and(|s| s.op == ProofOp::SearchTree),
            "rule index outside its search callback"
        );
        let tree = self.tree.as_ref().context("missing search tree")?;
        if op == ProofOp::IndexRules {
            ensure!(tree.index.is_none(), "rule index already initialized");
            let [
                _,
                Value::Vector(_, rules),
                Value::Vector(_, flags),
                Value::I64(skip),
            ] = args
            else {
                bail!("invalid rule index")
            };
            ensure!(
                rules.0.len() == flags.0.len(),
                "expected one rewrite flag per rule"
            );
            let Backend::Steps(ctx) = &mut self.backend else {
                bail!("missing proof step")
            };
            let mut keys = Vec::with_capacity(rules.0.len());
            for (arg, flag) in rules.0.iter().zip(&flags.0) {
                let h = self
                    .handles
                    .get(&slot(arg)?)
                    .context("invalid or expired proof expression")?;
                let key = match (flag, h) {
                    (Value::Bool(false), Handle::Part(id)) => (Some(*id), None),
                    (Value::Bool(false), Handle::Theorem(i)) => match self.arguments[*i].as_slice()
                    {
                        [p] if p.arity == 0 => {
                            if *i < self.explicit
                                && let Some(local) = ctx.local_slot(&p.text)
                            {
                                (Some(local), None)
                            } else {
                                (None, Some(p.text.as_str()))
                            }
                        }
                        _ => (None, None),
                    },
                    _ => (None, None),
                };
                keys.push(key);
            }
            ctx.index_rules(&keys, (*skip).try_into()?)?;
            let mark = self.snapshot()?;
            self.tree.as_mut().unwrap().index = Some(mark);
            return Ok(Ok(Value::Null));
        }
        let mark = tree.index.context("missing rule index")?;
        let base = self
            .states
            .get(&mark)
            .and_then(|s| s.state)
            .context("expired rule index")?;
        if op == ProofOp::ResumeNode {
            let Value::I64(id) = args[1] else {
                bail!("expected a search node")
            };
            let tree = self.tree.as_mut().unwrap();
            if tree.attempts == 0 {
                tree.exhausted = Some("search attempt limit reached");
                return Ok(Err("search attempt limit reached".into()));
            }
            tree.attempts -= 1;
            self.restore(mark)?;
            self.steps()?.resume_branch(base, (*id).try_into()?)?;
            return Ok(Ok(Value::Null));
        }
        let [_, Value::I64(cost), Value::I64(depth)] = args else {
            bail!("invalid search node")
        };
        ensure!(
            *cost >= 0 && *depth >= 0,
            "invalid search node cost or depth"
        );
        let Ty::Struct(pair) = out else {
            bail!("expected a node and its candidates")
        };
        let mut id = -1;
        let mut candidates = Vec::new();
        if let Some(matches) = self.steps()?.search_candidates(base, *cost, *depth)? {
            // The initial node was paid for when entering this callback.
            // A caller-supplied depth of zero must not reset that allowance.
            let tree = self.tree.as_mut().unwrap();
            if !std::mem::take(&mut tree.first_node) && !tree.charge_node() {
                return Ok(Err("search node limit reached".into()));
            }
            if !matches.is_empty() {
                let key = self.next;
                self.next += 1;
                self.steps()?.save_branch(base, key)?;
                id = key.try_into()?;
                candidates = matches.into_iter().map(Value::I64).collect();
            }
        }
        Ok(Ok(Value::Struct(
            pair.clone(),
            Values(vec![
                Value::I64(id),
                Value::Vector(Element::I64, Values(candidates)),
            ]),
        )))
    }
}
