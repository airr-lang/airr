//! One search budget spans all case splits, including abandoned alternatives.
//! None of these counters is part of a restorable proof snapshot.
use super::*;
use std::time::Duration;
mod queue;
use queue::Queue;

struct Child {
    scope: Option<usize>,
    ty: usize,
    proof: usize,
}

// Only completed child callbacks publish answers. The proof arena retains
// their terms until the entire tree commits or rolls back. Never save a
// handle, an open assignment or a success flag for another invocation.
#[derive(Default)]
struct Siblings {
    pending: Vec<Option<Child>>,
    solved: HashMap<Option<usize>, Vec<(usize, usize)>>,
    hits: usize,
    bytes: usize,
}

impl Siblings {
    fn enter(&mut self, ctx: &mut Refinement) -> Checked<bool> {
        let ty = ctx.target().context("missing child goal")?;
        if ctx.has_mvars(ty)? {
            self.pending.push(None);
            return Ok(false);
        }
        let scope = ctx.search_scope();
        if let Some(answers) = self.solved.get(&scope) {
            for &(prior, proof) in answers.iter().rev() {
                if ctx.reuse_sibling(prior, proof)? {
                    self.hits += 1;
                    self.pending.push(None);
                    return Ok(true);
                }
            }
        }
        let proof = ctx.goals().next().context("missing child goal")?;
        self.pending.push(Some(Child { scope, ty, proof }));
        Ok(false)
    }

    fn leave(&mut self, ctx: &mut Refinement) -> Checked<()> {
        if let Some(Child { scope, ty, proof }) =
            self.pending.pop().context("missing search frame")?
            && !ctx.has_mvars(proof)?
        {
            let answers = self.solved.entry(scope).or_insert_with(|| {
                self.bytes += size_of::<(Option<usize>, Vec<(usize, usize)>)>();
                Vec::new()
            });
            answers.push((ty, proof));
            self.bytes += size_of::<(usize, usize)>();
        }
        Ok(())
    }
}

pub(super) struct Tree {
    pub(super) depth: usize,
    pub(super) exhausted: Option<&'static str>,
    pub(super) start: SearchInstant,
    timeout: Duration,
    max_bytes: usize,
    nodes: usize,
    attempts: usize,
    checkpoint: usize,
    index: Option<usize>,
    first_node: bool,
    stack_bytes: usize,
    siblings: Option<Siblings>,
    queue: Option<Box<Queue>>,
    initial_nodes: usize,
    initial_attempts: usize,
    peak_bytes: usize,
    blocked: Option<airr_proof_ir::SearchPremise>,
}

impl Tree {
    pub(super) fn stats(&self, report: &mut airr_proof_ir::SearchReport) {
        report.nodes = self.initial_nodes - self.nodes;
        report.attempts = self.initial_attempts - self.attempts;
        report.cache_hits = self.siblings.as_ref().map_or(0, |s| s.hits);
        report.peak_bytes = self.peak_bytes;
    }

    pub(super) fn failure(self, report: &mut airr_proof_ir::SearchReport, reason: &str) {
        report.reason = Some(reason.to_owned());
        report.blocked = self.blocked;
        report.limit = match reason {
            "search node limit reached" => Some("max_nodes"),
            "search attempt limit reached" => Some("max_attempts"),
            "search depth limit reached" => Some("max_depth"),
            "search memory limit reached" => Some("max_bytes"),
            "search time limit reached" => Some("max_time_ms"),
            _ => None,
        }
        .map(str::to_owned);
    }

    fn charge_node(&mut self) -> bool {
        if self.nodes == 0 {
            self.exhausted = Some("search node limit reached");
            return false;
        }
        self.nodes -= 1;
        true
    }

    fn enter_node(&mut self) -> bool {
        // The initial node was paid for when entering this callback.
        std::mem::take(&mut self.first_node) || self.charge_node()
    }
}

impl Writable {
    fn rule_name(&mut self, handle: Handle) -> Checked<Option<String>> {
        Ok(Some(match handle {
            Handle::Theorem(i) => self.arguments[i][0].text.clone(),
            Handle::Part(id) => self.steps()?.describe_term(id)?,
            Handle::Refl(_) => "Eq::refl".into(),
            _ => return Ok(None),
        }))
    }

    pub(in super::super) fn trace_step(
        &mut self,
        op: ProofOp,
        args: &[&Value],
        result: &Result<Value, String>,
    ) -> Checked<()> {
        use ProofOp::*;
        if self.report.len() >= 32768 {
            return Ok(());
        }
        let action = match op {
            Apply | ApplyInferred | Close | SimpRule => {
                let Some(name) = self.rule_name(self.handle(args[1])?)? else {
                    return Ok(());
                };
                format!("{op:?} {name}")
            }
            ResumeNode => {
                let Value::I64(id) = args[1] else {
                    return Ok(());
                };
                format!("branch {id}")
            }
            SearchNode => {
                let [_, Value::I64(cost), Value::I64(depth)] = args else {
                    return Ok(());
                };
                format!("node depth={depth} cost={cost}")
            }
            Simplify if matches!(result, Ok(Value::Bool(true))) => "simp".into(),
            SearchTree => "start".into(),
            _ => return Ok(()),
        };
        let outcome = match result {
            Err(message) => message.clone(),
            Ok(Value::Bool(false)) => "no match".into(),
            Ok(_) => match self.steps()?.describe_target()? {
                Some(target) => format!("⊢ {target}"),
                None => "closed".into(),
            },
        };
        self.report.push_str(&format!("  {action} -> {outcome}\n"));
        Ok(())
    }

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
        let start = SearchInstant::now();
        ensure!(
            *nodes > 0 && *attempts >= 0 && *ms >= 0 && *bytes >= 0,
            "invalid search limits"
        );
        let ready = self.begin_scope(ProofOp::SearchTree)?;
        // A strategy can catch one failure and start another search.
        if let Some(report) = &mut self.search {
            **report = airr_proof_ir::SearchReport {
                program_cache_hit: report.program_cache_hit,
                ..Default::default()
            };
        }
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
            siblings: self.cache_siblings.then(Siblings::default),
            queue: None,
            initial_nodes: *nodes as usize,
            initial_attempts: *attempts as usize,
            peak_bytes: 0,
            blocked: None,
        });
        if ready
            && (self.options.induction.is_some()
                || self
                    .options
                    .config
                    .iter()
                    .any(|(k, v)| k == "induction" && *v == 1))
        {
            let subject = self.options.induction.clone();
            match self.steps()?.induction_goals(subject.as_deref())? {
                Ok(name) => {
                    if self.tracing {
                        self.report.push_str(&format!("  induction {name}\n"));
                    }
                    self.search.get_or_insert_with(Default::default).induction = Some(name);
                    return self.advance_search();
                }
                Err(why) => {
                    self.scopes.last_mut().unwrap().failure = Some(hints::Failure::plain(why));
                    return Ok(false);
                }
            }
        }
        Ok(ready)
    }

    pub(in super::super) fn check_search(&mut self, op: ProofOp, values: &[Value]) -> Checked<()> {
        let Some(tree) = self.tree.as_mut() else {
            return Ok(());
        };
        if tree.exhausted.is_some() {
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
                | ProofOp::NextRule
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
            .saturating_add(tree.queue.as_ref().map_or(0, |q| q.bytes()))
            .saturating_add(
                tree.siblings
                    .as_ref()
                    .map_or(0, |s| s.bytes + std::mem::size_of_val(s.pending.as_slice())),
            )
            .saturating_add(tree.stack_bytes)
            .saturating_add(
                tree.blocked
                    .as_ref()
                    .map_or(0, |p| p.rule.len() + p.premise.len()),
            )
            .saturating_add(self.report.len())
            .saturating_add(self.handles.len() * size_of::<(usize, Handle)>())
            .saturating_add(self.states.len() * size_of::<(usize, Snapshot)>());
        tree.peak_bytes = tree.peak_bytes.max(bytes);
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
        tree.queue = None;
        tree.blocked = None;
        tree.first_node = true;
        let Backend::Steps(ctx) = &mut self.backend else {
            bail!("missing proof step")
        };
        ctx.prune_solved_goals(true);
        loop {
            if ctx.target().is_some() {
                ensure!(ctx.begin_focus(), "missing child goal");
                tree.depth += 1;
            } else {
                loop {
                    if tree.depth == 0 {
                        return Ok(false);
                    }
                    if let Some(memo) = &mut tree.siblings {
                        memo.leave(ctx)?;
                    }
                    if ctx.next_focus() {
                        break;
                    }
                    ctx.end_focus();
                    tree.depth -= 1;
                }
            }
            if !tree.charge_node() {
                self.scopes.last_mut().unwrap().failure =
                    Some(hints::Failure::plain("search node limit reached"));
                return Ok(false);
            }
            ctx.introduce_all()?;
            if let Some(memo) = &mut tree.siblings
                && memo.enter(ctx)?
            {
                if self.tracing && self.report.len() < 32768 {
                    self.report.push_str("  cache hit -> closed\n");
                }
                continue;
            }
            return Ok(true);
        }
    }

    fn resume_search(&mut self, mark: usize, base: usize, id: usize) -> Checked<bool> {
        let tree = self.tree.as_mut().context("missing search tree")?;
        if tree.attempts == 0 {
            tree.exhausted = Some("search attempt limit reached");
            return Ok(false);
        }
        tree.attempts -= 1;
        self.restore(mark)?;
        self.steps()?.resume_branch(base, id)?;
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
                extra @ ..,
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
            let tree = self.tree.as_mut().unwrap();
            tree.index = Some(mark);
            if let [Value::Vector(_, costs), Value::I64(limit)] = extra {
                tree.queue = Some(Box::new(Queue::new(&costs.0, &rules.0, *limit)?));
            } else {
                ensure!(extra.is_empty(), "invalid rule priorities");
            }
            return Ok(Ok(Value::Null));
        }
        let mark = tree.index.context("missing rule index")?;
        let base = self
            .states
            .get(&mark)
            .and_then(|s| s.state)
            .context("expired rule index")?;
        if op == ProofOp::NextRule {
            let Value::Bool(advance) = args[1] else {
                bail!("expected a queue operation")
            };
            return self.next_rule(mark, base, *advance);
        }
        ensure!(
            tree.queue.is_none(),
            "cannot mix scheduled and manual rule selection"
        );
        if op == ProofOp::ResumeNode {
            let Value::I64(id) = args[1] else {
                bail!("expected a search node")
            };
            if !self.resume_search(mark, base, (*id).try_into()?)? {
                return Ok(Err("search attempt limit reached".into()));
            }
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
            let tree = self.tree.as_mut().unwrap();
            if !tree.enter_node() {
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
