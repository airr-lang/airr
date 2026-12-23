//! Merge the sorted candidate lists with one heap entry per live node.
//! Node IDs and rule indices preserve insertion order when costs tie.
use super::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Cursor {
    score: i64,
    node: usize,
    depth: i64,
    candidates: Vec<i64>,
}

pub(super) struct Queue {
    penalties: Vec<i64>,
    handles: Vec<usize>,
    selected: Option<usize>,
    max_depth: i64,
    heap: BinaryHeap<Reverse<Cursor>>,
    bytes: usize,
    cost: i64,
    depth: i64,
    cut: bool,
}

impl Queue {
    pub(super) fn new(costs: &[Value], rules: &[Value], depth: i64) -> Checked<Self> {
        ensure!(
            rules.len() == costs.len(),
            "expected one penalty per indexed rule"
        );
        ensure!((0..=64).contains(&depth), "invalid search depth");
        let penalties = costs
            .iter()
            .map(|cost| {
                let Value::I64(k) = cost else {
                    bail!("expected a rule penalty")
                };
                ensure!((1..=10000).contains(k), "invalid search penalty");
                Ok(*k)
            })
            .collect::<Checked<Vec<_>>>()?;
        Ok(Self {
            penalties,
            handles: rules.iter().map(slot).collect::<Checked<_>>()?,
            selected: None,
            max_depth: depth,
            heap: BinaryHeap::new(),
            bytes: 0,
            cost: 0,
            depth: 0,
            cut: false,
        })
    }

    pub(super) fn bytes(&self) -> usize {
        self.bytes
            + self.penalties.capacity() * size_of::<i64>()
            + self.handles.capacity() * size_of::<usize>()
            + self.heap.capacity() * size_of::<Cursor>()
    }

    fn enqueue(&mut self, node: usize, mut candidates: Vec<i64>) {
        // Pop from the end. Sort only the rules matching this conclusion.
        candidates.sort_unstable_by_key(|&i| Reverse((self.penalties[i as usize], i)));
        self.bytes += candidates.capacity() * size_of::<i64>();
        self.heap.push(Reverse(Cursor {
            score: self.cost + self.penalties[*candidates.last().unwrap() as usize],
            node,
            depth: self.depth,
            candidates,
        }));
    }

    fn pop(&mut self) -> Option<(usize, i64, bool)> {
        let Reverse(mut cursor) = self.heap.pop()?;
        let node = cursor.node;
        let rule = cursor.candidates.pop().unwrap();
        self.selected = Some(self.handles[rule as usize]);
        self.cost = cursor.score;
        self.depth = cursor.depth + 1;
        if let Some(&next) = cursor.candidates.last() {
            cursor.score += self.penalties[next as usize] - self.penalties[rule as usize];
            self.heap.push(Reverse(cursor));
            Some((node, rule, false))
        } else {
            self.bytes -= cursor.candidates.capacity() * size_of::<i64>();
            Some((node, rule, true))
        }
    }
}

impl Writable {
    // Keep one actual open premise from the deepest non-redundant path,
    // breaking ties in queue order. Never publish a speculative handle.
    fn note_premise(&mut self, depth: i64, cost: i64) -> Checked<()> {
        let tree = self.tree.as_ref().unwrap();
        if tree.blocked.as_ref().is_some_and(|old| old.depth >= depth) {
            return Ok(());
        }
        let Some(id) = tree.queue.as_ref().and_then(|q| q.selected) else {
            return Ok(());
        };
        let handle = self
            .handles
            .get(&id)
            .context("expired indexed rule")?
            .clone();
        let Some(rule) = self.rule_name(handle)? else {
            return Ok(());
        };
        // Ex falso is a fallback for every conclusion, including False.
        if rule == "False::elim" {
            return Ok(());
        }
        if let Some(premise) = self.steps()?.describe_target()? {
            self.tree.as_mut().unwrap().blocked = Some(airr_proof_ir::SearchPremise {
                rule,
                premise,
                depth,
                cost,
            });
        }
        Ok(())
    }

    pub(super) fn next_rule(
        &mut self,
        mark: usize,
        base: usize,
        advance: bool,
    ) -> Checked<Result<Value, String>> {
        let tree = self.tree.as_mut().context("missing search tree")?;
        let queue = tree.queue.as_ref().context("missing rule priorities")?;
        if advance {
            let (cost, depth, limit) = (queue.cost, queue.depth, queue.max_depth);
            if self.tracing && self.report.len() < 32768 {
                self.report
                    .push_str(&format!("  node depth={depth} cost={cost}\n"));
            }
            if let Some(matches) = self.steps()?.search_candidates(base, cost, depth)? {
                self.note_premise(depth, cost)?;
                let tree = self.tree.as_mut().unwrap();
                if !tree.enter_node() {
                    return Ok(Err("search node limit reached".into()));
                }
                if !matches.is_empty() {
                    let queue = tree.queue.as_mut().unwrap();
                    if depth == limit {
                        queue.cut = true;
                    } else {
                        let node = self.next;
                        self.next += 1;
                        queue.enqueue(node, matches);
                        self.steps()?.save_branch(base, node)?;
                    }
                }
            }
        }
        let queue = self.tree.as_mut().unwrap().queue.as_mut().unwrap();
        let Some((id, rule, last)) = queue.pop() else {
            return Ok(Ok(Value::I64(if queue.cut { -2 } else { -1 })));
        };
        if !self.resume_search(mark, base, id)? {
            return Ok(Err("search attempt limit reached".into()));
        }
        if last {
            self.steps()?.discard_branch(id)?;
        }
        if self.tracing && self.report.len() < 32768 {
            self.report
                .push_str(&format!("  branch {id} rule={rule}\n"));
        }
        Ok(Ok(Value::I64(rule)))
    }
}
