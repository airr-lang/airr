//! Exclusive operation counts. Only the diagnostic path reads a clock.
//! A cache entry contains the cost of one CPU call, never a subtree total.
use super::*;
use serde::Serialize;
use std::time::Instant;

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq, Serialize)]
pub struct Cost {
    pub terms: usize,
    pub frames: usize,
    pub substitution: usize,
    pub reduction: usize,
    pub comparison: usize,
    /// Distinct nontrivial pairs and successful lookups, within comparison frames.
    pub syntax_pairs: usize,
    pub syntax_hits: usize,
    pub inference: usize,
    pub universes: usize,
    pub substitution_hits: usize,
    pub inference_hits: usize,
    pub application_hits: usize,
    pub reduction_hits: usize,
}

impl Cost {
    fn combine(self, rhs: Self, f: fn(usize, usize) -> usize) -> Self {
        Self {
            terms: f(self.terms, rhs.terms),
            frames: f(self.frames, rhs.frames),
            substitution: f(self.substitution, rhs.substitution),
            reduction: f(self.reduction, rhs.reduction),
            comparison: f(self.comparison, rhs.comparison),
            syntax_pairs: f(self.syntax_pairs, rhs.syntax_pairs),
            syntax_hits: f(self.syntax_hits, rhs.syntax_hits),
            inference: f(self.inference, rhs.inference),
            universes: f(self.universes, rhs.universes),
            substitution_hits: f(self.substitution_hits, rhs.substitution_hits),
            inference_hits: f(self.inference_hits, rhs.inference_hits),
            application_hits: f(self.application_hits, rhs.application_hits),
            reduction_hits: f(self.reduction_hits, rhs.reduction_hits),
        }
    }
}

impl std::ops::Sub for Cost {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.combine(rhs, |a, b| a - b)
    }
}
impl std::ops::Add for Cost {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.combine(rhs, |a, b| a + b)
    }
}

#[derive(Clone, Copy, Default, Debug, Serialize)]
pub struct DeclarationCost {
    pub executed: Cost,
    pub cached: Cost,
    pub lowered: usize,
    pub calls: usize,
    /// CPU checks at non-generic universe arguments, excluding lowering,
    /// dependency checks and hits on already validated instances.
    pub specialized_calls: usize,
    pub specialized_frames: usize,
    pub cache_hits: usize,
    pub instance_hits: usize,
    pub elapsed_ns: u64,
}

impl std::ops::AddAssign for DeclarationCost {
    fn add_assign(&mut self, rhs: Self) {
        self.executed = self.executed + rhs.executed;
        self.cached = self.cached + rhs.cached;
        self.lowered += rhs.lowered;
        self.calls += rhs.calls;
        self.specialized_calls += rhs.specialized_calls;
        self.specialized_frames += rhs.specialized_frames;
        self.cache_hits += rhs.cache_hits;
        self.instance_hits += rhs.instance_hits;
        self.elapsed_ns += rhs.elapsed_ns;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Limit {
    pub resource: &'static str,
    /// Attempted total, including the operation refused at the boundary.
    pub used: usize,
    pub limit: usize,
}

#[derive(Default, Debug)]
pub struct Profile {
    pub failure: Option<serde_json::Value>,
    pub declarations: HashMap<NameId, DeclarationCost>,
    pub direct: HashSet<NameId>,
    pub path: Vec<NameId>,
    pub limit: Option<Limit>,
    /// Peak capacity of the term, frame and memo vectors, excluding the input.
    pub arena_bytes: usize,
    pub depth: usize,
    pub level_nodes: usize,
}

impl Profile {
    pub fn dependencies(&self, root: NameId) -> DeclarationCost {
        let mut cost = DeclarationCost::default();
        for (&id, &item) in &self.declarations {
            if id != root {
                cost += item;
            }
        }
        cost
    }
}

pub(super) struct Trace {
    pub instance: Vec<i64>,
    pub report: Profile,
    current: NameId,
    start: Instant,
    executed: Cost,
    cached: Cost,
}

impl Session<'_, '_> {
    pub(super) fn cost(&self) -> Cost {
        let w = &self.work;
        let budget::Counts { terms, frames } = self.counts();
        Cost {
            terms,
            frames,
            substitution: w.substitution as usize,
            reduction: w.reduction as usize,
            comparison: w.comparison as usize,
            syntax_pairs: w.syntax_pairs as usize,
            syntax_hits: w.syntax_hits as usize,
            universes: w.universes as usize,
            inference: frames
                - (w.substitution + w.reduction + w.comparison + w.universes) as usize,
            substitution_hits: w.substitution_hits as usize,
            inference_hits: w.inference_hits as usize,
            application_hits: w.application_hits as usize,
            reduction_hits: w.reduction_hits as usize,
        }
    }

    pub(super) fn start_trace(&mut self, root: NameId) {
        self.trace = Some(Box::new(Trace {
            instance: Vec::new(),
            report: Profile::default(),
            current: root,
            start: Instant::now(),
            executed: self.cost(),
            cached: self.charged,
        }));
    }

    // Switch on entry and return, so even a failed child cannot be charged
    // twice. All paths to the same declaration share one row.
    pub(super) fn switch(&mut self, next: NameId) {
        if self.trace.is_none() {
            return;
        }
        let cost = self.cost();
        let t = self.trace.as_mut().unwrap();
        let row = t.report.declarations.entry(t.current).or_default();
        let now = Instant::now();
        row.elapsed_ns += now.duration_since(t.start).as_nanos() as u64;
        row.executed = row.executed + (cost - t.executed);
        row.cached = row.cached + (self.charged - t.cached);
        t.start = now;
        t.executed = cost;
        t.cached = self.charged;
        t.current = next;
    }

    pub(super) fn arena_bytes(&self) -> usize {
        self.plans.bytes()
            + self.binder_labels.bytes()
            + self.shared.as_ref().map_or(0, |s| s.parameter_capacity) * size_of::<i64>()
            + self.terms.capacity() * size_of::<cpu::Term>()
            + self.work.frames.capacity() * size_of::<cpu::Frame>()
            + self.work.recent.capacity() * size_of::<i64>()
            + self.input_slots.capacity() * size_of::<u32>()
            + (self.work.opened.capacity() + self.work.checked.capacity()) * size_of::<i64>()
            + (self.work.applications.capacity()
                + self.work.substitutions.capacity()
                + self.work.beta.capacity())
                * 32
            + self.work.syntax.capacity() * 32
            + self.work.converted.capacity() * 32
            + self.work.rebuilt.capacity() * 48
            + self.work.constructors.capacity() * 32
            + (self.work.heads.capacity()
                + self.work.steps.capacity()
                + self.work.known_types.capacity())
                * 24
    }

    pub(super) fn diagnostic(&self, error: &anyhow::Error) -> Option<Limit> {
        let (resource, used, limit) = match error.root_cause().to_string().as_str() {
            "proof dependency depth limit exceeded" => ("depth", self.depth, self.depth_limit()),
            "proof term limit exceeded" => (
                "terms",
                (self.terms.len() + self.charged.terms).max(TERM_LIMIT + 1),
                TERM_LIMIT,
            ),
            "proof work limit exceeded" if self.work.expansion > 0 => (
                "expansion",
                self.work.expansion as usize,
                self.work.expansion_limit as usize,
            ),
            "proof work limit exceeded" => (
                "frames",
                (self.work.frames.len() + self.charged.frames).max(TERM_LIMIT + 1),
                TERM_LIMIT,
            ),
            "universe node limit exceeded" => ("universe_nodes", TERM_LIMIT + 1, TERM_LIMIT),
            _ => return None,
        };
        Some(Limit {
            resource,
            used,
            limit,
        })
    }
}

impl Session<'_, '_> {
    // Capture while the CPU's temporary nodes are still live. The term IDs
    // are meaningful only within this diagnostic, never accepted as input.
    pub(super) fn capture_failure(&mut self) {
        use serde_json::json;
        let w = &self.work;
        let t = self.trace.as_ref().unwrap();
        let describe = |id: i64| {
            let Some(term) = self.terms.get(id as usize) else {
                return serde_json::Value::Null;
            };
            let mut head = id;
            let mut args = 0;
            while self.terms[head as usize].kind == cpu::app(0, 0).kind {
                head = self.terms[head as usize].a;
                args += 1;
            }
            let name = self
                .instances
                .iter()
                .find_map(|((n, _), (i, _))| (*i == head).then(|| self.env.display_name(*n)));
            json!({"id":id,"kind":term.kind,"size":term.size,"loose":term.loose,"latest":term.latest,
                "head":head,"constant":name,"arguments":args})
        };
        let operation = match w.operation {
            0 => "inference",
            1 | 5 => "substitution",
            2 => "reduction",
            3 => "comparison",
            4 => "universes",
            _ => "kernel",
        };
        let mut detail = json!({"name":self.env.display_name(t.current),"line":self.env.declarations[&t.current].line,
            "universe_ids":t.instance,"operation":operation});
        if w.operation == 4 {
            detail["levels"] = json!([w.subject, w.peer]);
        } else if w.operation >= 0 {
            detail["subterm"] = describe(w.subject);
            if w.operation == 3 {
                detail["other"] = describe(w.peer);
            }
            if matches!(w.operation, 1 | 5) {
                if w.expansion == 0 {
                    detail["binder_depth"] = json!(w.peer);
                } else {
                    // Counts stop at refusal. A memo hit can represent many
                    // occurrences without allocating another traversal frame.
                    detail["open_occurrences_at_least"] = json!(w.expansion);
                    detail["traversal_frames"] = json!(w.peer);
                    detail["expansion_path"] = json!(if w.operation == 5 {
                        "scoped applications"
                    } else {
                        "substitution"
                    });
                }
            }
        }
        self.trace.as_mut().unwrap().report.failure = Some(detail);
    }
}

// Snapshot the current declaration without switching away from it.
#[derive(Clone, Copy)]
pub(super) struct Stamp {
    pub at: Instant,
    pub own: u64,
    pub terms: usize,
    pub lowered: usize,
}

impl Trace {
    pub(super) fn stamp(&self, terms: usize) -> Stamp {
        let at = Instant::now();
        let row = &self.report.declarations[&self.current];
        Stamp {
            at,
            own: row.elapsed_ns + at.duration_since(self.start).as_nanos() as u64,
            terms: row.executed.terms + (terms - self.executed.terms),
            lowered: row.lowered,
        }
    }
}
