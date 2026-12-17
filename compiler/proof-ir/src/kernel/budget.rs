//! One ledger per immutable library. Discarding scratch storage or rolling
//! back a failed declaration never refunds work.
use super::*;
use serde::Serialize;

#[derive(Clone, Copy, Debug, Serialize)]
pub struct LibraryBudget {
    /// Only shared verification accepts an explicit dependency depth.
    pub depth: usize,
    /// Per declaration instance (one unit for an inductive block).
    pub local_frames: usize,
    pub local_terms: usize,
    /// Open occurrences in one expanded expression, independent of DAG sharing.
    pub expansion: usize,
    pub total_frames: usize,
    pub total_terms: usize,
    pub instances: usize,
    pub visits: usize,
    /// Term, frame, substitution and inference memo arenas.
    pub arena_bytes: usize,
}

impl LibraryBudget {
    pub const MAX_DEPTH: usize = 256;
    pub const MAX_LOCAL: usize = 2_000_000;

    pub fn for_shared_check(shared: bool, depth: Option<&str>) -> Result<Option<Self>> {
        Self::for_shared_options(shared, depth.map(|value| ("--depth", value)))
    }

    /// Both formal entry points take limits from the caller alone.
    pub fn for_shared_options<'a>(
        shared: bool,
        options: impl IntoIterator<Item = (&'a str, &'a str)>,
    ) -> Result<Option<Self>> {
        let mut budget = Self::default();
        let mut seen = HashSet::new();
        for (flag, value) in options {
            ensure!(shared, "{flag} requires --proof-library");
            ensure!(seen.insert(flag), "duplicate {flag}");
            budget.set_local(flag, value)?;
        }
        Ok(shared.then_some(budget))
    }

    pub fn set_local(&mut self, flag: &str, value: &str) -> Result<()> {
        let mut next = *self;
        let target = match flag {
            "--depth" => &mut next.depth,
            "--local-frames" => &mut next.local_frames,
            "--local-terms" => &mut next.local_terms,
            "--expansion" => &mut next.expansion,
            _ => bail!("unknown library budget {flag}"),
        };
        *target = value.parse().with_context(|| format!("invalid {flag}"))?;
        next.validate()?;
        *self = next;
        Ok(())
    }

    pub fn validate(&self) -> Result<()> {
        self.validate_depth()?;
        for (flag, value) in [
            ("--local-frames", self.local_frames),
            ("--local-terms", self.local_terms),
            ("--expansion", self.expansion),
        ] {
            ensure!(
                (1..=Self::MAX_LOCAL).contains(&value),
                "{flag} must be between 1 and {}",
                Self::MAX_LOCAL
            );
        }
        Ok(())
    }

    pub fn validate_depth(&self) -> Result<()> {
        ensure!(
            (1..=Self::MAX_DEPTH).contains(&self.depth),
            "shared depth must be between 1 and {}",
            Self::MAX_DEPTH
        );
        Ok(())
    }
}

impl Default for LibraryBudget {
    fn default() -> Self {
        Self {
            depth: DEPTH_LIMIT,
            local_frames: TERM_LIMIT,
            local_terms: TERM_LIMIT,
            expansion: TERM_LIMIT,
            total_frames: 2_000_000_000,
            total_terms: 1_000_000_000,
            instances: 2_000_000,
            visits: 500_000_000,
            arena_bytes: 2 << 30,
        }
    }
}

#[derive(Clone, Copy, Default, Debug, Serialize)]
pub struct LibraryUsage {
    pub executed: Cost,
    pub instances: usize,
    pub instance_hits: usize,
    pub visits: usize,
    pub arena_bytes: usize,
    /// Live terms at the end of the request, excluding retired scratch.
    pub retained_terms: usize,
    /// Allocated term slots, including room for subsequent requests.
    pub term_capacity: usize,
    pub universe_nodes: usize,
    pub committed: usize,
}

// Above 8M slots, a single Vec doubling costs at least 448 MiB. Keep
// ordinary small arenas on Vec's growth path. For large ones allow room
// for a CPU request in increments of at most 1M additional spare slots.
fn term_growth(len: usize, cap: usize, request: usize, room: usize) -> usize {
    let spare = cap - len;
    if cap < 8 << 20 || request <= spare {
        return 0;
    }
    let needed = request - spare;
    let step = (1 << 20).min(room / 2);
    needed.max(step).min(room)
}

#[derive(Clone, Copy, Default)]
pub(super) struct Counts {
    pub terms: usize,
    pub frames: usize,
}

#[derive(Default)]
pub(super) struct Ledger {
    pub budget: LibraryBudget,
    pub usage: LibraryUsage,
    pub limit: Option<Limit>,
    pub exhausted: Option<Limit>,
    // The local baseline advances by each child's exclusive cost on return.
    base: Counts,
    pub retired: Counts,
    // Lengths of the term and label prefixes at the last installation
    // of an instance or literal. No shared ID can point past them.
    pub published: (usize, usize),
    pub inserted: Vec<Instance>,
    // The library keeps its universe interner across declaration rollbacks.
    // Only the positional parameter IDs survive here, never instance IDs.
    pub parameters: [Vec<i64>; 9],
    pub parameter_capacity: usize,
    // At the native stack boundary only the name and universe arguments
    // survive rollback. No term in the abandoned arena is reusable.
    pub deferred: Option<Instance>,
    pub cached_tail: Vec<NameId>,
    pub edges: HashMap<NameId, HashSet<NameId>>,
}

impl Ledger {
    pub fn new(budget: LibraryBudget) -> Self {
        Self {
            budget,
            ..Self::default()
        }
    }
    pub(super) fn refuse<T>(
        &mut self,
        resource: &'static str,
        used: usize,
        limit: usize,
        global: bool,
    ) -> Result<T> {
        self.limit = Some(Limit {
            resource,
            used,
            limit,
        });
        if global {
            self.exhausted = self.limit;
        }
        bail!("{resource} limit exceeded")
    }

    pub fn visit(&mut self, n: usize) -> Result<()> {
        self.usage.visits = self.usage.visits.saturating_add(n);
        if self.usage.visits > self.budget.visits {
            return self.refuse(
                "library visits",
                self.usage.visits,
                self.budget.visits,
                true,
            );
        }
        Ok(())
    }

    pub fn reserve(&mut self) -> Result<()> {
        self.usage.instances += 1;
        if self.usage.instances > self.budget.instances {
            return self.refuse(
                "library instances",
                self.usage.instances,
                self.budget.instances,
                true,
            );
        }
        Ok(())
    }
}

impl Session<'_, '_> {
    // The full capacity is still charged by arena_bytes. This is only
    // a growth hint. It neither grants additional terms nor changes the
    // refusal reported when the ledger is exhausted.
    pub(super) fn reserve_terms(&mut self, request: usize) -> Result<()> {
        let cap = self.terms.capacity();
        let spare = cap - self.terms.len();
        if request <= spare || cap < 8 << 20 {
            return Ok(());
        }
        let bytes = self.shared.as_ref().unwrap().budget.arena_bytes;
        let room = bytes.saturating_sub(self.arena_bytes()) / size_of::<cpu::Term>();
        let growth = term_growth(self.terms.len(), cap, request, room);
        if growth > 0 {
            self.terms.try_reserve_exact(spare + growth)?;
        }
        Ok(())
    }

    pub(super) fn counts(&self) -> Counts {
        let retired = self
            .shared
            .as_ref()
            .map_or_else(Counts::default, |s| s.retired);
        Counts {
            terms: self.terms.len() + retired.terms,
            frames: self.work.frames.len() + retired.frames,
        }
    }

    pub(super) fn begin_unit(&mut self) -> (Counts, Counts) {
        let now = self.counts();
        let ledger = self.shared.as_mut().unwrap();
        let parent = std::mem::replace(&mut ledger.base, now);
        self.reset_frames();
        (parent, now)
    }

    pub(super) fn end_unit(&mut self, (parent, start): (Counts, Counts)) {
        let now = self.counts();
        let ledger = self.shared.as_mut().unwrap();
        ledger.base.terms = parent.terms + (now.terms - start.terms);
        ledger.base.frames = parent.frames + (now.frames - start.frames);
        self.reset_frames();
    }

    // Only at declaration boundaries. No CPU continuation is live here.
    fn reset_frames(&mut self) {
        let now = self.counts();
        let ledger = self.shared.as_mut().unwrap();
        ledger.retired.frames = now.frames;
        self.work.epoch += self.work.frames.len() as i64 + 1;
        self.work.frames.clear();
        let b = ledger.budget;
        self.work.limit = b
            .local_frames
            .saturating_sub(now.frames - ledger.base.frames)
            .min(b.total_frames.saturating_sub(now.frames)) as i64;
    }

    pub(super) fn library_limits(&mut self, extra_term: usize) -> Result<()> {
        self.library_attempt(extra_term, 0)
    }

    // Decimal conversion runs before the CPU request. Debit one frame per
    // existing limb, up to and including the first unaffordable column.
    pub(super) fn charge_decimal(&mut self, columns: usize) -> Result<()> {
        if columns == 0 {
            return Ok(());
        }
        let left = (self.work.limit as usize).saturating_sub(self.work.frames.len());
        let charged = columns.min(left + 1);
        self.shared.as_mut().unwrap().retired.frames += charged;
        self.work.reduction += charged as i64;
        self.work.limit -= charged as i64;
        self.library_limits(0)
    }

    // Universe reduction can refuse the next frame before pushing it.
    // Charge that attempt to the limiting budget for the diagnostic.
    pub(super) fn library_attempt(&mut self, extra_term: usize, extra_frame: usize) -> Result<()> {
        let now = self.counts();
        let bytes = self.arena_bytes();
        let meter = self.shared.as_mut().unwrap();
        meter.usage.arena_bytes = meter.usage.arena_bytes.max(bytes);
        let b = meter.budget;
        let terms = now.terms + extra_term;
        let frames = now.frames + extra_frame;
        if terms > b.total_terms {
            return meter.refuse("library terms", terms, b.total_terms, true);
        }
        if frames > b.total_frames {
            return meter.refuse("library frames", frames, b.total_frames, true);
        }
        if bytes > b.arena_bytes {
            return meter.refuse("library arena bytes", bytes, b.arena_bytes, true);
        }
        if terms - meter.base.terms > b.local_terms {
            return meter.refuse(
                "declaration terms",
                terms - meter.base.terms,
                b.local_terms,
                false,
            );
        }
        if frames - meter.base.frames > b.local_frames {
            return meter.refuse(
                "declaration frames",
                frames - meter.base.frames,
                b.local_frames,
                false,
            );
        }
        Ok(())
    }

    pub(super) fn run_cpu(&mut self, request: cpu::Request) -> Result<bool> {
        self.run_with_hypotheses(request, &mut vec![])
    }

    pub(super) fn run_with_hypotheses(
        &mut self,
        request: cpu::Request,
        hypotheses: &mut Vec<i64>,
    ) -> Result<bool> {
        let before = self.terms.len();
        if let Some(meter) = &self.shared {
            let now = self.counts();
            let free = meter
                .budget
                .local_terms
                .saturating_sub(now.terms - meter.base.terms)
                .min(meter.budget.total_terms.saturating_sub(now.terms));
            self.work.term_limit = (before + free) as i64;
            self.reserve_terms(free)?;
        }
        self.work.operation = -1;
        self.work.denied_terms = 0;
        let result = cpu::run(
            &mut self.levels,
            &mut self.terms,
            &mut self.work,
            &self.labels,
            request,
            hypotheses,
        )
        .map_err(anyhow::Error::msg);
        if self.shared.is_some() {
            // Fields and Check return only a verdict. Fresh locals, inferred
            // types and reduced terms never become part of the shared prefix.
            let limits = self.library_limits(self.work.denied_terms as usize);
            if self.trace.is_some() && (result.is_err() || limits.is_err()) {
                self.capture_failure();
            }
            self.shared.as_mut().unwrap().retired.terms += self.terms.len() - before;
            self.work.applications.clear();
            self.work.rebuilt.clear();
            self.work.substitutions.clear();
            self.work.beta.clear();
            self.work.heads.clear();
            self.work.steps.clear();
            self.work.constructors.clear();
            self.work.known_types.clear();
            self.work.syntax.clear();
            self.work.converted.clear();
            self.terms.truncate(before);
            limits?;
        }
        result
    }
}
