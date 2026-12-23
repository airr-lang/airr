//! Evidence belongs to one project and one verification mode. Cached syntax
//! alone never supplies a successful verification in a fresh session.
use super::*;
use crate::{
    cfg::{Cfg, VcMode},
    modules::Project,
};
use airr_proof_ir::vc::prefix as slicing;
#[cfg(feature = "compiler")]
use airr_proof_ir::vc::digest;
use airr_proof_ir::vc::{Proof, counting, gpu, storage};
use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, json};
use std::collections::VecDeque;
mod goals;
mod profile;
use profile::elapsed;

#[cfg(feature = "compiler")]
const VERSION: &str = "airr-vc-1";
#[cfg(feature = "compiler")]
const MAX_FILE: usize = 64 << 20;

fn failure_note(cfg: &Cfg, mode: VcMode, law: bool, refuted: bool) -> &'static str {
    if cfg.single_file || mode != VcMode::Native {
        return "";
    }
    // Archive and protected checks cannot switch to a trusted solver.
    if refuted
        || law
        || cfg.editor
        || cfg.resident
        || cfg.vc_input.is_some()
        || cfg.vc_output.is_some()
        || cfg.contract_file.is_some()
        || cfg.validator.is_some()
        || cfg.read_request.is_some()
    {
        return " [--vc=native]";
    }
    " [--vc=native]. --vc=z3_without_native trusts Z3 for unresolved goals. \
     --vc-report counts them as trusted_z3"
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Unit {
    target: Json,
    proofs: Vec<Proof>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    numeric: Option<gpu::Certificate>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    counting: Option<counting::Certificate>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Archive {
    format: String,
    context: Json,
    units: VecDeque<Unit>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    storage: Vec<storage::Certificate>,
    #[serde(default, skip_serializing_if = "VecDeque::is_empty")]
    borrowed_storage: VecDeque<storage::Certificate>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    prefixes: Vec<Option<slicing::Certificate>>,
}

// Only VC evidence can cross edits. Unit mode keys by the complete target.
// Goal mode pairs occurrences by role, then checks the exact target or
// filters individual propositions. Never import an old build context.
#[derive(Default)]
struct Reuse {
    pool: HashMap<Json, VecDeque<Unit>>,
    hits: usize,
    misses: usize,
    replayed: usize,
    fresh: usize,
    goals: bool,
    partial: usize,
}

impl Reuse {
    #[cfg(feature = "compiler")]
    fn new(units: VecDeque<Unit>, goals: bool) -> Self {
        let mut reuse = Self {
            goals,
            ..Self::default()
        };
        for mut unit in units {
            reuse
                .pool
                .entry(if goals {
                    goals::role(&unit.target)
                } else {
                    unit.target.take()
                })
                .or_default()
                .push_back(unit);
        }
        reuse
    }

    fn lookup(
        &mut self,
        target: &Json,
        count: usize,
        partial: &mut Vec<Option<Proof>>,
    ) -> Result<Option<Unit>, &'static str> {
        let role = self.goals.then(|| goals::role(target));
        let unit = self
            .pool
            .get_mut(role.as_ref().unwrap_or(target))
            .and_then(VecDeque::pop_front);
        if self.goals
            && let Some(unit) = unit
        {
            if unit.target == *target {
                self.hits += 1;
                self.replayed += count;
                return Ok(Some(unit));
            }
            *partial = goals::select(unit, target)?;
            if partial.len() != count {
                return Err("VC target or proof count mismatch");
            }
            let matched = partial.iter().flatten().count();
            self.partial += 1;
            self.replayed += matched;
            self.fresh += count - matched;
            return Ok(None);
        }
        if unit.is_some() {
            self.hits += 1;
            self.replayed += count;
        } else {
            self.misses += 1;
            self.fresh += count;
        }
        Ok(unit)
    }
}

#[derive(Default)]
pub(crate) struct ContractSession {
    profile: profile::Profile,
    #[cfg(feature = "compiler")]
    pub(super) protected_task: Option<String>,
    #[cfg(feature = "compiler")]
    validated_plans: Vec<Json>,
    #[cfg(feature = "compiler")]
    validation_error: Option<String>,
    pub(super) checking: HashSet<(usize, Position)>,
    // Sample checks can be shared inside one preview, never as verified bodies.
    #[cfg(feature = "compiler")]
    pub(super) previewed: HashSet<(usize, Position)>,
    pub(super) proved_laws: HashSet<(usize, usize)>,
    pub(crate) reviewing_axioms: bool,
    pub(super) orders_checked: bool,
    pub(super) equality_trait: Option<crate::modules::TraitId>,
    pub(super) equality_checked: bool,
    pub(super) has_invariants: bool,
    pub(in crate::check) observations: HashSet<(usize, Position)>,
    pub(in crate::check) observed_calls:
        HashMap<(crate::modules::FunctionId, Position), crate::modules::FunctionId>,
    pub(super) methods: HashMap<(usize, Position), method::Method>,
    pub(super) trait_reads: HashSet<(crate::modules::TraitId, usize)>,
    pub(super) track_costs: bool,
    resource_reports: Vec<String>,
    effect_reports: Vec<String>,
    bodies: HashMap<(usize, Position), Verification>,
    // Search hints only. A use site always checks its own typed goal.
    lemma_cases: HashMap<(usize, Position), Proof>,
    input: Option<Archive>,
    reuse: Option<Reuse>,
    output: VecDeque<Unit>,
    core: usize,
    exact: usize,
    linear: usize,
    selected_read: bool,
    read_reports: Vec<String>,
    hinted: usize,
    lp_branches: usize,
    trusted: usize,
    float_units: usize,
    kernel_rne: usize,
    exact_reals: usize,
    real_intervals: usize,
    float_reductions: usize,
    counting_steps: usize,
    range_sums: usize,
    traces: Vec<trace::Unit>,
    #[cfg(feature = "compiler")]
    captures: Vec<Json>,
    #[cfg(feature = "compiler")]
    host: Vec<storage::Target>,
    borrowed_targets: Vec<storage::Target>,
    borrowed_storage: Vec<storage::Certificate>,
    #[cfg(feature = "compiler")]
    prefixes: Vec<Option<slicing::Certificate>>,
    #[cfg(feature = "compiler")]
    prefix_targets: Vec<Json>,
    #[cfg(feature = "compiler")]
    rewrites: HashMap<Position, Rewrite>,
}

impl ContractSession {
    pub(in crate::check) fn record_effects(&mut self, f: &Function<'_>) {
        let allocation = if f.no_alloc {
            " heap_allocations=0"
        } else {
            ""
        };
        let purity = if f.pure { " pure=true" } else { "" };
        let domain = if !f.contract.requires.is_empty() || !f.contract.slices.is_empty() {
            " domain=preconditions"
        } else {
            ""
        };
        self.effect_reports.push(format!(
            "host_effects function={} scope=all_paths{allocation}{purity}{domain}",
            f.name
        ));
    }

    pub(crate) fn record_entry_guard(&mut self, name: &str) {
        self.effect_reports.push(format!(
            "rust_entry function={name} guard=ContractError panic_path=may_allocate"
        ));
    }

    pub(crate) fn uses_trusted_solver(&self) -> bool {
        self.trusted != 0
    }

    pub(crate) fn parallel_reduction(&self, owner: usize, f: &Function<'_>) -> bool {
        self.verified(owner, f).is_some_and(|v| v.parallel_reduction)
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn float_identity(
        &self,
        owner: usize,
        caller: Position,
        pos: Position,
        format: super::Format,
        op: &crate::value::Operator,
        rhs: i128,
    ) -> bool {
        !self.uses_trusted_solver()
            && self
                .bodies
                .get(&(owner, caller))
                .and_then(|b| b.float_identities.get(&pos))
                .is_some_and(
                    |rule| matches!(rule, Some((f, o, r)) if *f == format && o == op && *r == rhs),
                )
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn input_guards(&self, owner: usize, pos: Position) -> Vec<[i64; 2]> {
        self.bodies
            .iter()
            .filter(|((m, _), _)| *m == owner)
            .filter_map(|(_, v)| v.input_guards.get(&pos).cloned())
            .reduce(|mut a, b| {
                a.retain(|g| b.binary_search(g).is_ok());
                a
            })
            .unwrap_or_default()
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn validate_plan(
        &mut self,
        cfg: &Cfg,
        kind: &str,
        values: &[i64],
    ) -> Result<(), String> {
        cfg.validate_plan(kind, values)?;
        if self.input.is_some() || cfg.vc_output.is_some() {
            self.validated_plans.push(json!([kind, values]));
        }
        Ok(())
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn reject_deletion(&mut self, reason: String) {
        self.validation_error.get_or_insert(reason);
    }

    pub fn new(cfg: &Cfg) -> Result<Self, Diagnostic> {
        let mut state = Self::default();
        state.profile.start = cfg.vc_profile.then(std::time::Instant::now);
        #[cfg(feature = "compiler")]
        if let Some(path) = &cfg.vc_input {
            let started = state.profile.clock();
            let file = std::fs::File::open(path)?;
            state.profile.archive_bytes = file.metadata()?.len();
            if state.profile.archive_bytes > MAX_FILE as u64 {
                return Err(error(Position::START, "VC archive exceeds size limit"));
            }
            use std::io::Read;
            let mut bytes = Vec::with_capacity(state.profile.archive_bytes as usize);
            file.take(MAX_FILE as u64 + 1).read_to_end(&mut bytes)?;
            if bytes.len() > MAX_FILE {
                return Err(error(Position::START, "VC archive exceeds size limit"));
            }
            let archive: Archive = serde_json::from_slice(&bytes)
                .map_err(|e| error(Position::START, format!("invalid VC archive: {e}")))?;
            drop(bytes);
            if archive.format != VERSION {
                return Err(error(Position::START, "unsupported VC archive"));
            }
            state.profile.decode = elapsed(started);
            if cfg.reuse_vc {
                let started = state.profile.clock();
                state.reuse = Some(Reuse::new(archive.units, cfg.reuse_goals));
                state.profile.index = elapsed(started);
            } else {
                state.input = Some(archive);
            }
        }
        Ok(state)
    }
    pub(in crate::check) fn verified(
        &self,
        owner: usize,
        f: &Function<'_>,
    ) -> Option<&Verification> {
        self.bodies.get(&(owner, f.pos))
    }
    pub(super) fn record_body(&mut self, owner: usize, f: &Function<'_>, checked: Verification) {
        if let Some(r) = &checked.recurrence
            && let Some(report) = r.report(f.name)
        {
            self.resource_reports.push(report);
        }
        self.bodies.insert((owner, f.pos), checked);
    }
    pub(crate) fn checked_call(
        &self,
        owner: usize,
        caller: Position,
        at: Position,
        callee: crate::modules::FunctionId,
    ) -> bool {
        self.bodies.get(&(owner, caller)).and_then(|body| body.calls.get(&at)) == Some(&callee)
    }

    pub(crate) fn entry_guards(
        &self,
        owner: usize,
        f: &Function<'_>,
    ) -> Option<&EntryGuards> {
        let guards = &self.verified(owner, f)?.guards;
        (guards.conditions.len() == f.contract.requires.len()).then_some(guards)
    }
    pub(super) fn check(
        &mut self,
        project: &Project<'_>,
        owner: usize,
        f: &Function<'_>,
        caller: Option<Call<'_>>,
        solver: Solver,
    ) -> Result<Option<read::EntryRead>, Diagnostic> {
        self.profile.emit += solver.emit_ns;
        let started = self.profile.clock();
        let vc = &solver.conditions;
        let locals = solver.locals.as_deref().unwrap_or_default();
        let name = f.name;
        #[cfg(feature = "query")]
        if let Some(query) = project.goal_query(caller.as_ref().map_or(owner, |c| c.module)) {
            for g in &vc.goals {
                let at = Position {
                    line: g.line,
                    column: g.column,
                };
                query.observe(at, name, &g.kind, || {
                    super::goals::state(vc, Some(&solver), g)
                });
            }
        }
        let fail = |why: &str| error(f.pos, format!("{name}: {why}"));
        let mut target = if project.cfg.vc_trace
            || project.cfg.vc_output.is_some()
            || project.cfg.read_request.is_some()
            || project.cfg.vc_input.is_some()
        {
            let caller = serde_json::to_value(caller).map_err(|e| fail(&e.to_string()))?;
            let params = f
                .parameters
                .iter()
                .map(|p| {
                    json!([
                        p.name,
                        p.ty.as_ref().map(ToString::to_string),
                        p.reference,
                        p.mutable,
                        f.contract.slices.get(p.name).map(ToString::to_string)
                    ])
                })
                .collect::<Vec<_>>();
            json!({"module":owner,"function":name,"position":f.pos,"caller":caller,
                "parameters":params,"length":f.contract.implicit,"return_sources":f.return_origins.parameters(),
                "integer":"checked-i64","locals":locals,"conditions":vc})
        } else {
            Json::Null
        };
        let read = &solver.read;
        if !target.is_null() && !solver.floats.is_empty() {
            target["float"] = json!({
                "model": airr_proof_ir::vc::float::Model::VERSION,
                "inputs": solver.floats.inputs,
                "literals": solver.floats.literals,
                "operations": solver.floats.steps,
                "comparisons": solver.floats.comparisons,
            });
            if !solver.floats.reductions.is_empty() {
                target["float"]["reductions"] = json!(solver.floats.reductions);
            }
        }
        if !solver.predicates.is_empty() && !target.is_null() {
            target["predicates"] = json!(solver.predicates);
        }
        if !solver.views.columns.is_empty() && !target.is_null() {
            target["element_fields"] = json!(solver.views.columns);
        }
        if !solver.lemmas.is_empty() && !target.is_null() {
            target["lemmas"] = json!(solver.lemmas);
        }
        if !solver.integer_theorems.is_empty() && !target.is_null() {
            target["integer_theorems"] = json!(solver.integer_theorems);
        }
        if let Some(theorem) = &solver.theorem
            && !target.is_null()
        {
            target["theorem"] = json!(theorem);
        }
        if !solver.calls.is_empty() && !target.is_null() {
            target["calls"] = json!(solver.calls);
        }
        if !solver.stability.is_empty() && !target.is_null() {
            target["stability"] = json!(solver.stability);
        }
        if !solver.orders.is_empty() && !target.is_null() {
            target["orders"] = json!(solver.orders);
        }
        if let Some(instance) = &solver.comparison
            && !target.is_null()
        {
            target["comparison"] = json!(instance);
        }
        if let Some(instance) = &solver.record_law
            && !target.is_null()
        {
            target["record_law"] = json!(instance);
        }
        if let Some(request) = read
            && !target.is_null()
        {
            target["entry_read"] = json!(request);
        }
        self.profile.target += elapsed(started);
        if !solver.floats.is_empty() {
            let started = self.profile.clock();
            self.float_units += 1;
            self.float_reductions += solver.floats.reductions.len();
            // Reconstruct the arithmetic before using any candidate proof,
            // including replay and runs without a report.
            self.kernel_rne += solver
                .floats
                .check_closed(|index, report| {
                    if project.cfg.proof_report {
                        let mut row = json!(report);
                        row["function"] = json!(name);
                        row["float_operation"] = json!(index);
                        eprintln!("axioms {row}");
                    }
                })
                .map_err(|why| fail(&format!("float validation failed ({why:#})")))?;
            for c in &solver.floats.comparisons {
                if c.inputs.is_empty() && !c.uses_reduction {
                    self.exact_reals += 1;
                } else {
                    self.real_intervals += 1;
                }
            }
            self.kernel_rne += solver
                .floats
                .check_reals(vc, |i, report| {
                    if project.cfg.proof_report {
                        let mut row = json!(report);
                        row["function"] = json!(name);
                        row["real_comparison"] = json!(i);
                        eprintln!("axioms {row}");
                    }
                })
                .map_err(|why| fail(&format!("real validation failed ({why:#})")))?;
            self.profile
                .verify
                .set(self.profile.verify.get() + elapsed(started));
        }
        let source = self
            .verify_unit(
                project,
                name,
                f.pos,
                vc,
                target,
                None,
                Some((&solver, Some(f))),
            )
            .map_err(|mut e| {
                predicate::explain(project, &solver, &mut e);
                e
            })?;
        if solver.theorem.is_some() {
            self.exact += 1;
        }
        self.exact += solver.integer_theorems.len();
        if project.cfg.vc_trace
            && let Some(plan) = solver.trace
        {
            self.traces.last_mut().expect("trace for checked unit").plan = Some(plan);
        }
        Ok(solver
            .read
            .filter(|_| matches!(source, Some(trace::Source::Core))))
    }

    // Both host contracts and device access maps provide compiler-owned
    // targets. Only evidence may come from the input archive.
    #[cfg(feature = "compiler")]
    pub(in crate::check) fn check_unit(
        &mut self,
        project: &Project<'_>,
        name: &str,
        position: Position,
        vc: &Conditions,
        target: Json,
    ) -> Result<(), Diagnostic> {
        self.check_device(project, name, position, vc, target, None)
    }

    #[cfg(feature = "compiler")]
    pub(in crate::check) fn check_device(
        &mut self,
        project: &Project<'_>,
        name: &str,
        position: Position,
        vc: &Conditions,
        target: Json,
        numeric: Option<&gpu::Target>,
    ) -> Result<(), Diagnostic> {
        self.verify_unit(project, name, position, vc, target, numeric, None)
            .map(drop)
    }

    pub(super) fn check_invariant(
        &mut self,
        project: &Project<'_>,
        owner: usize,
        name: &str,
        position: Position,
        solver: Solver,
    ) -> Result<(), Diagnostic> {
        self.profile.emit += solver.emit_ns;
        let vc = &solver.conditions;
        let target = if project.cfg.vc_trace
            || project.cfg.vc_output.is_some()
            || project.cfg.vc_input.is_some()
        {
            json!({"module":owner, "struct":name, "position":position, "conditions":vc,
                "predicates":solver.predicates})
        } else {
            Json::Null
        };
        self.verify_unit(
            project,
            name,
            position,
            vc,
            target,
            None,
            Some((&solver, None)),
        )?;
        if project.cfg.vc_trace {
            self.traces.last_mut().expect("trace for checked unit").plan = solver.trace;
        }
        Ok(())
    }

    fn verify_unit(
        &mut self,
        project: &Project<'_>,
        name: &str,
        position: Position,
        vc: &Conditions,
        mut target: Json,
        numeric: Option<&gpu::Target>,
        body: Option<(&Solver, Option<&Function<'_>>)>,
    ) -> Result<Option<trace::Source>, Diagnostic> {
        let host = body.map(|(solver, _)| solver);
        let observe = host
            .and_then(|s| s.read.as_ref())
            .map(read::EntryRead::operation);
        let mut observed = None;
        let mut reused_lemmas = HashSet::new();
        let mut hints = HashSet::new();
        let mut applications = host.into_iter().flat_map(|s| &s.lemmas).peekable();
        let mut lemma_cases = None;
        // A trait law can authorize every generic client. Even when Z3 is
        // requested as a comparison, independently validate its evidence.
        let law = host.is_some_and(|s| s.comparison.is_some() || s.record_law.is_some());
        let mode = if law || project.cfg.editor || project.cfg.resident { VcMode::Native } else { project.cfg.vc };
        let fail = |why: &str| error(position, format!("{name}: {why}"));
        let started = self.profile.clock();
        let mut checked = vc.validated().map_err(|e| fail(&e.to_string()))?;
        if project.cfg.vc_profile {
            checked = checked.with_profile(&self.profile.cases);
        }
        self.profile.validate += elapsed(started);
        let started = self.profile.clock();
        let recording = project.cfg.vc_output.is_some();
        if let Some(formula) = numeric
            && !target.is_null()
        {
            target["numeric"] = json!(formula);
        }
        let counts = host.and_then(|s| s.trace.as_ref()).and_then(|plan| {
            let counts = plan.counting.as_deref()?;
            if !target.is_null() {
                target["counting"] = json!({
                    "loop":plan.loops, "events":plan.calls, "recurrence":plan.recurrence, "target":counts,
                });
            }
            Some(counts)
        });
        let mut counting = None;
        let mut certificate = None;
        self.profile.target += elapsed(started);
        let started = self.profile.clock();
        let mut partial = Vec::new();
        let saved = if let Some(input) = &mut self.input {
            let unit = input
                .units
                .pop_front()
                .ok_or_else(|| fail("missing VC unit"))?;
            if unit.target != target {
                return Err(fail("VC target or proof count mismatch"));
            }
            Some(unit)
        } else if let Some(reuse) = &mut self.reuse {
            if target.is_null() {
                return Err(fail("missing current VC target"));
            }
            reuse
                .lookup(&target, vc.goals.len(), &mut partial)
                .map_err(fail)?
        } else {
            None
        };
        let mut candidate = if let Some(unit) = saved {
            if unit.proofs.len() != vc.goals.len()
                || unit.numeric.is_some() != numeric.is_some()
                || unit.counting.is_some() != counts.is_some()
            {
                return Err(fail("VC target or proof count mismatch"));
            }
            certificate = unit.numeric;
            counting = unit.counting;
            Some(unit.proofs.into_iter())
        } else {
            None
        };
        self.profile.lookup += elapsed(started);
        #[cfg(feature = "compiler")]
        let mut selected = if let Some(request) = &project.cfg.read_request {
            lean::select(
                request,
                &target,
                host,
                vc,
                &checked,
                &mut self.selected_read,
            )?
        } else {
            None
        };
        #[cfg(not(feature = "compiler"))]
        let mut selected: Option<(usize, Proof)> = None;
        let mut proofs = vec![];
        let mut pending = vec![];
        let replayed = project.cfg.vc_trace.then(|| {
            (0..vc.goals.len())
                .map(|i| candidate.is_some() || partial.get(i).is_some_and(Option::is_some))
                .collect::<Vec<_>>()
        });
        let search = self.profile.clock();
        let before = self.profile.verify.get();
        let mut sources = project
            .cfg
            .vc_trace
            .then(|| vec![trace::Source::TrustedZ3; vc.goals.len()]);
        for (i, g) in vc.goals.iter().enumerate() {
            #[cfg(feature = "compiler")]
            let probe = project.cfg.preview.costs.as_ref().map(|log| {
                log.begin(
                    name,
                    g,
                    checked.goal_size(i),
                    &project.cfg.preview.columns,
                    |id, x| {
                        let origin = host.and_then(|s| {
                            s.shifts.values().find_map(|(v, pos)| {
                                matches!(v.node(), airr_proof_ir::vc::Node::Var(i, _) if *i == id)
                                    .then(|| project.cfg.preview.columns.original(*pos))
                            })
                        });
                        (super::goals::profile_term(vc, host, x), origin)
                    },
                )
            });
            #[cfg(feature = "compiler")]
            let checked = match &probe {
                Some(probe) => checked.with_profile(&probe.counters),
                None => checked,
            };
            let mode = if mode == VcMode::Z3WithoutNative
                && host.is_some_and(|s| s.native_steps.contains(&i))
            {
                VcMode::Native
            } else {
                mode
            };
            let pos = Position {
                line: g.line,
                column: g.column,
            };
            let verify = |proof: &Proof| {
                let started = self.profile.clock();
                let verified = if project.cfg.proof_report
                    && matches!(
                        proof,
                        Proof::Core(_) | Proof::ReadBound(_) | Proof::FloatDecide
                    ) {
                    let emit = |part: Option<usize>, report: airr_proof_ir::AxiomReport| {
                        let mut row = json!(report);
                        row["function"] = json!(name);
                        row["operation"] = json!(g.operation);
                        row["conjunct"] = json!(part);
                        eprintln!("axioms {row}");
                    };
                    checked
                        .verify_with_reports(i, proof)
                        .inspect_err(|e| {
                            emit(
                                None,
                                airr_proof_ir::AxiomReport::rejected(
                                    airr_proof_ir::AxiomPolicy::AirrStrict,
                                    "vc",
                                    e,
                                ),
                            );
                        })
                        .map(|reports| {
                            for (part, report) in reports.into_iter().enumerate() {
                                emit(Some(part), report);
                            }
                        })
                } else {
                    checked.verify(i, proof)
                };
                self.profile
                    .verify
                    .set(self.profile.verify.get() + elapsed(started));
                verified
                    .map_err(|e| error(pos, format!("{name}: invalid {} proof ({e:#})", g.kind)))
            };
            let application = applications.next_if(|site| site.conclusion == i);
            #[cfg(feature = "compiler")]
            let hit = candidate.is_some() || partial.get(i).is_some_and(Option::is_some);
            let proof = if let Some(proofs) = &mut candidate {
                // A supplied certificate is mandatory. Never fall back to
                // a local hint or fresh search on failed archive replay.
                let p = proofs.next().ok_or_else(|| fail("missing VC proof"))?;
                verify(&p)?;
                p
            } else if let Some(p) = partial.get_mut(i).and_then(Option::take) {
                verify(&p)?;
                p
            } else if let Some((_, proof)) = selected.take_if(|(id, _)| *id == i) {
                verify(&proof)?;
                proof
            } else if g.kind == airr_proof_ir::vc::float::DECIDE {
                let proof = Proof::FloatDecide;
                verify(&proof)?;
                proof
            } else if mode == VcMode::Z3Only {
                pending.push(i);
                continue;
            } else {
                let core = checked.prove_core(i);
                if let Some(site) = application
                    && let Some(hint) = self.lemma_cases.get(&(site.owner, site.definition))
                    && matches!(&core, Ok(None))
                    && verify(hint).is_ok()
                {
                    if sources.is_some() {
                        reused_lemmas.insert(i);
                    }
                    hint.clone()
                } else if mode == VcMode::Smt
                    && matches!(&core, Ok(None))
                    && let Some(proof) =
                        checked
                            .prove_with_hints(i, Solver::coefficients)
                            .map_err(|e| {
                                error(
                                    pos,
                                    format!("{name}: invalid SMT evidence for {} ({e:#})", g.kind),
                                )
                            })?
                {
                    // prove_with_hints has replayed every leaf against this VC.
                    self.hinted += 1;
                    hints.insert(i);
                    proof
                } else {
                    let mut lp_branches = 0;
                    let cases = || {
                        if mode == VcMode::Native && let Some(mut solve) = project.vc_lp_worker() {
                            return checked.prove_cases_with_lp(i, |width, rows| {
                                let weights = solve(width, rows)?;
                                lp_branches += usize::from(!weights.is_empty());
                                Ok(weights)
                            });
                        }
                        checked.prove_cases(i)
                    };
                    let proof =
                        match core.and_then(|p| p.map_or_else(cases, Ok)) {
                            Ok(p) => p,
                            Err(_) if mode == VcMode::Z3WithoutNative => {
                                pending.push(i);
                                continue;
                            }
                            Err(e) => {
                                let example = counterexample::find(body, g);
                                let note = failure_note(&project.cfg, mode, law, example.is_some());
                                let mut why =
                                    format!("{name}: cannot prove {} ({e}){note}", g.kind);
                                if let Some(example) = example {
                                    why.push_str(&format!("\n  counterexample: {example}"));
                                }
                                #[cfg(feature = "compiler")]
                                let pos = if let Some(at) = host.and_then(|s| s.sample_at) {
                                    if let Some(bounds) = super::sample::comparison(vc, &g.conclusion) {
                                        why.push_str(&format!("\n  required {bounds}"));
                                    }
                                    at
                                } else {
                                    pos
                                };
                                return Err(error(pos, why)
                                    .with_proof_state(super::goals::state(vc, host, g)));
                            }
                        };
                    verify(&proof)?;
                    self.lp_branches += lp_branches;
                    proof
                }
            };
            if let Some((owner, id)) = host.and_then(|s| s.lemma_goal)
                && id == i
                && matches!(proof, Proof::Cases(_))
            {
                lemma_cases = Some((owner, proof.clone()));
            }
            let source = match &proof {
                Proof::Core(_) | Proof::FloatDecide => trace::Source::Core,
                Proof::ReadBound(_) => trace::Source::ReadBound,
                Proof::Cases(_) => trace::Source::LinearCases,
            };
            if observe == Some(i) {
                observed = Some(source);
            }
            if let Some(sources) = &mut sources {
                sources[i] = source;
            }
            match &proof {
                Proof::Core(_) | Proof::FloatDecide => self.core += 1,
                Proof::Cases(_) => self.linear += 1,
                #[cfg(not(feature = "compiler"))]
                Proof::ReadBound(_) => return Err(error(pos, "external proof evidence requires the native compiler")),
                #[cfg(feature = "compiler")]
                Proof::ReadBound(_) => {
                    let op = lean::read_operation(&target, host, g)
                        .ok_or_else(|| error(pos, "readA evidence requires an executable read"))?;
                    self.read_reports.push(format!(
                        "VC readA function={name} operation={op} site={}:{} bits=64 conversion=linear_cases theorem=core replayed={}",
                        pos.line, pos.column, hit
                    ));
                }
            }
            if recording {
                proofs.push(proof);
            }
        }
        self.profile.search += elapsed(search).saturating_sub(self.profile.verify.get() - before);
        if law && project.cfg.vc == VcMode::Z3Only && candidate.is_none() {
            Solver::z3(vc, body, name, &(0..vc.goals.len()).collect::<Vec<_>>())?;
        }
        Solver::z3(vc, body, name, &pending)?;
        self.trusted += pending.len();
        let started = self.profile.clock();
        if let Some(counts) = counts {
            let invalid = |e| fail(&format!("invalid counting evidence: {e:#}"));
            let proof = if let Some(proof) = &counting {
                counts.verify(vc, proof).map_err(invalid)?;
                proof
            } else {
                counting.insert(counts.prove(vc).map_err(invalid)?)
            };
            self.counting_steps += proof.steps.len();
            self.range_sums += usize::from(counts.model.sum.is_some());
        }
        if let Some(formula) = numeric {
            if let Some(evidence) = &certificate {
                formula.verify(evidence).map_err(|e| fail(&e.to_string()))?;
            } else {
                certificate = Some(formula.prove().map_err(|e| fail(&e.to_string()))?);
            }
            if project.cfg.vc_report || project.cfg.vc_trace {
                for &(operation, param, dtype) in &formula.stores {
                    eprintln!(
                        "GPU {name} result_formula op={operation} arg={param} dtype={dtype:?} source=fp_congruence replayed={}",
                        candidate.is_some()
                    );
                }
            }
        }
        self.profile.aux += elapsed(started);
        if let Some((owner, proof)) = lemma_cases {
            self.lemma_cases.insert((owner, position), proof);
        }
        if let Some(sources) = sources {
            self.traces.push(trace::Unit {
                target: target.clone(),
                sources,
                plan: None,
                replayed: replayed.unwrap(),
                reused_lemmas,
                hints,
            });
        }
        if recording {
            self.output.push_back(Unit {
                target,
                proofs,
                numeric: certificate,
                counting,
            });
        }
        Ok(observed)
    }
    /// Rebuild graph edges from checked SSA on replay. A node certificate
    /// alone does not identify which version a pointer reads, or its stream.
    #[cfg(feature = "compiler")]
    pub(in crate::check) fn record_capture(
        &mut self,
        site: Position,
        ordinal: i32,
        plan: &crate::value::CapturePlan,
        schedule: &airr_host_std::tensor::GraphSchedule,
    ) {
        let nodes: Vec<_> = plan
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| {
                json!({
                    "backend": n.backend(), "reads": n.reads, "write": i + 1,
                    "stream": n.stream, "source": n.location
                })
            })
            .collect();
        let waits: Vec<_> = schedule
            .waits
            .iter()
            .map(|edge| {
                json!({
                    "version": edge.version, "from": edge.from,
                    "to": edge.to, "wait_after": edge.wait_after
                })
            })
            .collect();
        self.captures.push(json!({
            "site": site, "ordinal": ordinal, "nodes": nodes,
            "waits": waits, "slots": schedule.slots
        }));
    }

    fn check_selection(&self, project: &Project<'_>) -> Result<(), String> {
        if let Some(request) = &project.cfg.read_request
            && !self.selected_read
        {
            return Err(format!(
                "VerificationError  no matching indexed read {}:{}",
                request.function, request.operation
            ));
        }
        Ok(())
    }

    pub fn finish(&self, project: &Project<'_>) -> Result<(), String> {
        self.check_selection(project)?;
        #[cfg(feature = "compiler")]
        if self.input.is_some() || project.cfg.vc_output.is_some() {
            self.archive(project, None, &[])?;
        }
        #[cfg(feature = "compiler")]
        if let (Some(path), Some(names)) = (&project.cfg.contract_file, &project.cfg.editable) {
            baseline::emit(project, self, path, names)?;
        }
        self.report(project);
        Ok(())
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn record_storage(&mut self, target: storage::Target) {
        self.host.push(target);
    }

    // The caller reconstructs the target from this compilation. On replay
    // consume exactly one certificate per declaration or lowered frame.
    pub(crate) fn borrowed_proof(
        &mut self,
        pos: Position,
    ) -> Result<Option<storage::Certificate>, Diagnostic> {
        self.input
            .as_mut()
            .map(|input| {
                input
                    .borrowed_storage
                    .pop_front()
                    .ok_or_else(|| error(pos, "missing borrowed storage evidence"))
            })
            .transpose()
    }

    pub(crate) fn record_borrowed_storage(
        &mut self,
        target: storage::Target,
        proof: storage::Certificate,
    ) {
        self.borrowed_targets.push(target);
        self.borrowed_storage.push(proof);
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn prepare_prefix(
        &mut self,
        project: &Project<'_>,
        f: &Function<'_>,
    ) -> Result<(), String> {
        if self.trusted != 0 {
            return Ok(());
        }
        let Some(request) = prefix::request(self, project, f) else {
            return Ok(());
        };
        let prefix::Request {
            plan,
            target,
            caller,
            callee,
        } = request;
        // An unsuccessful search leaves the direct lowering intact. Replay
        // never searches for a replacement for a supplied, invalid proof.
        let mut generated = None;
        let proof = if let Some(input) = &self.input {
            let item = input
                .prefixes
                .get(self.prefix_targets.len())
                .ok_or("VerificationError  missing prefix evidence")?;
            if let Some(proof) = item {
                target
                    .verify(caller, callee, proof)
                    .map_err(|e| format!("VerificationError  invalid prefix evidence: {e:#}"))?;
            }
            item
        } else {
            generated = target.prove(caller, callee).ok();
            &generated
        };
        let applied = proof.is_some();
        let steps = proof
            .as_ref()
            .map_or(0, |p| p.caller.len() + p.callee.len());
        let frame = slicing::frame_digest()
            .map_err(|e| format!("VerificationError  invalid prefix declarations: {e:#}"))?;
        self.prefix_targets.push(json!({
            "plan":plan, "target":target, "frame":frame,
            "applied":applied, "steps":steps
        }));
        if applied {
            self.rewrites.insert(f.pos, plan);
        }
        if self.input.is_none() && project.cfg.vc_output.is_some() {
            self.prefixes.push(generated);
        }
        Ok(())
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn prefix_plan(&self, pos: Position) -> Option<Rewrite> {
        self.rewrites.get(&pos).cloned()
    }

    /// Binding the final source prevents replay against a different
    /// lowering, even if its high-level contract goals are identical.
    #[cfg(feature = "compiler")]
    pub(crate) fn finish_build(
        &self,
        project: &Project<'_>,
        rust: &str,
        module_orders: Option<&[&str]>,
    ) -> Result<(), String> {
        if let Some(message) = &self.validation_error {
            return Err(format!("VerificationError  {message}"));
        }
        self.check_selection(project)?;
        let invalid = |e| format!("VerificationError  invalid storage evidence: {e:#}");
        let generated;
        let proofs = if let Some(input) = &self.input {
            &input.storage
        } else {
            generated = self
                .host
                .iter()
                .map(storage::Target::prove)
                .collect::<Result<Vec<_>, _>>()
                .map_err(invalid)?;
            &generated
        };
        if proofs.len() != self.host.len() {
            return Err("VerificationError  storage proof count mismatch".into());
        }
        let mut reports = vec![];
        let mut bounded = 0;
        let mut unknown = 0;
        for (frame, proof) in self.host.iter().zip(proofs) {
            let checked = frame.verify(proof).map_err(invalid)?;
            for (region, result) in frame.regions.iter().zip(checked) {
                if result.unknown.is_some() {
                    unknown += 1;
                } else {
                    bounded += 1;
                }
                if project.cfg.resource_report {
                    let status = match &result.unknown {
                        Some((reason, v)) => format!("unknown reason={reason} value={v}"),
                        None => "bounded heap_allocations=0 auxiliary_space=O(1)".to_owned(),
                    };
                    let (scope, error_path) = if result.unknown.is_some() {
                        ("success", "unknown")
                    } else if result.unresolved.is_empty() && !self.uses_trusted_solver() {
                        ("all_paths", "unreachable")
                    } else {
                        ("success", "may_allocate")
                    };
                    reports.push(format!(
                        "host_loop block={} line={} scope={scope} source=storage swap_sites={} {status} function={} transfers={} diagnostic_checks={} error_path={error_path} external_calls={} replayed={}",
                        region.header, region.line, result.swaps, frame.function, result.transfers,
                        result.diagnostic_sites.len(), result.external_calls.len(), self.input.is_some()
                    ));
                }
            }
        }
        if self.input.is_some() || project.cfg.vc_output.is_some() {
            let mut target = json!({
                "release":project.cfg.release(), "rust":digest(rust.as_bytes()), "frames": self.host,
                "module_orders":module_orders, "policy":project.proof_policy.label(),
                "allowed_axioms":project.proof_policy.allowed(),
                "vector_runtime":digest(include_bytes!("../../../std/scalar_vector.rs")),
            });
            if !self.prefix_targets.is_empty() {
                target["prefixes"] = json!(self.prefix_targets);
            }
            self.archive(project, Some(target), proofs)?;
        }
        self.report(project);
        if project.cfg.vc_report {
            for name in module_orders.unwrap_or_default() {
                eprintln!("VC export={name} trait=TotalPreorder external_impl=unverified");
                if let Some(entry) = self
                    .prefix_targets
                    .iter()
                    .find(|t| t["plan"]["caller"] == **name && t["applied"] == true)
                {
                    eprintln!(
                        "VC export={name} lowering=active_slice prefix_steps={} frame=core replayed={}",
                        entry["steps"],
                        self.input.is_some()
                    );
                } else {
                    let reason = if !project.cfg.release() {
                        "debug_build"
                    } else if !project.cfg.prefix_rewrites || self.uses_trusted_solver() {
                        "trusted_solver"
                    } else if self
                        .prefix_targets
                        .iter()
                        .any(|t| t["plan"]["caller"] == **name)
                    {
                        "missing_frame_proof"
                    } else {
                        "no_matching_prefix"
                    };
                    eprintln!("VC export={name} lowering=direct reason={reason}");
                }
            }
        }
        if project.cfg.vc_report && !self.host.is_empty() {
            eprintln!("VC storage_bounded={bounded} storage_unknown={unknown}");
        }
        if project.cfg.resource_report && self.host.is_empty() {
            eprintln!("host_storage unknown reason=unsupported_lowering");
        }
        for line in reports {
            eprintln!("{line}");
        }
        Ok(())
    }

    fn report(&self, project: &Project<'_>) {
        self.profile.report();
        if project.cfg.resource_report || project.cfg.vc_report {
            for report in &self.effect_reports {
                eprintln!("{report}");
            }
        }
        for (id, unit) in self.traces.iter().enumerate() {
            unit.report(id);
        }
        if project.cfg.vc_report {
            if let Some(r) = &self.reuse {
                let unused: usize = r.pool.values().map(VecDeque::len).sum();
                if r.goals {
                    eprintln!("VC goal_index compared_units={}", r.partial);
                }
                eprintln!(
                    "VC reuse matched_units={} fresh_units={} unused_units={unused} replayed_goals={} fresh_goals={}",
                    r.hits, r.misses, r.replayed, r.fresh
                );
            }
            for report in &self.read_reports {
                eprintln!("{report}");
            }
            eprintln!(
                "VC core={} linear_cases={} trusted_z3={}",
                self.core, self.linear, self.trusted
            );
            if self.float_units != 0 {
                eprintln!(
                    "VC trusted_float_model={} units={} kernel_rne={} kernel_exact={} interval_checks={}",
                    airr_proof_ir::vc::float::Model::VERSION,
                    self.float_units,
                    self.kernel_rne,
                    self.exact_reals,
                    self.real_intervals
                );
                if self.float_reductions != 0 {
                    eprintln!("VC float_reductions={}", self.float_reductions);
                }
            }
            if self.exact != 0 {
                eprintln!("VC exact={}", self.exact);
            }
            if project.cfg.vc == VcMode::Smt {
                eprintln!("VC checked_smt_hints={}", self.hinted);
            }
            if self.lp_branches != 0 {
                eprintln!("VC checked_lp_branches={}", self.lp_branches);
            }
            if self.counting_steps != 0 {
                eprintln!(
                    "VC counting_steps={} range_sums={}",
                    self.counting_steps, self.range_sums
                );
                for report in &self.resource_reports {
                    eprintln!("{report}");
                }
            }
        }
    }

    #[cfg(feature = "compiler")]
    fn archive(
        &self,
        project: &Project<'_>,
        build: Option<Json>,
        storage: &[storage::Certificate],
    ) -> Result<(), String> {
        // Bind even imports whose types or compile-time values affect the
        // program without introducing any contract of their own.
        let sources = project
            .modules
            .iter()
            .map(|m| {
                (
                    &m.name,
                    &m.package_name,
                    airr_proof_ir::vc::digest(m.source_text.as_bytes()),
                )
            })
            .collect::<Vec<_>>();
        let mut context = json!({"sources": sources, "cfg": project.cfg.cache_flags(),
            "debug_assertions": project.cfg.debug_assertions(),
            "skip_panic_check": project.cfg.skip_panic_check});
        if let Some(task) = &self.protected_task {
            context["protected_task"] = json!(task);
        }
        if !self.validated_plans.is_empty() {
            context["validated_plans"] = json!(self.validated_plans);
        }
        if !self.captures.is_empty() {
            context["cuda_graphs"] = json!(self.captures);
        }
        if !self.borrowed_targets.is_empty() {
            context["borrowed_storage"] = json!(self.borrowed_targets);
            context["vector_runtime"] =
                json!(digest(include_bytes!("../../../std/scalar_vector.rs")));
        }
        if let Some(target) = build {
            context["build"] = target;
        }
        if let Some(input) = &self.input {
            if !input.borrowed_storage.is_empty() {
                return Err("VerificationError  extra borrowed storage evidence".into());
            }
            if input.storage.len() != storage.len() {
                return Err("VerificationError  extra storage proof".into());
            }
            if input.prefixes.len() != self.prefix_targets.len() {
                return Err("VerificationError  extra prefix evidence".into());
            }
            if !input.units.is_empty() {
                return Err("VerificationError  extra VC unit".into());
            }
            if input.context != context {
                return Err("VerificationError  VC target dependencies changed".into());
            }
        }
        if let Some(path) = &project.cfg.vc_output {
            if let Ok(p) = path.canonicalize()
                && project.modules.iter().any(|m| {
                    std::path::Path::new(m.source.as_ref())
                        .canonicalize()
                        .ok()
                        .as_ref()
                        == Some(&p)
                })
            {
                return Err("VerificationError  output would overwrite source".into());
            }
            let mut archive = json!({"format":VERSION,"context":context,"units":self.output});
            if !storage.is_empty() {
                archive["storage"] = json!(storage);
            }
            if !self.borrowed_storage.is_empty() {
                archive["borrowed_storage"] = json!(self.borrowed_storage);
            }
            if !self.prefixes.is_empty() {
                archive["prefixes"] = json!(self.prefixes);
            }
            let text = serde_json::to_string(&archive).map_err(|e| e.to_string())?;
            if text.len() > MAX_FILE {
                return Err("VerificationError  VC archive exceeds size limit".into());
            }
            // Enforce the reader's recursion and number limits before
            // replacing any previous evidence.
            serde_json::from_str::<Archive>(&text)
                .map_err(|e| format!("VerificationError  invalid VC archive: {e}"))?;
            crate::aot::publish_text(path, &text)?;
        }
        Ok(())
    }
}
