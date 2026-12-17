//! Diagnostic replay of the signature of a checked generic theorem.
//! The proof and all its dependencies still go through normal admission.
use super::*;
use std::time::Instant;

#[derive(Default, Debug, serde::Serialize)]
pub struct GenericComparison {
    pub checks: usize,
    pub check_frames: usize,
    /// CPU signature frames are a subset of check_frames. The balance
    /// covers the witness and final conversion against that signature.
    pub signature_frames: usize,
    /// Input expressions visited and terms allocated exclude nested declarations.
    pub type_inputs: usize,
    pub body_inputs: usize,
    pub type_terms: usize,
    pub body_terms: usize,
    pub check_terms: usize,
    pub definition_checks: usize,
    pub definition_frames: usize,
    pub definition_signature_frames: usize,
    pub check_ns: u64,
    pub type_ns: u64,
    pub body_ns: u64,
    /// Inclusive across nested calls. Do not add to exclusive times.
    pub dependency_ns: u64,
    pub compared: usize,
    pub rolled_back: usize,
    pub mismatches: usize,
    pub first_mismatch: Option<String>,
    pub replay_nodes: usize,
    pub replay_ns: u64,
}

#[derive(Default)]
pub(super) struct Sample {
    report: GenericComparison,
    checked: Vec<Instance>,
}

impl Sample {
    pub(super) fn checkpoint(&self) -> usize {
        self.checked.len()
    }

    // A deferred child can be admitted again under the same key before
    // the root ends. Retain the cost but never replay the retired attempt.
    pub(super) fn rollback(&mut self, mark: usize) {
        self.report.rolled_back += self.checked.len() - mark;
        self.checked.truncate(mark);
    }

    pub(super) fn record_definition(&mut self, frames: usize, signature: usize) {
        self.report.definition_checks += 1;
        self.report.definition_frames += frames;
        self.report.definition_signature_frames += signature;
    }

    pub(super) fn record(
        &mut self,
        key: &Instance,
        frames: usize,
        signature: usize,
        times: [cost::Stamp; 4],
    ) {
        let [start, ty, body, end] = times;
        let report = &mut self.report;
        report.checks += 1;
        report.check_frames += frames;
        report.signature_frames += signature;
        report.type_inputs += ty.lowered - start.lowered;
        report.body_inputs += body.lowered - ty.lowered;
        report.type_terms += ty.terms - start.terms;
        report.body_terms += body.terms - ty.terms;
        report.check_terms += end.terms - body.terms;
        report.type_ns += ty.own - start.own;
        report.body_ns += body.own - ty.own;
        report.check_ns += end.own - body.own;
        let wall = body.at.duration_since(start.at).as_nanos() as u64;
        report.dependency_ns += wall.saturating_sub(body.own - start.own);
        self.checked.push(key.clone());
    }

    pub(super) fn compare(mut self, source: &Session<'_, '_>) -> GenericComparison {
        if self.checked.is_empty() {
            return self.report;
        }
        let start = Instant::now();
        // Keep level IDs comparable, but never intern a level or spend a
        // frame in the checker. One private copy per nonempty root.
        let mut scratch = Session::new(source.env);
        let levels = &source.levels;
        scratch.levels = cpu::Levels {
            nodes: levels.nodes.clone(),
            ids: levels.ids.clone(),
            guards: levels.guards.clone(),
            guard_args: levels.guard_args.clone(),
        };
        scratch.work.limit = source.shared.as_ref().unwrap().budget.local_frames as i64;
        let report = &mut self.report;
        for key in self.checked {
            // A parent can fail after checking its child. Resolve by full
            // key again here, never by a slot saved before rollback.
            let Some(&(global, _)) = source.instances.get(&key) else {
                report.rolled_back += 1;
                continue;
            };
            let d = &source.env.declarations[&key.0];
            scratch.work.frames.clear();
            report.compared += 1;
            match replay(source, &mut scratch, d, &key.1, global) {
                Ok(count) => report.replay_nodes += count,
                Err(e) => {
                    report.mismatches += 1;
                    report.first_mismatch.get_or_insert_with(|| {
                        format!("{} at {:?}: {e}", source.env.display_name(key.0), key.1)
                    });
                }
            }
        }
        report.replay_ns = start.elapsed().as_nanos() as u64;
        self.report
    }
}

// Walk the checked type and the proposed instance together. Retain the
// source level expressions: a normalized imax may have lost its parameters.
// Compare as we instantiate, without allocating a second term graph.
fn replay(
    source: &Session<'_, '_>,
    scratch: &mut Session<'_, '_>,
    d: &Declaration,
    args: &[i64],
    global: i64,
) -> Result<usize> {
    let env = source.env;
    let terms = &source.terms;
    let params = scratch.parameters(d)?;
    let &(generic, _) = source
        .instances
        .get(&(d.name, params))
        .context("missing generic")?;
    let locals = d
        .level_params
        .iter()
        .copied()
        .zip(args.iter().copied())
        .collect();
    let mut levels = HashMap::new();
    let mut level = |u| scratch.level(env, &locals, &mut levels, u);
    let mut stack = vec![(d.ty, terms[generic as usize].a, terms[global as usize].a)];
    let mut seen = HashSet::new();
    while let Some((expr, from, to)) = stack.pop() {
        if !seen.insert((expr, from, to)) {
            continue;
        }
        let a = terms
            .get(from as usize)
            .context("missing generic type node")?;
        let b = terms
            .get(to as usize)
            .context("missing instance type node")?;
        match env.expr(expr) {
            Expr::Sort(u) => ensure!(a.kind == b.kind && level(*u)? == b.a, "sort"),
            Expr::Const(name, us) => {
                let args = us
                    .iter()
                    .copied()
                    .map(&mut level)
                    .collect::<Result<Vec<_>>>()?;
                let expected = source
                    .instances
                    .get(&(*name, args))
                    .context("missing constant")?;
                ensure!(expected.0 == to, "constant");
            }
            Expr::BVar(_) => ensure!((a.kind, a.a) == (b.kind, b.a), "bound index"),
            Expr::Nat(_) | Expr::Str(_) => ensure!(from == to, "literal"),
            Expr::Proj { value, .. } => {
                ensure!(
                    (a.kind, a.b, a.label) == (b.kind, b.b, b.label),
                    "projection"
                );
                stack.push((*value, a.a, b.a));
            }
            Expr::Let {
                ty, value, body, ..
            } => {
                ensure!(a.kind == b.kind, "let");
                let x = terms.get(a.a as usize).context("missing let binder")?;
                let y = terms.get(b.a as usize).context("missing let binder")?;
                ensure!(x.kind == y.kind, "let binder");
                stack.extend([(*ty, x.a, y.a), (*value, a.b, b.b), (*body, x.b, y.b)]);
            }
            Expr::Lam(_) | Expr::Forall(_) | Expr::App(..) => {
                ensure!(a.kind == b.kind, "application or binder");
                for (id, (x, y)) in env.expr(expr).children().zip([(a.a, b.a), (a.b, b.b)]) {
                    stack.push((id, x, y));
                }
            }
        }
    }
    Ok(seen.len())
}
