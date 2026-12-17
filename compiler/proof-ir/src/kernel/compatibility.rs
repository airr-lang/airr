//! An isolated experiment. A trial produces only diagnostics. No checked
//! declaration, mutable library or cache can be obtained from it.
use super::{
    shape::{Shape::*, bind},
    *,
};

#[derive(Debug, serde::Serialize)]
pub struct Trial {
    /// An earlier root exhausted the shared ledger. This request never ran.
    pub untested: bool,
    pub own: DeclarationCost,
    pub dependencies: DeclarationCost,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub generics: Option<GenericComparison>,
    /// Exclusive cost in this request, absent for replayed failures.
    pub blocker_cost: Option<DeclarationCost>,
    pub failure: Option<serde_json::Value>,
    pub limit: Option<Limit>,
    pub depth: usize,
    pub path: Vec<String>,
    pub root: String,
    /// None means the root failed. An empty list means no axioms used.
    pub used: Option<Vec<String>>,
    pub blocker: Option<String>,
    pub error: Option<String>,
}

/// A report-only session. Neither the underlying library nor a Checked
/// value may escape, even when a caller asks for just one theorem.
pub struct DiagnosticSurvey<'a>(Library<'a>);

impl DiagnosticSurvey<'_> {
    pub fn budget(&self) -> LibraryBudget {
        self.0.budget()
    }
    pub fn usage(&self) -> LibraryUsage {
        self.0.usage()
    }
    pub fn exhausted(&self) -> Option<Limit> {
        self.0.session.shared.as_ref().unwrap().exhausted
    }
    pub fn last_limit(&self) -> Option<Limit> {
        self.0.last_limit()
    }
    pub fn last_active_path(&self) -> &[NameId] {
        self.0.last_active_path()
    }
    pub fn last_cached_tail(&self) -> &[NameId] {
        self.0.last_cached_tail()
    }
    pub fn observe(&mut self, root: NameId) -> Result<Vec<String>> {
        let checked = self.0.check(root)?;
        let used = used_axioms(&checked);
        if checked.policy.standard == AxiomPolicy::LeanCompatible {
            // The full policy also computes formal paths. Compare them to
            // the independent set obtained from the checked closure.
            ensure!(
                checked.paths.keys().eq(used.iter()),
                "inconsistent axiom paths"
            );
        }
        Ok(used)
    }
}

fn used_axioms(checked: &Checked<'_>) -> Vec<String> {
    let mut used = checked
        .dependencies()
        .chain(std::iter::once(&checked.env.declarations[&checked.name]))
        .filter(|c| matches!(c.kind, Kind::Axiom { .. }))
        .map(|c| checked.env.display_name(c.name))
        .collect::<Vec<_>>();
    used.sort();
    used
}

impl Pending {
    pub fn diagnostic_survey(
        &self,
        budget: LibraryBudget,
        allow: &[&str],
    ) -> Result<DiagnosticSurvey<'_>> {
        budget.validate()?;
        let standard = AxiomPolicy::LeanCompatible.allowed();
        let mut library = if standard.iter().all(|n| allow.contains(n)) {
            self.library_with_policy(budget, AxiomPolicy::LeanCompatible)
        } else {
            self.library(budget)
        };
        for &name in allow {
            ensure!(standard.contains(&name), "unknown standard axiom {name}");
            if let Some(d) = self.find(name) {
                ensure!(
                    matches!(d.kind, Kind::Axiom { is_unsafe: false }),
                    "expected standard axiom {name}"
                );
                library.session.standard.insert(d.name);
            }
        }
        Ok(DiagnosticSurvey(library))
    }

    pub fn compatibility(
        &self,
        budget: LibraryBudget,
        allow: &[&str],
        roots: &[&str],
    ) -> Result<Vec<Trial>> {
        self.compatibility_with_generics(budget, allow, roots, false)
    }

    pub fn compatibility_with_generics(
        &self,
        budget: LibraryBudget,
        allow: &[&str],
        roots: &[&str],
        compare: bool,
    ) -> Result<Vec<Trial>> {
        let mut library = self.diagnostic_survey(budget, allow)?.0;
        let mut trials = Vec::new();
        for &name in roots {
            let d = self
                .diagnostic_root(name)
                .with_context(|| format!("unknown declaration {name}"))?;
            let mut report = Profile::default();
            let untested = library.exhausted().is_some();
            library.session.generic_sample = compare.then(Box::default);
            let result = library.profile(d.name, &mut report);
            let generics = library
                .session
                .generic_sample
                .take()
                .map(|sample| sample.compare(&library.session));
            let mut row = Trial {
                generics,
                untested,
                own: report
                    .declarations
                    .get(&d.name)
                    .copied()
                    .unwrap_or_default(),
                dependencies: report.dependencies(d.name),
                blocker_cost: library
                    .last_active_path()
                    .last()
                    .and_then(|n| report.declarations.get(n))
                    .copied(),
                limit: report.limit,
                depth: report.depth,
                path: report.path.iter().map(|&n| self.display_name(n)).collect(),
                failure: report.failure,
                root: name.into(),
                used: None,
                blocker: None,
                error: None,
            };
            match result {
                Ok(checked) => {
                    row.used = Some(used_axioms(&checked));
                }
                Err(e) => {
                    row.blocker = library
                        .last_active_path()
                        .last()
                        .map(|n| self.display_name(*n));
                    row.error = Some(format!("{e:#}"));
                }
            }
            trials.push(row);
        }
        Ok(trials)
    }

    fn eq_family(&self) -> Result<NameId> {
        let eq = self.find("Eq").context("missing Eq")?.name;
        let (group, schema) = self.checked_group(eq)?;
        ensure!(
            group.types == [eq] && matches!(schema, Schema::Equality),
            "expected standard equality"
        );
        Ok(eq)
    }

    // The full group, including the recursor, is checked by ordinary
    // lowering. Pin the meaning of the family and its sole introduction.
    fn proposition_family(
        &self,
        name: &str,
        intro: &str,
        params: u64,
    ) -> Result<(&Declaration, &Declaration)> {
        let d = self.find(name).context("missing proposition")?;
        let c = self.find(intro).context("missing introduction")?;
        let group = self.group(d.name).context("missing proposition group")?;
        ensure!(
            group.types == [d.name]
                && group.ctors == [c.name]
                && matches!(d.kind,Kind::Inductive{num_params, num_indices:0, is_rec:false,..} if num_params==params),
            "invalid standard proposition {name}"
        );
        Ok((d, c))
    }
}

impl Session<'_, '_> {
    pub(super) fn standard_axiom(&mut self, d: &Declaration, args: &[i64]) -> Result<i64> {
        let env = self.env;
        let schema = match (env.display_name(d.name).as_str(), d.level_params.as_slice()) {
            ("propext", []) => {
                let (iff, intro) = env.proposition_family("Iff", "Iff.intro", 2)?;
                ensure!(
                    iff.level_params.is_empty()
                        && intro.level_params.is_empty()
                        && bind(&[Prop, Prop], Prop, Pi).matches(env, iff.ty)
                        && bind(
                            &[
                                Prop,
                                Prop,
                                bind(&[Var(1)], Var(1), Pi),
                                bind(&[Var(1)], Var(3), Pi)
                            ],
                            Data(iff.name).apply([Var(3), Var(2)]),
                            Pi
                        )
                        .matches(env, intro.ty),
                    "invalid standard Iff"
                );
                bind(
                    &[Prop, Prop, Data(iff.name).apply([Var(1), Var(0)])],
                    AtOne(env.eq_family()?).apply([Prop, Var(2), Var(1)]),
                    Pi,
                )
            }
            ("Classical.choice", [u]) => {
                let (ne, intro) = env.proposition_family("Nonempty", "Nonempty.intro", 1)?;
                ensure!(
                    matches!(ne.level_params.as_slice(),[v] if bind(&[Sort(*v)],Prop,Pi).matches(env,ne.ty))
                        && matches!(intro.level_params.as_slice(),[v] if bind(&[Sort(*v),Var(0)],Const(ne.name,*v).apply([Var(1)]),Pi).matches(env,intro.ty)),
                    "invalid standard Nonempty"
                );
                bind(&[Sort(*u), Const(ne.name, *u).apply([Var(0)])], Var(1), Pi)
            }
            ("Quot.sound", [u]) => {
                let q = env.find("Quot").context("missing Quot")?;
                let mk = env.find("Quot.mk").context("missing Quot.mk")?;
                ensure!(
                    matches!(q.kind, Kind::Quotient(crate::QuotKind::Type))
                        && matches!(mk.kind, Kind::Quotient(crate::QuotKind::Ctor)),
                    "invalid quotient primitives"
                );
                let ctor = Const(mk.name, *u).apply([Var(4), Var(3)]);
                bind(
                    &[
                        Sort(*u),
                        bind(&[Var(0), Var(1)], Prop, Pi),
                        Var(1),
                        Var(2),
                        Var(2).apply([Var(1), Var(0)]),
                    ],
                    Const(env.eq_family()?, *u).apply([
                        Const(q.name, *u).apply([Var(4), Var(3)]),
                        ctor.clone().apply([Var(2)]),
                        ctor.apply([Var(1)]),
                    ]),
                    Pi,
                )
            }
            _ => bail!("invalid standard axiom declaration"),
        };
        ensure!(schema.matches(env, d.ty), "invalid standard axiom type");
        let ty = self.lower(env, d, args, d.ty)?;
        ensure!(
            self.run_cpu(cpu::Request::Compare(ty, ty))?,
            "ill-typed standard axiom"
        );
        self.add(cpu::global(ty, -1))
    }
}
