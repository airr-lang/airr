//! Source identity and name resolution for proof-only declarations.
use super::*;
use airr_proof_ir::{
    Claim, ClaimEvidence, EquationEvidence, Pending, ProofCall, ProofSource, StepKind,
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;

pub(crate) struct ResolvedClaim<'a> {
    pub root: String,
    order: Vec<(String, Claim<'a>)>,
    owners: HashMap<String, (usize, usize)>,
    folds: BTreeMap<String, airr_proof_ir::NatFold>,
    reusable: bool,
}

impl ResolvedClaim<'_> {
    pub(crate) fn evidence(&self) -> &ClaimEvidence {
        &self
            .order
            .last()
            .expect("root follows its dependencies")
            .1
            .evidence
    }
}

fn resolve_steps(
    calls: &mut [ProofCall],
    locals: &mut HashSet<String>,
    resolve: &mut impl FnMut(&mut ProofCall, &HashSet<String>) -> Result<()>,
) -> Result<()> {
    for call in &mut *calls {
        if matches!(call.kind, StepKind::Inspect) {
            continue;
        }
        resolve(call, locals)?;
        match &mut call.kind {
            StepKind::Let(name, _) | StepKind::Intro(name) => {
                locals.insert(name.clone());
            }
            StepKind::Split(split) => {
                resolve_steps(&mut split.zero.1, locals, resolve)?;
                locals.insert(split.predecessor.clone());
                locals.extend(split.hypothesis.iter().cloned());
                resolve_steps(&mut split.succ.1, locals, resolve)?;
                locals.remove(&split.predecessor);
                if let Some(name) = &split.hypothesis {
                    locals.remove(name);
                }
            }
            _ => (),
        }
    }
    for call in calls {
        if let StepKind::Let(name, _) | StepKind::Intro(name) = &call.kind {
            locals.remove(name);
        }
    }
    Ok(())
}

pub(crate) fn update_axiom(name: &str, entry: Option<&Path>, cfg: &crate::cfg::Cfg) -> Result<()> {
    let dir = std::env::current_dir()?;
    let root = Manifest::read(&dir.join("AirR.toml"))
        .map_err(|e| anyhow::anyhow!("{}", e.at("AirR.toml")))?;
    let config = root
        .proof_config(None)
        .map_err(|e| anyhow::anyhow!("{}", e.at("AirR.toml")))?;
    if let Some((source, env)) = config.registered_axiom(name)? {
        let hash = config.update(name, source, &env)?;
        println!("locked {name} from {source} sha256={hash}");
        return Ok(());
    }
    let entry = entry
        .map(|p| dir.join(p))
        .unwrap_or_else(|| {
            let lib = root.library();
            if lib.exists() {
                lib
            } else {
                dir.join("src/main.airr")
            }
        })
        .canonicalize()?;
    let arena = Arena::new();
    let file = entry.to_string_lossy();
    let project = Project::prepare_sources(
        &entry,
        None,
        file.to_string(),
        &arena,
        false,
        cfg,
        RustInputs::Manifest,
        true,
    )
    .map_err(|e| anyhow::anyhow!("{}", e.at(&file)))?;
    // Resolving a file in a dependency must not switch which lock gets updated.
    ensure!(
        project.proof_config.is_root(&dir),
        "entry must belong to the current root project"
    );
    let path = name.replace("::", ".");
    let mut found = None;
    for (owner, m) in project.modules.iter().enumerate() {
        for (index, d) in m.file.proofs.iter().enumerate() {
            if let ProofSource::Claim(c) = &d.proof
                && matches!(c.evidence, ClaimEvidence::Axiom)
            {
                let (full, source) = project.axiom_origin(owner, c.name)?;
                if full == path {
                    ensure!(found.is_none(), "ambiguous declaration {name}");
                    found = Some((source, owner, index));
                }
            }
        }
    }
    let (source, owner, index) = found.with_context(|| format!("unknown defining axiom {name}"))?;
    let (env, _) = project.claim_environment(owner, index)?;
    let hash = project.proof_config.update(name, source, &env)?;
    println!("locked {name} from {source} sha256={hash}");
    Ok(())
}

// A standalone strategy normally gets a single goal. Direct
// references to lemmas and arithmetic operations need the step refiner.
#[derive(Default)]
struct ContextUses {
    lemmas: Vec<(String, Position)>,
    arithmetic: bool,
}

impl ContextUses {
    fn of(f: &parser::Function<'_>) -> Self {
        let mut uses = Self::default();
        uses.visit(f.parameters[0].name, &f.body);
        uses
    }

    fn needs_steps(&self) -> bool {
        self.arithmetic || !self.lemmas.is_empty()
    }

    fn visit(&mut self, receiver: &str, body: &[parser::Statement<'_>]) {
        use parser::Expr;
        for stmt in body {
            for (i, (node, _)) in stmt.expression.iter().enumerate() {
                match node {
                    Expr::Callee { name, dotted: true } => {
                        let Some((base, method)) = name.rsplit_once("::") else {
                            continue;
                        };
                        if base != receiver {
                            continue;
                        }
                        match method {
                            "lemma" => {
                                if let [
                                    (Expr::Text(name), pos),
                                    (Expr::ArgumentValue(1), _),
                                    (Expr::Call { .. }, _),
                                    ..,
                                ] = &stmt.expression[i + 1..]
                                {
                                    self.lemmas.push((name.clone(), *pos));
                                }
                            }
                            "nat_linear_rows" | "nat_combination" | "normalize_nat" => {
                                self.arithmetic = true
                            }
                            _ => (),
                        }
                    }
                    Expr::If { yes, no } => {
                        self.visit(receiver, yes);
                        if let Some(no) = no {
                            self.visit(receiver, no)
                        }
                    }
                    Expr::For { body, .. }
                    | Expr::While { body, .. }
                    | Expr::ConstFor { body, .. } => self.visit(receiver, body),
                    Expr::Match(arms) | Expr::Try { arms, .. } => {
                        if let Expr::Try { body, .. } = node {
                            self.visit(receiver, body)
                        }
                        for arm in arms {
                            self.visit(receiver, &arm.body)
                        }
                    }
                    _ => (),
                }
            }
        }
    }
}

impl<'a> Project<'a> {
    fn axiom_origin(
        &self,
        mut owner: usize,
        name: &str,
    ) -> Result<(String, &airr_proof_ir::PackageSource)> {
        let mut parts = vec![name];
        while let Some(parent) = self.modules[owner].parent {
            parts.push(self.modules[owner].name.rsplit('.').next().unwrap());
            owner = parent;
        }
        let (package, source) = self.modules[owner]
            .axiom_origin
            .as_ref()
            .context("custom axiom requires an identified [package] source")?;
        parts.push(package);
        parts.reverse();
        Ok((parts.join("."), source))
    }

    fn claim_name(&self, owner: usize, id: usize) -> Result<String> {
        let decl = &self.modules[owner].file.proofs[id];
        if let ProofSource::Claim(c) = &decl.proof
            && matches!(c.evidence, ClaimEvidence::Axiom)
        {
            return Ok(self.axiom_origin(owner, c.name)?.0);
        }
        Ok(self.proof_name(owner, decl.proof.name()))
    }

    pub(crate) fn claim_environment(
        &self,
        owner: usize,
        index: usize,
    ) -> Result<(Pending, String)> {
        let claim = self.resolve_claim(owner, index)?;
        Ok((self.build_claim(&claim)?, claim.root))
    }

    pub(crate) fn resolve_claim(&self, owner: usize, index: usize) -> Result<ResolvedClaim<'a>> {
        let root = self.claim_name(owner, index)?;
        let mut reusable = true;
        let mut order = Vec::new();
        let mut visited = HashSet::new();
        let mut active = HashSet::new();
        let mut path = Vec::<String>::new();
        let mut owners = HashMap::new();
        let mut folds = BTreeMap::new();
        let mut fold_names = HashMap::new();
        let mut stack = vec![(owner, index, None)];
        while let Some((m, id, finished)) = stack.pop() {
            let name = self.claim_name(m, id)?;
            if let Some(claim) = finished {
                active.remove(&(m, id));
                path.pop();
                visited.insert((m, id));
                order.push((name, claim));
                continue;
            }
            if visited.contains(&(m, id)) {
                continue;
            }
            ensure!(active.insert((m, id)), "cyclic proof dependency {name}");
            ensure!(
                owners.insert(name.clone(), (m, id)).is_none(),
                "ambiguous proof declaration {name}"
            );
            let decl = &self.modules[m].file.proofs[id];
            // A query needs the actual events from the selected script.
            // A dependent may also see a temporary replacement in that script.
            #[cfg(feature = "query")]
            if self.goal_query(m).is_some_and(|q| q.watches(decl)) {
                reusable = false;
            }
            let mut claim = match &decl.proof {
                ProofSource::Claim(c) => c.clone(),
                ProofSource::Equation(eq) => Claim::from_equation(eq)?,
                _ => bail!("unsupported proof dependency {name}"),
            };
            // The chosen proof library is external to the source claim.
            if claim.terms().any(|p| p.uses_real_library()) {
                reusable = false;
            }
            path.push(name);
            if matches!(claim.evidence, ClaimEvidence::Axiom) {
                let (full, source) = self.axiom_origin(m, claim.name)?;
                if !self.proof_config.source_matches(&full, source) {
                    let mut error =
                        anyhow::anyhow!("unauthorized custom axiom {full} from {source}");
                    for caller in path.iter().rev() {
                        error = airr_proof_ir::AxiomReport::via(caller, error);
                    }
                    return Err(error);
                }
            }
            let pos = decl.pos;
            let source = &self.modules[m].source;
            let diagnostic = |e: Diagnostic| anyhow::anyhow!("{}", e.at(source));
            let mut deps = vec![];
            let uses_nat = claim.terms().any(|token| {
                matches!(
                    token.text.as_str(),
                    "Nat"
                        | "+"
                        | "*"
                        | "<"
                        | "<="
                        | "Nat::Zero"
                        | "Nat::Succ"
                        | "Nat::zero"
                        | "Nat::succ"
                ) || token
                    .text
                    .as_bytes()
                    .first()
                    .is_some_and(u8::is_ascii_digit)
            });
            if uses_nat {
                ensure!(
                    !self.nat_shadowed(m, pos).map_err(diagnostic)?,
                    "claim requires the standard Nat family"
                );
            }
            let parameters = claim
                .binders
                .iter()
                .map(|(name, _)| *name)
                .collect::<HashSet<_>>();
            let mut resolve = |body: &mut [airr_proof_ir::ProofPath],
                               extra: &HashSet<String>,
                               formula: bool|
             -> Result<()> {
                // Track closures and quantifiers in the flat prefix stream.
                // A binder is visible only while its body is open.
                let mut pending = 0usize;
                let mut closures = Vec::<(usize, String)>::new();
                let mut body = body.iter_mut().peekable();
                while let Some(part) = body.next() {
                    while closures.last().is_some_and(|(end, _)| *end == pending) {
                        closures.pop();
                    }
                    let end = pending.saturating_sub(1);
                    pending = end + part.arity;
                    if part.is_quantifier() {
                        let name = &body.peek().context("missing quantifier binder")?.text;
                        closures.push((end, name.clone()));
                        continue;
                    }
                    if let Some(name) = part.closure_parameter() {
                        closures.push((end, name.to_owned()));
                        continue;
                    }
                    if matches!(
                        part.text.as_str(),
                        "Eq::refl" | "+" | "*" | "-" | "/" | "#neg" | ".symm"
                    ) || part.is_logic_rule()
                        || part.is_formula()
                        || part.is_domain_marker()
                        || (part.arity == 0 && matches!(part.text.as_str(), "Nat" | "Int" | "Real"))
                        || part.text.starts_with("Nat::")
                        || part.text.as_bytes().first().is_some_and(u8::is_ascii_digit)
                        || part.is_pair_term()
                        || matches!(part.text.as_str(), "Function::id" | "Set::univ")
                        || claim.generics.contains(&part.text.as_str())
                        || parameters.contains(part.text.as_str())
                        || extra.contains(&part.text)
                        || closures.iter().any(|(_, name)| *name == part.text)
                    {
                        continue;
                    }
                    if formula && (part.arity != 1 || part.is_set_operation()) {
                        continue;
                    }
                    let item = self
                        .resolve_item(m, &part.text, decl.positions[part.token], None)
                        .map_err(diagnostic)?;
                    if let Some(Item::Function(owner, slot)) = item {
                        let key = (owner, slot);
                        if !fold_names.contains_key(&key)
                            && let Some(rec) = crate::check::inductive::recursion(
                                self,
                                FunctionId::Free(owner, slot),
                            )
                        {
                            let path = self
                                .proof_name(owner, self.modules[owner].file.functions[slot].name);
                            ensure!(
                                folds.insert(path.clone(), rec.fold).is_none(),
                                "ambiguous logical definition {path}"
                            );
                            fold_names.insert(key, path);
                        }
                        if let Some(path) = fold_names.get(&key) {
                            ensure!(
                                part.arity == 1,
                                "expected one Nat argument to {}",
                                part.text
                            );
                            ensure!(
                                !self.nat_shadowed(m, pos).map_err(diagnostic)?,
                                "claim requires the standard Nat family"
                            );
                            part.bind_nat_fold(path);
                            continue;
                        }
                    }
                    if formula {
                        continue;
                    }
                    let Some(Item::Proof(target, i)) = item else {
                        if part.is_set_operation() && part.arity > 0 {
                            continue;
                        }
                        bail!("expected a proof declaration, got {}", part.text)
                    };
                    part.text = self.claim_name(target, i)?;
                    deps.push((target, i, None));
                }
                Ok(())
            };
            let empty = HashSet::new();
            for (_, ty) in &mut claim.binders {
                resolve(ty, &empty, true)?;
            }
            resolve(&mut claim.conclusion, &empty, true)?;
            let existential = claim.is_existential();
            let mut strategy_deps = Vec::new();
            // Resolve literal ctx.lemma references in the defining module.
            // A caller cannot replace a lemma by shadowing an import.
            let mut bind_lemmas =
                |owner: usize, f: &parser::Function<'_>, uses: ContextUses| -> Result<Vec<_>> {
                    let mut lemmas = vec![];
                    for (key, pos) in uses.lemmas {
                        let Some(Item::Proof(m, i)) =
                            self.resolve_item(owner, &key, pos, None).map_err(|e| {
                                anyhow::anyhow!("{}", e.at(&self.modules[owner].source))
                            })?
                        else {
                            bail!("expected a proof declaration in {}: {key}", f.name)
                        };
                        strategy_deps.push((m, i, None));
                        lemmas.push((key, self.claim_name(m, i)?));
                    }
                    Ok(lemmas)
                };
            match &mut claim.evidence {
                ClaimEvidence::Term(body) => resolve(body, &empty, false)?,
                ClaimEvidence::Strategy(name) => {
                    // The parser collapses a lone f() to a whole-term strategy.
                    // A writable tactic still needs the refiner to open subgoals.
                    if let Some(Item::Function(owner, slot)) = self
                        .resolve_item(m, name, decl.evidence, None)
                        .map_err(diagnostic)?
                        && let function = &self.modules[owner].file.functions[slot]
                        && self
                            .is_context_strategy(owner, function)
                            .map_err(diagnostic)?
                        && let uses = ContextUses::of(function)
                        && (existential || uses.needs_steps())
                    {
                        let lemmas = bind_lemmas(owner, function, uses)?;
                        ensure!(
                            function.takes_proof_list() || function.parameters.len() == 1,
                            "expected {} proof arguments to {name}",
                            function.parameters.len() - 1
                        );
                        let token = decl
                            .positions
                            .iter()
                            .position(|p| *p == decl.evidence)
                            .context("missing strategy position")?;
                        claim.evidence = ClaimEvidence::Steps(vec![vec![ProofCall {
                            action: airr_proof_ir::ProofPath {
                                text: name.clone(),
                                arity: 0,
                                token,
                            },
                            arguments: vec![],
                            kind: StepKind::Context {
                                optional: false,
                                lemmas,
                            },
                        }]]);
                        reusable = false;
                    }
                }
                ClaimEvidence::Steps(branches) => {
                    for branch in branches {
                        resolve_steps(branch, &mut HashSet::new(), &mut |call, extra| {
                            let action = &call.action;
                            if !matches!(call.kind, StepKind::Let(..)) {
                                let item = self
                                    .resolve_item(
                                        m,
                                        &action.text,
                                        decl.positions[action.token],
                                        None,
                                    )
                                    .map_err(diagnostic)?;
                                let strategy = if let Some(Item::Function(owner, slot)) = item {
                                    let function = &self.modules[owner].file.functions[slot];
                                    let writable = self
                                        .is_context_strategy(owner, function)
                                        .map_err(diagnostic)?;
                                    if writable {
                                        ensure!(
                                            function.takes_proof_list()
                                                || action.arity + 1 == function.parameters.len(),
                                            "expected {} proof arguments to {}",
                                            function.parameters.len() - 1,
                                            action.text
                                        );
                                        call.kind = StepKind::Context {
                                            optional: matches!(call.kind, StepKind::Try),
                                            lemmas: bind_lemmas(
                                                owner,
                                                function,
                                                ContextUses::of(function),
                                            )?,
                                        };
                                    }
                                    !matches!(
                                        action.text.as_str(),
                                        "apply"
                                            | "exact"
                                            | "intro"
                                            | "rw"
                                            | "simp"
                                            | "simp_only"
                                            | "cases"
                                            | "induction"
                                    ) && (writable
                                        || (action.arity == 0
                                            && self
                                                .is_goal_strategy(owner, function)
                                                .map_err(diagnostic)?))
                                } else {
                                    false
                                };
                                ensure!(
                                    !claim.binders.iter().any(|(n, _)| *n == action.text)
                                        && !extra.contains(&action.text)
                                        && (item.is_none() || strategy),
                                    "expected a proof step, got {}",
                                    action.text
                                );
                                if matches!(call.kind, StepKind::Call)
                                    && let Some(Item::Function(owner, slot)) = item
                                    && self.is_standard(owner)
                                    && self.modules[owner].file.functions[slot].name == "rfl"
                                {
                                    call.kind = StepKind::Refl;
                                } else if strategy {
                                    // The resolved proof alone does not capture the
                                    // code or other inputs of an AirR strategy.
                                    reusable = false;
                                }
                            }
                            if let StepKind::Let(_, ty) = &mut call.kind {
                                resolve(ty, extra, true)?;
                            }
                            resolve(&mut call.arguments, extra, false)
                        })?;
                    }
                }
                _ => (),
            }
            stack.push((m, id, Some(claim)));
            stack.extend(strategy_deps);
            stack.extend(deps);
        }
        Ok(ResolvedClaim {
            root,
            order,
            folds,
            owners,
            reusable,
        })
    }

    pub(crate) fn build_claim(&self, claim: &ResolvedClaim<'_>) -> Result<Pending> {
        let owners = &claim.owners;
        let selected = self.cfg.proof_request.as_ref().and_then(|request| {
            let path = self.proof_name(0, &request.name);
            let &(0, index) = owners.get(&path)? else {
                return None;
            };
            Some((path, request, &self.modules[0].file.proofs[index]))
        });
        let supply = |goals: &[airr_proof_ir::LeanGoal]| {
            let (path, request, decl) = selected.as_ref().context("missing proof selection")?;
            crate::lean::evidence::supply(
                request,
                path,
                decl,
                goals,
                &self.proof_libraries.assistance,
            )
        };
        let assist = selected
            .as_ref()
            .map(|(path, _, _)| airr_proof_ir::LeanAssist {
                declaration: path,
                supply: &supply,
            });
        let real = claim.order.iter().any(|(_, c)| c.terms().any(|p| p.uses_real_library()));
        Pending::with_definitions(
            &claim.order,
            &claim.folds,
            real.then(|| self.real_library()).transpose()?,
            self.proof_options(),
            assist,
            |path, action, snapshot| {
                let &(owner, id) = owners.get(path).context("unknown tactic scope")?;
                let decl = &self.modules[owner].file.proofs[id];
                let goal = snapshot.into_goal_with_policy(path, self.proof_options())?;
                self.select_hypothesis(owner, goal, &action.text, decl.positions[action.token])
            },
            |path, call, context| {
                let &(owner, id) = owners.get(path).context("unknown tactic scope")?;
                let decl = &self.modules[owner].file.proofs[id];
                self.execute_context_step(owner, call, decl.positions[call.action.token], context)
            },
            |_path, _action, _state| {
                #[cfg(feature = "query")]
                if _path == claim.root
                    && let Some(&(owner, index)) = owners.get(_path)
                    && let Some(query) = self.goal_query(owner)
                {
                    let decl = &self.modules[owner].file.proofs[index];
                    query.event(decl, _action, _state);
                }
            },
        )
    }

    pub(crate) fn solve_source_claim(
        &self,
        claim: &ResolvedClaim<'_>,
        options: airr_proof_ir::ProofOptions,
    ) -> Result<airr_proof_ir::Solution> {
        let build = || self.build_claim(claim);
        let Some(inputs) = self.workspace else {
            return build()?.solve_claim(&claim.root, options);
        };
        let key = || {
            if !claim.reusable || self.cfg.proof_request.is_some() {
                return None;
            }
            // Same binary and pinned Init for the life of this cache. Include
            // the actual module identities and resolved declarations in order,
            // never file times, diagnostic positions or request-local indices.
            let origins = claim
                .order
                .iter()
                .map(|(name, _)| &self.modules[claim.owners[name].0].identity)
                .collect::<Vec<_>>();
            serde_json::to_vec(&(
                &claim.root,
                origins,
                &claim.order,
                &claim.folds,
                &self.proof_policy,
                self.proof_budget,
            ))
            .ok()
        };
        inputs.cache.solve_claim(&claim.root, options, key, build)
    }

    pub(crate) fn source_application(
        &self,
        owner: usize,
        index: usize,
    ) -> Result<bool, Diagnostic> {
        let d = &self.modules[owner].file.proofs[index];
        let ProofSource::Equation(eq) = &d.proof else {
            return Ok(false);
        };
        if let EquationEvidence::Strategy(name) = &eq.evidence
            && let Some(Item::Function(m, i)) = self.resolve_item(owner, name, d.evidence, None)?
        {
            let f = &self.modules[m].file.functions[i];
            return Ok(self.is_context_strategy(m, f)? && ContextUses::of(f).needs_steps());
        }
        let EquationEvidence::Apply(parts) = &eq.evidence else {
            return Ok(false);
        };
        let head = &parts[0];
        Ok(matches!(
            self.resolve_item(owner, &head.text, d.positions[head.token], None)?,
            Some(Item::Proof(..))
        ))
    }
}
