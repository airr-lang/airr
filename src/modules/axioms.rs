//! Source identity and name resolution for proof-only declarations.
use super::*;
use airr_proof_ir::{
    Claim, ClaimEvidence, EquationEvidence, ListIndexKind, Pending, ProofCall, ProofPath, ProofSource,
    StepKind,
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;

mod search;

pub(crate) struct ResolvedClaim<'a> {
    pub root: String,
    // A lifted root has a call site, but no public or file-level declaration.
    local: Option<(usize, Position)>,
    order: Vec<(String, Claim<'a>)>,
    owners: HashMap<String, (usize, usize)>,
    folds: BTreeMap<String, airr_proof_ir::NatDefinition>,
    #[cfg(feature = "compiler")]
    definitions: BTreeMap<String, usize>,
    #[cfg_attr(not(feature = "compiler"), expect(dead_code, reason = "only workspace caching reads this flag"))]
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
    mut initial: Option<&[ProofPath]>,
    resolve: &mut impl FnMut(&mut ProofCall, &HashSet<String>, Option<&[ProofPath]>) -> Result<()>,
) -> Result<()> {
    for call in &mut *calls {
        if matches!(call.kind, StepKind::Inspect) {
            continue;
        }
        // A local proof has its own initial goal and leaves the outer goal intact.
        let expected = if matches!(call.kind, StepKind::Let(..) | StepKind::LetBy { .. }) {
            None
        } else {
            initial.take()
        };
        resolve(call, locals, expected)?;
        match &mut call.kind {
            StepKind::Intro(names) => locals.extend(names.iter().map(|(name, _)| name.clone())),
            StepKind::Let(name, _) => {
                locals.insert(name.clone());
            }
            StepKind::LetBy {
                name, ty, steps, ..
            } => {
                resolve_steps(steps, locals, Some(ty), resolve)?;
                locals.insert(name.clone());
            }
            StepKind::Split(split) => {
                for branch in &mut split.branches {
                    locals.extend(branch.params.iter().cloned());
                    resolve_steps(&mut branch.steps, locals, None, resolve)?;
                    for name in &branch.params {
                        locals.remove(name);
                    }
                }
            }
            _ => (),
        }
    }
    for call in calls {
        match &call.kind {
            StepKind::Intro(names) => {
                for (name, _) in names {
                    locals.remove(name);
                }
            }
            StepKind::Let(name, _) | StepKind::LetBy { name, .. } => {
                locals.remove(name);
            }
            _ => (),
        }
    }
    Ok(())
}

#[cfg(feature = "compiler")]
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

// A standalone strategy normally gets a single goal. Some operations
// need the full telescope and the step refiner.
#[derive(Default)]
struct ContextUses {
    search: bool,
    lemmas: Vec<(String, Position, bool)>,
    callbacks: Vec<(String, Position)>,
    refinement: bool,
    polynomial: bool,
}

impl ContextUses {
    fn of(f: &parser::Function<'_>) -> Self {
        let mut uses = Self::default();
        uses.visit(f.parameters[0].name, &f.body);
        uses
    }

    fn needs_steps(&self) -> bool {
        self.refinement || !self.lemmas.is_empty()
    }

    fn visit(&mut self, receiver: &str, body: &[parser::Statement<'_>]) {
        for stmt in body {
            self.visit_expression(receiver, &stmt.expression);
        }
    }

    fn visit_expression(&mut self, receiver: &str, nodes: &[(parser::Expr<'_>, Position)]) {
        use parser::Expr;
        for (i, (node, _)) in nodes.iter().enumerate() {
            match node {
                // A helper taking the context can itself query the
                // telescope. Literal lemma names stay lexically scoped.
                Expr::Name(name) if name == receiver => self.refinement = true,
                Expr::Callee {
                    name,
                    dotted: false,
                } if matches!(nodes.get(i + 1), Some((Expr::Name(n), _)) if n == receiver) => {
                    self.callbacks.push((name.to_string(), nodes[i].1));
                }
                Expr::Callee { name, dotted: true } => {
                    let Some((base, method)) = name.rsplit_once("::") else {
                        continue;
                    };
                    if base != receiver {
                        continue;
                    }
                    match method {
                        "rule_penalties" => {
                            self.search = true;
                            self.refinement = true;
                        }
                        "focus"
                        | "focus_and_done"
                        | "intros_and_done"
                        | "search_tree"
                        | "all_goals"
                        | "or_else"
                        | "lift_meta_tactic"
                        | "without_modifying_state" => {
                            self.refinement = true;
                            let mut args = &nodes[i + 1..];
                            for _ in 0..if method == "or_else" { 2 } else { 1 } {
                                let [
                                    (Expr::Name(name) | Expr::DottedName { name, .. }, pos),
                                    (Expr::ArgumentValue(1), _),
                                    rest @ ..,
                                ] = args
                                else {
                                    break;
                                };
                                self.callbacks.push((name.clone(), *pos));
                                args = rest;
                            }
                        }
                        "lemma" | "mk_const" => {
                            if let [(Expr::Text(name), pos), (Expr::ArgumentValue(1), _), ..] =
                                &nodes[i + 1..]
                            {
                                self.lemmas.push((name.clone(), *pos, method == "mk_const"));
                            }
                        }
                        "nat_combination"
                        | "nat_scaled_combination"
                        | "nat_lp_combination"
                        | "nat_sos"
                        | "integer_elimination"
                        | "nat_polynomial_elimination"
                        | "normalize_nat" => {
                            self.refinement = true;
                            self.polynomial = true;
                        }
                        "nat_linear_rows"
                        | "same_goals"
                        | "index_rules"
                        | "search_node"
                        | "resume_node"
                        | "simp_rule"
                        | "is_simp_rule"
                        | "same_rule"
                        | "same_term"
                        | "try_solvers"
                        | "has_mvars"
                        | "apply_inferred"
                        | "get_local_decls"
                        | "get_local_instances"
                        | "infer_type"
                        | "as_app"
                        | "const_name"
                        | "mk_nat"
                        | "mk_app"
                        | "forall_domain"
                        | "exists_domain"
                        | "instantiate_forall"
                        | "instantiate_exists"
                        | "mk_forall"
                        | "mk_lambda"
                        | "instantiate_mvars" => self.refinement = true,
                        _ => (),
                    }
                }
                Expr::Logical { rhs, .. } => self.visit_expression(receiver, &rhs.expression),
                Expr::If { yes, no } => {
                    self.visit(receiver, yes);
                    if let Some(no) = no {
                        self.visit(receiver, no)
                    }
                }
                Expr::While { condition, body } => {
                    self.visit_expression(receiver, condition);
                    self.visit(receiver, body);
                }
                Expr::For { body, .. } | Expr::ConstFor { body, .. } => self.visit(receiver, body),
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

impl<'a> Project<'a> {
    // Resolve literal ctx.lemma references in the defining module for both
    // named theorems and anonymous arithmetic claims in executable functions.
    fn context_step(
        &self,
        (owner, f): (usize, &parser::Function<'_>),
        uses: ContextUses,
        search: Option<Box<airr_proof_ir::SearchOptions>>,
        optional: bool,
        instances: Vec<usize>,
    ) -> Result<(StepKind, Vec<(usize, usize)>)> {
        let mut deps = vec![];
        let mut lemmas = vec![];
        let mut polynomial = false;
        let mut seen = HashSet::new();
        let mut pending = vec![(owner, f.name, uses)];
        if let Some(options) = &search {
            for &(m, i) in &options.solvers {
                let solver = &self.modules[m].file.functions[i];
                pending.push((m, solver.name, ContextUses::of(solver)));
            }
        }
        while let Some((owner, function, uses)) = pending.pop() {
            polynomial |= uses.polynomial;
            for (name, pos) in uses.callbacks {
                let Some(Item::Function(m, i)) = self
                    .resolve_item(owner, &name, pos, None)
                    .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[owner].source)))?
                else {
                    continue;
                };
                let callback = &self.modules[m].file.functions[i];
                if seen.insert((m, i))
                    && (self
                        .is_context_helper(m, callback)
                        .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[m].source)))?
                        || self
                            .is_meta_tactic(m, callback)
                            .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[m].source)))?)
                {
                    pending.push((m, callback.name, ContextUses::of(callback)));
                }
            }
            for (key, pos, constant) in uses.lemmas {
                if (constant && ProofPath::is_builtin_constant(&key))
                    || ProofPath::is_logic_lemma(&key)
                {
                    lemmas.push((self.modules[owner].identity.clone(), key.clone(), key));
                    continue;
                }
                let Some(Item::Proof(m, i)) = self
                    .resolve_item(owner, &key, pos, None)
                    .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[owner].source)))?
                else {
                    bail!("expected a proof declaration in {function}: {key}")
                };
                deps.push((m, i));
                lemmas.push((
                    self.modules[owner].identity.clone(),
                    key,
                    self.claim_name(m, i)?,
                ));
            }
        }
        let step = StepKind::Context {
            optional,
            search,
            lemmas,
            instances,
            polynomial,
        };
        Ok((step, deps))
    }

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

    pub(super) fn claim_name(&self, owner: usize, id: usize) -> Result<String> {
        let decl = &self.modules[owner].file.proofs[id];
        if let ProofSource::Claim(c) = &decl.proof
            && matches!(c.evidence, ClaimEvidence::Axiom)
        {
            return Ok(self.axiom_origin(owner, c.name)?.0);
        }
        Ok(self.proof_name(owner, decl.proof.name()))
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn claim_environment(
        &self,
        owner: usize,
        index: usize,
    ) -> Result<(Pending, String)> {
        let claim = self.resolve_claim(owner, index)?;
        Ok((self.build_claim(&claim)?, claim.root))
    }

    pub(crate) fn resolve_claim(&self, owner: usize, index: usize) -> Result<ResolvedClaim<'a>> {
        let name = self.claim_name(owner, index)?;
        self.resolve_declarations(&name, Some((owner, index)), &[(owner, index)])
    }

    /// A closed arithmetic telescope has no user names except the tactic.
    /// Resolve its dependencies in the same scope as a named proof fn.
    pub(crate) fn solve_local_arithmetic(
        &self,
        owner: usize,
        at: Position,
        mut local: Claim<'a>,
    ) -> Result<airr_proof_ir::Solution> {
        let ClaimEvidence::Strategy(tactic) = &local.evidence else {
            bail!("expected a local arithmetic strategy")
        };
        let diagnostic = |e: Diagnostic| anyhow::anyhow!("{}", e.at(&self.modules[owner].source));
        let Some(Item::Function(m, i)) = self
            .resolve_item(owner, tactic, at, None)
            .map_err(diagnostic)?
        else {
            bail!("unknown proof strategy {tactic}. Import use airr_math::tactic::{tactic}")
        };
        let f = &self.modules[m].file.functions[i];
        ensure!(
            self.is_context_strategy(m, f).map_err(diagnostic)? && f.parameters.len() == 1,
            "expected a ProofContext strategy, use airr_math::tactic::{tactic}"
        );
        ensure!(
            !self.nat_shadowed(owner, at).map_err(diagnostic)?,
            "claim requires the standard Nat family"
        );
        let (kind, deps) = self.context_step((m, f), ContextUses::of(f), None, false, vec![])?;
        #[cfg(feature = "compiler")]
        if self.cfg.preview.active && owner == 0 {
            for &(target, dep) in &deps {
                if target == 0 {
                    self.cfg
                        .preview
                        .record(at, self.modules[0].file.proofs[dep].proof.name());
                }
            }
        }
        let call = ProofCall {
            action: ProofPath {
                text: tactic.to_owned(),
                arity: 0,
                token: 0,
            },
            arguments: vec![],
            kind,
        };
        local.evidence = ClaimEvidence::Steps(vec![vec![call]]);
        let root = self.proof_name(owner, local.name);
        let mut claim = self.resolve_declarations(&root, None, &deps)?;
        ensure!(
            !claim.owners.contains_key(&root),
            "conflicting local theorem name"
        );
        claim.local = Some((owner, at));
        claim.order.push((root.clone(), local));
        let solved = self
            .build_claim(&claim)?
            .solve_claim(&root, self.proof_options())?;
        self.report_axioms(solved.axiom_report());
        Ok(solved)
    }

    fn resolve_declarations(
        &self,
        root: &str,
        source: Option<(usize, usize)>,
        entries: &[(usize, usize)],
    ) -> Result<ResolvedClaim<'a>> {
        // A tactic can change both operands and even the comparison type.
        // Discover the type at the actual application site before closing
        // dependencies and computing the cache key for the checked proof.
        let mut domains = HashMap::new();
        loop {
            let claim = self.resolve_with_domains(root, source, entries, &domains)?;
            if !claim.order.iter().any(|(_, c)| {
                c.terms().any(ProofPath::is_instance_request)
            }) {
                return Ok(claim);
            }
            let Err(error) = self.build_claim_inner(&claim, true) else {
                return Ok(claim);
            };
            let Some(request) = error.downcast_ref::<airr_proof_ir::ComparisonRequest>() else {
                // Replay genuine failures with the normal diagnostics and editor events.
                return Ok(claim);
            };
            let step = error.downcast_ref::<airr_proof_ir::ProofStepLocation>()
                .context("missing comparison application location")?;
            let &(m, id) = claim.owners.get(&step.declaration).context("unknown comparison scope")?;
            let key = (m, id, request.token);
            ensure!(
                domains.insert(key, request.domain.clone()).is_none(),
                "comparison inference made no progress"
            );
        }
    }

    fn resolve_with_domains(
        &self,
        root: &str,
        source: Option<(usize, usize)>,
        entries: &[(usize, usize)],
        domains: &HashMap<(usize, usize, usize), Vec<ProofPath>>,
    ) -> Result<ResolvedClaim<'a>> {
        let mut reusable = true;
        let mut order = Vec::new();
        let mut visited = HashSet::new();
        let mut active = HashSet::new();
        let mut path = Vec::<String>::new();
        let mut owners = HashMap::new();
        let mut folds = BTreeMap::new();
        #[cfg(feature = "compiler")]
        let mut definitions = BTreeMap::new();
        let mut fold_names = HashMap::new();
        let mut stack: Vec<_> = entries.iter().map(|&(m, id)| (m, id, None)).collect();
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
                ProofSource::Local(proof) => proof.as_claim(
                    decl.positions
                        .iter()
                        .position(|p| *p == decl.evidence)
                        .context("missing local proof position")?,
                ),
                _ => bail!("unsupported proof dependency {name}"),
            };
            let instances = self.local_instances(m, &mut claim, &decl.positions)?;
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
            let diagnostic = |e: Diagnostic| anyhow::anyhow!("{}", e.at(&self.modules[m].source));
            let mut deps = vec![];
            let mut families = claim
                .terms()
                .filter_map(ProofPath::standard_range_family)
                .collect::<std::collections::BTreeSet<_>>();
            for (marker, family) in [
                (ProofPath::ARRAY, "Array"),
                (ProofPath::VECTOR, "Vector"),
                (ProofPath::QUEUE, "Queue"),
                (ProofPath::CURSOR, "Cursor"),
                (ProofPath::SUM, "Sum"),
                (ProofPath::EXCEPT, "Except"),
                (ProofPath::HASH_MAP, "HashMap"),
                (ProofPath::HASH_SET, "HashSet"),
            ] {
                if claim.terms().any(|p| {
                    p.text == marker
                        || (p.text.split_once("::").is_some_and(|(n, _)| n == family)
                            && p.is_logic_rule())
                }) {
                    families.insert(family);
                }
            }
            for family in families {
                ensure!(
                    !claim.generics.contains(&family)
                        && matches!(
                            self.resolve_item(m, family, pos, None)
                                .map_err(diagnostic)?,
                            None | Some(Item::Module(_))
                        ),
                    "claim requires the standard {family} family"
                );
            }
            if claim.terms().any(|p| p.text == "UInt64" || p.text.starts_with("UInt64::")) {
                ensure!(
                    !claim.generics.contains(&"UInt64")
                        && self.resolve_item(m, "UInt64", pos, None).map_err(diagnostic)?.is_none(),
                    "claim requires the standard UInt64 family"
                );
            }
            let uses_nat = claim.terms().any(|token| match token.text.as_str() {
                "Nat" | "<" | "<=" | "Nat::beq" | "Nat::Zero" | "Nat::Succ" | "Nat::zero" | "Nat::succ" => true,
                op @ ("+" | "-" | "*" | "0" | "1") => !claim.operators.contains_key(op),
                name => name.as_bytes().first().is_some_and(u8::is_ascii_digit),
            });
            let literals = ["0", "1"];
            if (uses_nat || literals.iter().any(|s| claim.operators.contains_key(s)))
                && self.nat_shadowed(m, pos).map_err(diagnostic)?
            {
                if uses_nat
                    && let Some(import) = self.modules[m].file.imports.iter().find(|i| i.alias == "Nat")
                    && matches!(self.resolve_item(m, "Nat", pos, None), Ok(Some(Item::Module(_))))
                {
                    bail!(
                        "claim requires the standard Nat family. Import the module as `use {} as N` to avoid shadowing Nat",
                        import.path.join("::")
                    );
                }
                ensure!(!uses_nat, "claim requires the standard Nat family");
                // Only elaboration can tell whether a literal stands for a
                // local constant or needs the built-in Nat interpretation.
                for symbol in literals {
                    if let Some(op) = claim.operators.get_mut(symbol) {
                        op.nat_shadowed = true;
                    }
                }
            }
            let parameters = claim
                .binders
                .iter()
                .map(|(name, _)| *name)
                .collect::<HashSet<_>>();
            let mut relations = Vec::new();
            let mut functions = BTreeMap::new();
            let mut resolve = |terms: &mut Vec<ProofPath>,
                               extra: &HashSet<String>,
                               action: Option<&str>,
                               goal: Option<&[ProofPath]>|
             -> Result<()> {
                let formula = action.is_none();
                instances.expand_operations(terms)?;
                if !formula {
                    instances.expand(self, terms)?;
                }
                // Track closures and quantifiers in the flat prefix stream.
                // A binder is visible only while its body is open.
                let mut pending = 0usize;
                let mut closures = Vec::<(usize, String)>::new();
                let mut insertions = vec![];
                let len = terms.len();
                // In the prefix stream every argument edge removes one
                // root. apply(f, x, y) supplies two extra roots to f.
                let extra_args = if action == Some("apply") {
                    len.saturating_sub(1 + terms.iter().map(|p| p.arity).sum::<usize>())
                } else {
                    0
                };
                let mut body = terms.as_mut_slice();
                while let Some((part, rest)) = body.split_first_mut() {
                    body = rest;
                    while closures.last().is_some_and(|(end, _)| *end == pending) {
                        closures.pop();
                    }
                    let end = pending.saturating_sub(1);
                    pending = end + part.arity;
                    if part.is_quantifier() {
                        let name = &body.first().context("missing quantifier binder")?.text;
                        closures.push((end, name.clone()));
                        continue;
                    }
                    if let Some(name) = part.closure_parameter() {
                        closures.push((end, name.to_owned()));
                        continue;
                    }
                    if let Some((count, args)) =
                        instances.table_arguments(self, m, pos, part, body, |name| {
                            extra.contains(name) || closures.iter().any(|(_, n)| n == name)
                        })?
                    {
                        part.arity += count;
                        insertions.push((body.len(), args));
                        continue;
                    }
                    if matches!(
                        part.text.as_str(),
                        "Eq::refl"
                            | "+"
                            | "*"
                            | "-"
                            | "/"
                            | "%"
                            | "#neg"
                            | ".symm"
                            | "⊔"
                            | "⊓"
                            | "⊤"
                            | "⊥"
                    ) || part.is_logic_rule()
                        || part.argument_name().is_some()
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
                    // The explicit standard path remains available inside
                    // modules declaring traits such as Mul or MulOneClass.
                    if (part.text.starts_with("std::proof::") && part.native_projection().is_some())
                        || (part.imported_class().is_some_and(|p| p.starts_with("std::proof::"))
                            && part.bind_native_class())
                    {
                        continue;
                    }
                    let namespace = part
                        .text
                        .rsplit_once("::")
                        .filter(|_| part.arity > 0 || part.native_projection().is_some())
                        .map(|(prefix, _)| {
                            self.resolve_item(m, prefix, decl.positions[part.token], None)
                        });
                    // A local trait or an imported module has priority over
                    // built-in projections and native set arguments.
                    if matches!(namespace, Some(Ok(None)))
                        && (part.native_projection().is_some()
                            || part.text.starts_with("Set::") && part.is_set_operation())
                    {
                        continue;
                    }
                    if let Some(Ok(Some(Item::Trait(class)))) = namespace
                        && part.arity > 0
                        && let Some(field) = instances.instance_call(
                            self, m, class, part, body,
                            |name| extra.contains(name) || closures.iter().any(|(_, n)| n == name),
                        )?
                    {
                        let (op, inputs) = field.term.split_first().context("missing comparison field")?;
                        deps.extend(field.evidence.into_iter().map(|(m, id)| (m, id, None)));
                        part.text.clone_from(&op.text);
                        part.arity += op.arity;
                        if !inputs.is_empty() {
                            insertions.push((body.len(), inputs.to_vec()));
                        }
                        continue;
                    }
                    // Closed proofs can bound a dependent read. Keep other
                    // bare formula names for the proposition elaborator,
                    // except for definitions resolved from proof packages.
                    let item = self.resolve_item(
                        m,
                        part.imported_class().unwrap_or(&part.text),
                        decl.positions[part.token],
                        None,
                    );
                    if matches!(item, Ok(None)) && part.bind_native_class() {
                        continue;
                    }
                    if matches!(item, Ok(None))
                        && matches!(part.text.as_str(), "pow" | "smul")
                        && part.arity == 2
                    {
                        part.text.insert(0, '#');
                        continue;
                    }
                    if !formula && matches!(item, Ok(None)) && part.bind_order_law() {
                        continue;
                    }
                    if let Some(class) = part.imported_class() {
                        ensure!(
                            matches!(item, Ok(Some(Item::ProofImport(_)))),
                            "expected an imported instance class, got {class}"
                        );
                    }
                    // A package import such as Function.comp takes precedence
                    // over the unqualified set operation with the same name.
                    if formula && part.is_set_operation() && !matches!(item, Ok(Some(Item::ProofImport(_)))) {
                        continue;
                    }
                    if let Ok(Some(Item::Function(owner, slot))) = &item {
                        use std::collections::btree_map::Entry;
                        let f = &self.modules[*owner].file.functions[*slot];
                        let source = match functions.entry(self.proof_name(*owner, f.name)) {
                            Entry::Occupied(entry) => Some(entry),
                            Entry::Vacant(entry) => crate::check::inductive::source_function(f)
                                .map(|body| entry.insert_entry(body)),
                        };
                        if let Some(source) = source {
                            part.bind_source_function(source.key());
                            continue;
                        }
                    }
                    if formula && part.arity == 0 && !matches!(item, Ok(Some(Item::ProofImport(_)))) {
                        if let Ok(Some(Item::Proof(target, i))) = item {
                            part.text = self.claim_name(target, i)?;
                            deps.push((target, i, None));
                        }
                        continue;
                    }
                    let mut equation = false;
                    let item = item
                        .or_else(|error| {
                            if !formula
                                && let Some(base) = part.text.strip_suffix("::eq_succ")
                                && let Ok(Some(item @ Item::Function(..))) =
                                    self.resolve_item(m, base, decl.positions[part.token], None)
                            {
                                equation = true;
                                return Ok(Some(item));
                            }
                            Err(error)
                        })
                        .map_err(|error| {
                            if let Some(id) = instances.qualifier(&part.text) {
                                anyhow::anyhow!(
                                    "unknown algebraic member {} for {}",
                                    part.text,
                                    self.trait_decl(id).name
                                )
                            } else {
                                diagnostic(error)
                            }
                        })?;
                    #[cfg(feature = "compiler")]
                    if let Some(Item::ProofImport(id)) = item {
                        let (_, file, name) = self.proof_symbol(id)?;
                        ensure!(
                            definitions.insert(name.to_owned(), file).is_none_or(|old| old == file),
                            "ambiguous imported definition {name}"
                        );
                        if part.imported_class().is_some() {
                            part.bind_imported_class(name);
                        } else {
                            part.bind_imported_definition(name);
                        }
                        continue;
                    }
                    if let Some(Item::Predicate(owner, i) | Item::ProofConstructor(owner, i, _)) = item
                        && let predicate = &self.modules[owner].file.predicates[i]
                        && let parser::PredicateFamily::Lists(shape) = &predicate.family
                    {
                        let path = self.proof_name(owner, predicate.name);
                        if let Some(Item::ProofConstructor(_, _, tag)) = item {
                            part.text =
                                format!("#constructor:{path}.{}", shape.constructors[tag].name);
                        } else {
                            let arguments = if shape.relation.is_some() {
                                "arguments"
                            } else if shape.indices.iter().all(|(_, k)| *k == ListIndexKind::List) {
                                "list indices"
                            } else {
                                "indices"
                            };
                            ensure!(
                                part.arity == shape.arity(),
                                "expected {} {arguments} for {}",
                                shape.arity(),
                                part.text
                            );
                            part.text = format!("#relation:{path}");
                        }
                        self.collect_list_predicate(owner, i, &mut relations, &mut vec![])?;
                        continue;
                    }
                    if let Some(Item::Function(owner, slot)) = item {
                        use crate::check::inductive::{binary_definition, recursion};
                        use airr_proof_ir::NatDefinition;
                        let key = (owner, slot);
                        let f = &self.modules[owner].file.functions[slot];
                        if !fold_names.contains_key(&key)
                            && let Some(def) = binary_definition(self, owner, f)
                                .or_else(|| {
                                    recursion(self, FunctionId::Free(owner, slot))
                                        .map(|r| NatDefinition::Fold(r.fold))
                                })
                        {
                            let path = self.proof_name(owner, f.name);
                            ensure!(
                                folds.insert(path.clone(), def).is_none(),
                                "ambiguous logical definition {path}"
                            );
                            fold_names.insert(key, path);
                        }
                        if let Some(path) = fold_names.get(&key) {
                            if equation {
                                ensure!(matches!(folds[path], NatDefinition::Tail(_)),
                                    "eq_succ requires a decreasing Nat definition");
                                part.text = format!("{path}.eq_succ");
                                continue;
                            }
                            let arity = folds[path].arity();
                            ensure!(
                                part.arity == arity,
                                "expected {} to {}",
                                if arity == 1 {
                                    "one Nat argument"
                                } else {
                                    "two Nat arguments"
                                },
                                part.text
                            );
                            ensure!(
                                !self.nat_shadowed(m, pos).map_err(diagnostic)?,
                                "claim requires the standard Nat family"
                            );
                            match &folds[path] {
                                NatDefinition::Fold(_) => part.bind_nat_fold(path),
                                NatDefinition::Tail(_) | NatDefinition::Binary { .. } => {
                                    part.bind_nat_tail(path)
                                }
                            }
                            continue;
                        }
                    }
                    // A dependent argument in a statement may itself be a
                    // theorem application, e.g. a bound for get_elem.
                    let Some(Item::Proof(target, i)) = item else {
                        if formula || (part.is_set_operation() && part.arity > 0) {
                            continue;
                        }
                        bail!("expected a proof declaration, got {}", part.text)
                    };
                    // apply(f, x) supplies x to f just like apply(f(x)).
                    let mut callee = i;
                    let mut evidence = Vec::new();
                    let arity = part.arity + if body.len() + 1 == len { extra_args } else { 0 };
                    let argument = |index| {
                        if index >= arity {
                            return None;
                        }
                        let mut args = &body[..];
                        // A leading type starts an explicit application, so a later
                        // operation must not be mistaken for the base.
                        if index > 0 && instances.explicit_type(args) {
                            return None;
                        }
                        for _ in 0..index {
                            args = &args[ProofPath::term_len(args).ok()?..];
                        }
                        let arg = &args[..ProofPath::term_len(args).ok()?];
                        (!arg.iter().any(|p| extra.contains(&p.text)
                                || closures.iter().any(|(_, name)| *name == p.text))).then_some(arg)
                    };
                    let expected = goal.filter(|_| body.len() + 1 == len);
                    let domain = domains.get(&(m, id, part.token)).map(Vec::as_slice);
                    if let Some(selected) = instances.infer(
                        self, m, (target, i), part, argument, arity, expected, domain,
                    )? {
                        callee = selected.target;
                        evidence = selected.evidence;
                        part.arity += selected.arity;
                        insertions
                            .push((body.len() - usize::from(selected.after_type), selected.args));
                    }
                    part.text = self.claim_name(target, callee)?;
                    deps.push((target, callee, None));
                    for (m, id) in evidence {
                        deps.push((m, id, None));
                    }
                }
                // Insert after resolving the original terms, so generated
                // arguments never change the scope of a source binder.
                for (tail, args) in insertions.into_iter().rev() {
                    terms.splice(len - tail..len - tail, args);
                }
                Ok(())
            };
            let empty = HashSet::new();
            for (_, ty) in &mut claim.binders {
                resolve(ty, &empty, None, None)?;
            }
            resolve(&mut claim.conclusion, &empty, None, None)?;
            let existential = claim.is_existential();
            let mut strategy_deps = Vec::new();
            let mut bind_context = |owner: usize,
                                    f: &parser::Function<'_>,
                                    uses: ContextUses,
                                    search: Option<Box<airr_proof_ir::SearchOptions>>,
                                    optional: bool|
             -> Result<StepKind> {
                let (kind, references) = self.context_step(
                    (owner, f),
                    uses,
                    search,
                    optional,
                    instances.evidence_slots.clone(),
                )?;
                strategy_deps.extend(references.into_iter().map(|(m, id)| (m, id, None)));
                Ok(kind)
            };
            match &mut claim.evidence {
                ClaimEvidence::Term(body) => resolve(body, &empty, Some("exact"), Some(&claim.conclusion))?,
                ClaimEvidence::Strategy(name) => {
                    // The parser collapses a lone f() to a whole-term strategy.
                    // A dependency must produce its proof during refinement.
                    // Only the root can run a strategy after building the environment.
                    let dependency = Some((m, id)) != source;
                    let item = self
                        .resolve_item(m, name, decl.evidence, None)
                        .map_err(diagnostic)?;
                    if dependency
                        && let Some(Item::Function(owner, slot)) = item
                        && self.is_standard(owner)
                        && self.modules[owner].file.functions[slot].name == "rfl"
                        && let [op, args @ ..] = claim.conclusion.as_slice()
                        && op.text == "=="
                    {
                        // The conclusion already has resolved package paths
                        // and instance arguments. Reuse that exact left side
                        // for std::proof::rfl, including dependent equations.
                        let lhs = &args[..ProofPath::term_len(args)?];
                        let mut term = vec![ProofPath {
                            text: "Eq::refl".into(),
                            token: lhs[0].token,
                            arity: 1,
                        }];
                        term.extend_from_slice(lhs);
                        claim.evidence = ClaimEvidence::Term(term);
                    } else if let Some(Item::Function(owner, slot)) = item
                        && let function = &self.modules[owner].file.functions[slot]
                        && self
                            .is_context_strategy(owner, function)
                            .map_err(diagnostic)?
                        && let uses = ContextUses::of(function)
                        && (dependency || existential || uses.needs_steps())
                    {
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
                        let mut call = ProofCall {
                            action: airr_proof_ir::ProofPath {
                                text: name.clone(),
                                arity: 0,
                                token,
                            },
                            arguments: vec![],
                            kind: StepKind::Call,
                        };
                        let options = if uses.search && function.takes_proof_list() {
                            let opts =
                                self.search_options(m, id, &mut call, |n| parameters.contains(n))?;
                            resolve(&mut call.arguments, &empty, Some(name), None)?;
                            Some(opts)
                        } else {
                            None
                        };
                        call.kind = bind_context(owner, function, uses, options, false)?;
                        claim.evidence = ClaimEvidence::Steps(vec![vec![call]]);
                        reusable = false;
                    }
                }
                ClaimEvidence::Steps(branches) => {
                    for branch in branches {
                        // Only the initial goal is known before running tactics.
                        let initial = Some(claim.conclusion.as_slice());
                        let mut locals = HashSet::new();
                        resolve_steps(branch, &mut locals, initial, &mut |call, extra, goal| {
                            // Validate Nat branches before resolving their bodies. A
                            // source predicate may also have a constructor called zero.
                            if let StepKind::Split(split) = &call.kind
                                && claim.binders.iter().any(|(n, ty)| {
                                    *n == split.subject
                                        && matches!(&ty[..], [t] if t.text == "Nat" && t.arity == 0)
                                })
                            {
                                split.nat_branches()?;
                            }
                            let action = call.action.clone();
                            if !matches!(call.kind, StepKind::Let(..) | StepKind::LetBy { .. }) {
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
                                        let uses = ContextUses::of(function);
                                        let options = if uses.search && function.takes_proof_list()
                                        {
                                            Some(self.search_options(m, id, call, |n| {
                                                parameters.contains(n) || extra.contains(n)
                                            })?)
                                        } else {
                                            None
                                        };
                                        ensure!(
                                            !matches!(call.kind, StepKind::Suggest)
                                                || options.is_some(),
                                            "expected a search strategy before '?'"
                                        );
                                        call.kind = bind_context(
                                            owner,
                                            function,
                                            uses,
                                            options,
                                            matches!(call.kind, StepKind::Try),
                                        )?;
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
                                    !matches!(call.kind, StepKind::Suggest),
                                    "expected a search strategy before '?'"
                                );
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
                            if action.text == "simp" && matches!(call.kind, StepKind::Call) {
                                let mut registered = vec![];
                                for (name, direction) in self.step_simp_rules(m, id, call, |n| {
                                    parameters.contains(n) || extra.contains(n)
                                })? {
                                    let mut rule = vec![];
                                    if direction == -3 {
                                        rule.push(ProofPath {
                                            text: ".symm".into(),
                                            token: action.token,
                                            arity: 1,
                                        });
                                    }
                                    rule.push(ProofPath {
                                        text: name,
                                        token: action.token,
                                        arity: 0,
                                    });
                                    resolve(&mut rule, extra, Some("simp"), None)?;
                                    registered.push(rule);
                                }
                                if !registered.is_empty() {
                                    call.kind = StepKind::Simp(registered);
                                }
                            }
                            let expected = if let StepKind::Let(_, ty) | StepKind::LetBy { ty, .. } =
                                &mut call.kind
                            {
                                resolve(ty, extra, None, None)?;
                                Some(ty.as_slice())
                            } else {
                                goal.filter(|_| matches!(call.action.text.as_str(), "exact" | "apply"))
                            };
                            resolve(&mut call.arguments, extra, Some(&call.action.text), expected)
                        })?;
                    }
                }
                _ => (),
            }
            #[cfg(feature = "compiler")]
            if self.cfg.preview.active && m == 0 {
                for &(target, dep, _) in deps.iter().chain(&strategy_deps) {
                    if target == 0 {
                        self.cfg.preview.record(decl.evidence, self.modules[0].file.proofs[dep].proof.name());
                    }
                }
                // Only an actual, resolved dependency may be opened. Keep
                // its full telescope, including all proposition arguments.
                if self.cfg.preview.conditional && Some((m, id)) != source && self.cfg.preview.proof(m, decl) {
                    claim.evidence = ClaimEvidence::Axiom;
                    reusable = false;
                }
            }
            claim.relations = relations;
            claim.functions = functions;
            stack.push((m, id, Some(claim)));
            stack.extend(strategy_deps);
            stack.extend(deps);
        }
        #[cfg(feature = "compiler")]
        if !definitions.is_empty() {
            // The workspace claim key does not include external proof bodies.
            reusable = false;
        }
        Ok(ResolvedClaim {
            root: root.to_owned(),
            local: None,
            order,
            folds,
            #[cfg(feature = "compiler")]
            definitions,
            owners,
            reusable,
        })
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn conditional_hypotheses(&self, claim: &ResolvedClaim<'_>) -> Vec<String> {
        claim.order.iter().filter_map(|(name, c)| {
            let (m, i) = claim.owners[name];
            (name != &claim.root && matches!(c.evidence, ClaimEvidence::Axiom)
                && self.cfg.preview.proof(m, &self.modules[m].file.proofs[i])).then(|| name.clone())
        }).collect()
    }

    pub(crate) fn build_claim(&self, claim: &ResolvedClaim<'_>) -> Result<Pending> {
        self.build_claim_inner(claim, false)
    }

    fn build_claim_inner(&self, claim: &ResolvedClaim<'_>, probe: bool) -> Result<Pending> {
        let owners = &claim.owners;
        #[cfg(feature = "compiler")]
        let selected = self.cfg.proof_request.as_ref().and_then(|request| {
            let path = self.proof_name(0, &request.name);
            let &(0, index) = owners.get(&path)? else {
                return None;
            };
            Some((path, request, &self.modules[0].file.proofs[index]))
        });
        #[cfg(feature = "compiler")]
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
        #[cfg(feature = "compiler")]
        let assist = selected
            .as_ref()
            .map(|(path, _, _)| airr_proof_ir::LeanAssist {
                declaration: path,
                supply: &supply,
            });
        #[cfg(not(feature = "compiler"))]
        let assist = None;
        let assist = if probe { None } else { assist };
        let real = claim.order.iter().any(|(_, c)| c.terms().any(|p| p.uses_real_library()));
        #[cfg(feature = "compiler")]
        let reals = real.then(|| self.real_library()).transpose()?;
        #[cfg(feature = "compiler")]
        let selected;
        #[cfg(feature = "compiler")]
        let imports = if let Some((name, &file)) = claim.definitions.first_key_value() {
            let roots = claim.definitions.keys().cloned().collect::<Vec<_>>();
            if roots.len() == 1 || self.proof_module_loaded_together(file, claim.definitions.values().copied()) {
                Some(self.proof_environment(file, name)?)
            } else {
                selected = self.proof_selection(claim.definitions.values().copied().collect(), &roots)?;
                Some(&selected)
            }
        } else {
            None
        };
        #[cfg(not(feature = "compiler"))]
        let (reals, imports) = {
            ensure!(!real, "Real requires an external Mathlib library");
            (None, None)
        };
        Pending::with_imported_definitions(
            &claim.order,
            &claim.folds,
            reals,
            imports,
            self.proof_options(),
            assist,
            |path, action, snapshot| {
                let &(owner, id) = owners.get(path).context("unknown tactic scope")?;
                let decl = &self.modules[owner].file.proofs[id];
                let goal = snapshot.into_goal_with_policy(path, self.proof_options())?;
                self.select_hypothesis(owner, goal, &action.text, decl.positions[action.token])
            },
            |path, call, context| {
                if path == claim.root
                    && let Some((owner, at)) = claim.local
                {
                    return self.execute_context_step(owner, call, at, context, None);
                }
                let &(owner, id) = owners.get(path).context("unknown tactic scope")?;
                let decl = &self.modules[owner].file.proofs[id];
                self.execute_context_step(
                    owner,
                    call,
                    decl.positions[call.action.token],
                    context,
                    (!probe && path == claim.root).then_some(path),
                )
            },
            |_path, _action, _state| {
                #[cfg(feature = "query")]
                if !probe && _path == claim.root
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
        #[cfg(feature = "compiler")]
        if !self.cfg.preview.active && let Some(inputs) = self.workspace {
            return self.solve_cached_claim(inputs, claim, options);
        }
        build()?.solve_claim(&claim.root, options)
    }

    #[cfg(feature = "compiler")]
    fn solve_cached_claim(
        &self,
        inputs: &Inputs<'_>,
        claim: &ResolvedClaim<'_>,
        options: airr_proof_ir::ProofOptions,
    ) -> Result<airr_proof_ir::Solution> {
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
        inputs.cache.solve_claim(&claim.root, options, key, || self.build_claim(claim))
    }

    pub(crate) fn source_application(
        &self,
        owner: usize,
        index: usize,
    ) -> Result<bool, Diagnostic> {
        let d = &self.modules[owner].file.proofs[index];
        let strategy = match &d.proof {
            ProofSource::Local(proof) => proof.strategy(),
            ProofSource::Equation(eq) => match &eq.evidence {
                EquationEvidence::Strategy(name) => Some(name.as_str()),
                _ => None,
            },
            _ => None,
        };
        if let Some(name) = strategy
            && let Some(Item::Function(m, i)) = self.resolve_item(owner, name, d.evidence, None)?
        {
            let f = &self.modules[m].file.functions[i];
            if self.is_context_strategy(m, f)? && ContextUses::of(f).needs_steps() {
                return Ok(true);
            }
        }
        let ProofSource::Equation(eq) = &d.proof else {
            return Ok(false);
        };
        for part in eq.lhs.iter().chain(&eq.rhs) {
            if part.arity > 0
                && !part.is_formula()
                && !eq.parameters.contains_key(part.text.as_str())
                && !part.text.starts_with("Nat::")
                && let Some(Item::Function(m, i)) =
                    self.resolve_item(owner, &part.text, d.positions[part.token], None)?
                && self.modules[m].file.functions[i]
                    .contract
                    .decreases
                    .is_some()
            {
                return Ok(true);
            }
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
