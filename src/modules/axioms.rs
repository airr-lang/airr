//! Source identity and name resolution for proof-only declarations.
use super::*;
use airr_proof_ir::{
    Claim, ClaimEvidence, EquationEvidence, Pending, ProofCall, ProofPath, ProofSource, StepKind,
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;

pub(crate) struct ResolvedClaim<'a> {
    pub root: String,
    order: Vec<(String, Claim<'a>)>,
    owners: HashMap<String, (usize, usize)>,
    folds: BTreeMap<String, airr_proof_ir::NatDefinition>,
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
    resolve: &mut impl FnMut(&mut ProofCall, &HashSet<String>) -> Result<()>,
) -> Result<()> {
    for call in &mut *calls {
        if matches!(call.kind, StepKind::Inspect) {
            continue;
        }
        resolve(call, locals)?;
        match &mut call.kind {
            StepKind::Intro(names) => locals.extend(names.iter().map(|(name, _)| name.clone())),
            StepKind::Let(name, _) => {
                locals.insert(name.clone());
            }
            StepKind::Split(split) => {
                for branch in &mut split.branches {
                    locals.extend(branch.params.iter().cloned());
                    resolve_steps(&mut branch.steps, locals, resolve)?;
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
            StepKind::Let(name, _) => {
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
                        "focus"
                        | "focus_and_done"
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
                        | "normalize_nat" => {
                            self.refinement = true;
                            self.polynomial = true;
                        }
                        "nat_linear_rows"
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
            let source = &self.modules[m].source;
            let diagnostic = |e: Diagnostic| anyhow::anyhow!("{}", e.at(source));
            let mut deps = vec![];
            let uses_nat = claim.terms().any(|token| match token.text.as_str() {
                "Nat" | "<" | "<=" | "Nat::Zero" | "Nat::Succ" | "Nat::zero" | "Nat::succ" => true,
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
            let mut resolve = |terms: &mut Vec<ProofPath>,
                               extra: &HashSet<String>,
                               action: Option<&str>|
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
                    if matches!(
                        part.text.as_str(),
                        "Eq::refl" | "+" | "*" | "-" | "/" | "%" | "#neg" | ".symm"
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
                    if formula && (part.arity == 0 || part.is_set_operation()) {
                        continue;
                    }
                    let mut equation = false;
                    let item = self
                        .resolve_item(m, &part.text, decl.positions[part.token], None)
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
                    if formula {
                        continue;
                    }
                    let Some(Item::Proof(target, i)) = item else {
                        if part.is_set_operation() && part.arity > 0 {
                            continue;
                        }
                        bail!("expected a proof declaration, got {}", part.text)
                    };
                    // apply(f, x) supplies x to f just like apply(f(x)).
                    let mut callee = i;
                    let mut evidence = None;
                    let arity = part.arity + if body.len() + 1 == len { extra_args } else { 0 };
                    let argument = |index| {
                        if index >= arity {
                            return None;
                        }
                        let mut args = &body[..];
                        // A leading type starts an explicit application, so a later
                        // operation must not be mistaken for the base.
                        if index > 0
                            && args.first().is_some_and(|p| {
                                p.instance_carrier().is_some()
                                    || claim.generics.contains(&p.text.as_str())
                            })
                        {
                            return None;
                        }
                        for _ in 0..index {
                            args = &args[ProofPath::term_len(args).ok()?..];
                        }
                        args.first().filter(|p| {
                            !extra.contains(&p.text)
                                && !closures.iter().any(|(_, name)| *name == p.text)
                        })
                    };
                    if let Some(selected) =
                        instances.infer(self, m, target, i, part, argument, arity)?
                    {
                        callee = selected.target;
                        evidence = selected.evidence;
                        part.arity += selected.arity;
                        insertions
                            .push((body.len() - usize::from(selected.after_type), selected.args));
                    }
                    part.text = self.claim_name(target, callee)?;
                    deps.push((target, callee, None));
                    if let Some((m, id)) = evidence {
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
                resolve(ty, &empty, None)?;
            }
            resolve(&mut claim.conclusion, &empty, None)?;
            let existential = claim.is_existential();
            let mut strategy_deps = Vec::new();
            // Resolve literal ctx.lemma references in the defining module.
            // A caller cannot replace a lemma by shadowing an import.
            let mut bind_context = |owner: usize,
                                    f: &parser::Function<'_>,
                                    uses: ContextUses,
                                    optional: bool|
             -> Result<StepKind> {
                let mut lemmas = vec![];
                let mut polynomial = false;
                let mut seen = HashSet::new();
                let mut pending = vec![(owner, f.name, uses)];
                while let Some((owner, function, uses)) = pending.pop() {
                    polynomial |= uses.polynomial;
                    for (name, pos) in uses.callbacks {
                        let Some(Item::Function(m, i)) =
                            self.resolve_item(owner, &name, pos, None).map_err(|e| {
                                anyhow::anyhow!("{}", e.at(&self.modules[owner].source))
                            })?
                        else {
                            continue;
                        };
                        let callback = &self.modules[m].file.functions[i];
                        if seen.insert((m, i))
                            && (self.is_context_strategy(m, callback).map_err(diagnostic)?
                                || self.is_meta_tactic(m, callback).map_err(diagnostic)?)
                        {
                            pending.push((m, callback.name, ContextUses::of(callback)));
                        }
                    }
                    for (key, pos, constant) in uses.lemmas {
                        if constant && ProofPath::is_builtin_constant(&key) {
                            lemmas.push((self.modules[owner].identity.clone(), key.clone(), key));
                            continue;
                        }
                        let Some(Item::Proof(m, i)) =
                            self.resolve_item(owner, &key, pos, None).map_err(|e| {
                                anyhow::anyhow!("{}", e.at(&self.modules[owner].source))
                            })?
                        else {
                            bail!("expected a proof declaration in {function}: {key}")
                        };
                        strategy_deps.push((m, i, None));
                        lemmas.push((
                            self.modules[owner].identity.clone(),
                            key,
                            self.claim_name(m, i)?,
                        ));
                    }
                }
                Ok(StepKind::Context {
                    optional,
                    lemmas,
                    instances: instances.evidence_slots.clone(),
                    polynomial,
                })
            };
            match &mut claim.evidence {
                ClaimEvidence::Term(body) => resolve(body, &empty, Some("exact"))?,
                ClaimEvidence::Strategy(name) => {
                    // The parser collapses a lone f() to a whole-term strategy.
                    // A dependency must produce its proof during refinement.
                    // Only the root can run a strategy after building the environment.
                    let dependency = (m, id) != (owner, index);
                    let item = self
                        .resolve_item(m, name, decl.evidence, None)
                        .map_err(diagnostic)?;
                    if dependency
                        && let Some(Item::Function(owner, slot)) = item
                        && self.is_standard(owner)
                        && self.modules[owner].file.functions[slot].name == "rfl"
                        && let ProofSource::Equation(eq) = &decl.proof
                    {
                        // Replay std::proof::rfl's candidate when this equation
                        // is embedded in another proof. The kernel checks both sides.
                        let mut term = vec![ProofPath {
                            text: "Eq::refl".into(),
                            token: eq.lhs[0].token,
                            arity: 1,
                        }];
                        term.extend_from_slice(&eq.lhs);
                        resolve(&mut term, &empty, Some("exact"))?;
                        claim.evidence = ClaimEvidence::Term(term);
                    } else if let Some(Item::Function(owner, slot)) = item
                        && let function = &self.modules[owner].file.functions[slot]
                        && self
                            .is_context_strategy(owner, function)
                            .map_err(diagnostic)?
                        && let uses = ContextUses::of(function)
                        && (dependency || existential || uses.needs_steps())
                    {
                        let kind = bind_context(owner, function, uses, false)?;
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
                            kind,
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
                                        call.kind = bind_context(
                                            owner,
                                            function,
                                            ContextUses::of(function),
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
                                resolve(ty, extra, None)?;
                            }
                            resolve(&mut call.arguments, extra, Some(&call.action.text))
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
        let real = claim.order.iter().any(|(_, c)| c.terms().any(|p| p.uses_real_library()));
        #[cfg(feature = "compiler")]
        let reals = real.then(|| self.real_library()).transpose()?;
        #[cfg(not(feature = "compiler"))]
        let reals = {
            ensure!(!real, "Real requires an external Mathlib library");
            None
        };
        Pending::with_nat_definitions(
            &claim.order,
            &claim.folds,
            reals,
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
        #[cfg(feature = "compiler")]
        if let Some(inputs) = self.workspace {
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
