//! Resolve search modifiers before normal proof-argument resolution. A bare
//! lemma, an explicit add and an imported registration all use the same path.
use super::*;
use airr_proof_ir::SearchOptions;

fn config(options: &mut SearchOptions, mut terms: &[ProofPath]) -> Result<()> {
    while let [key, rest @ ..] = terms {
        let name = key
            .argument_name()
            .context("expected config(name = value)")?;
        ensure!(
            !options.config.iter().any(|(n, _)| n == name),
            "duplicate search option {name}"
        );
        let [v, rest @ ..] = rest else {
            bail!("missing value for {name}")
        };
        ensure!(v.arity == 0, "expected a literal for {name}");
        let value = match name {
            "max_depth" | "max_nodes" | "max_attempts" | "max_time_ms" | "max_bytes" => v
                .text
                .parse::<i64>()
                .with_context(|| format!("expected a number for {name}"))?,
            "simp" | "constructors" | "cases" | "local_rules" | "trace" | "timing" | "cache"
            | "induction" => match v.text.as_str() {
                "Bool::true" => 1,
                "Bool::false" => 0,
                _ => bail!("expected a boolean for {name}"),
            },
            _ => bail!("unknown search option {name}"),
        };
        options.config.push((name.into(), value));
        terms = rest;
    }
    Ok(())
}

impl Project<'_> {
    /// Resolve calls after re-exports, so a renamed strategy has exactly
    /// the same behavior as an unqualified call. A context helper can
    /// itself call aesop_with, even during unused-body checking.
    pub(in crate::modules) fn load_search_engine(&mut self) -> Result<(), Diagnostic> {
        let Some(owner) = self.proof_libraries.search_parent.take() else {
            return Ok(());
        };
        fn uses_search(steps: &[ProofCall], search: &impl Fn(&str) -> bool) -> bool {
            steps.iter().any(|call| match &call.kind {
                StepKind::LetBy { steps, .. } => uses_search(steps, search),
                StepKind::Split(split) => {
                    split.branches.iter().any(|b| uses_search(&b.steps, search))
                }
                StepKind::Call | StepKind::Suggest | StepKind::Try => search(&call.action.text),
                _ => false,
            })
        }
        let needed = self.modules.iter().enumerate().any(|(m, module)| {
            if self.is_standard(m) {
                return false;
            }
            let search = |name: &str| matches!(
                self.resolve_item(m, name, Position::START, None),
                Ok(Some(Item::Function(id, slot))) if id == owner
                    && matches!(self.modules[id].file.functions[slot].name, "aesop" | "aesop_with")
            );
            for f in module.file.functions.iter().filter(|f| f.const_only) {
                for p in &f.parameters {
                    if matches!(&p.ty, Some(parser::TypeName::Named(ty)) if ty == "ProofContext") {
                        let mut uses = ContextUses::default();
                        uses.visit(p.name, &f.body);
                        if uses.callbacks.iter().any(|(name, _)| search(name)) {
                            return true;
                        }
                    }
                }
            }
            module.file.proofs.iter().any(|decl| {
                match &decl.proof {
                    ProofSource::Local(p) => p.strategy().is_some_and(search),
                    ProofSource::Dependent(p) => p.strategy().is_some_and(search),
                    ProofSource::Equation(p) => matches!(&p.evidence, EquationEvidence::Strategy(n) if search(n)),
                    ProofSource::Claim(c) => match &c.evidence {
                        ClaimEvidence::Strategy(n) => search(n),
                        ClaimEvidence::Steps(branches) => branches.iter().any(|steps| uses_search(steps, &search)),
                        _ => false,
                    },
                    ProofSource::Indexed(_) => false,
                }
            })
        });
        if needed {
            let dir = Path::new("std/src/proof/search");
            let engine = self.bundled_module(
                &dir.join("engine.airr"),
                &dir.join("engine"),
                Some(owner),
                "std.proof.search.engine",
            )?;
            self.modules[owner]
                .items
                .insert("engine", (Item::Module(engine), false));
        }
        Ok(())
    }

    fn visible_rules(
        &self,
        m: usize,
        proof: Option<usize>,
        pos: Position,
    ) -> Vec<(&str, usize, usize, &[parser::SearchRule<'_>])> {
        let file = &self.modules[m].file;
        let mut visible: Vec<(_, _, _, &[parser::SearchRule])> = Vec::new();
        if let Some(id) = proof {
            for (i, decl) in file.proofs[..id].iter().enumerate() {
                if !decl.search_rules.is_empty() {
                    visible.push((decl.proof.name(), m, i, &decl.search_rules));
                }
            }
        } else {
            for (i, f) in file.lemmas.iter().enumerate() {
                if !f.contract.search_rules.is_empty()
                    && (f.pos.line, f.pos.column) < (pos.line, pos.column)
                {
                    visible.push((f.name, m, i, &f.contract.search_rules));
                }
            }
        }
        let named = file.imports.iter().map(|i| i.alias).filter(|n| *n != "*");
        let glob = self.wildcard_modules(m).flat_map(|module| {
            let proofs = module
                .file
                .proofs
                .iter()
                .filter(|d| d.public && !d.search_rules.is_empty())
                .map(|d| d.proof.name());
            let lemmas = module
                .file
                .lemmas
                .iter()
                .filter(|f| f.public && !f.contract.search_rules.is_empty())
                .map(|f| f.name);
            let exports = module.exports.iter().filter_map(|(&name, item)| {
                matches!(item, Item::Proof(..) | Item::Lemma(..)).then_some(name)
            });
            proofs.chain(lemmas).chain(exports)
        });
        for alias in named.chain(glob) {
            // Ambiguous glob members must never become implicit evidence.
            let Ok(item) = self.resolve_item(m, alias, pos, None) else {
                continue;
            };
            let (owner, index, rules) = match item {
                Some(Item::Proof(o, i)) if proof.is_some() => {
                    (o, i, &self.modules[o].file.proofs[i].search_rules)
                }
                Some(Item::Lemma(o, i)) if proof.is_none() => {
                    (o, i, &self.modules[o].file.lemmas[i].contract.search_rules)
                }
                _ => continue,
            };
            if owner != m && !rules.is_empty() {
                visible.push((alias, owner, index, rules));
            }
        }
        visible
    }

    pub(super) fn simp_rules(
        &self,
        m: usize,
        id: usize,
        shadowed: impl Fn(&str) -> bool,
    ) -> Vec<(String, i64)> {
        let mut index = self.proof_libraries.simp.borrow_mut();
        let rules = index.entry(m).or_insert_with(|| {
            let mut list = Vec::new();
            for (name, owner, slot, attrs) in
                self.visible_rules(m, Some(self.modules[m].file.proofs.len()), Position::START)
            {
                for attr in attrs {
                    if let Some(priority) = attr.simp_priority {
                        list.push((priority, (name.to_owned(), owner, slot, attr.penalty)));
                    }
                }
            }
            list.sort_by_key(|r| std::cmp::Reverse(r.0));
            list.into_iter().map(|(_, r)| r).collect()
        });
        let mut seen = HashSet::new();
        rules
            .iter()
            .filter(|(name, owner, slot, _)| {
                (*owner != m || *slot < id) && !shadowed(name) && seen.insert((*owner, *slot))
            })
            .map(|(name, _, _, penalty)| (name.clone(), *penalty))
            .collect()
    }

    // Keep exclusions local to this call. Compare resolved declarations so
    // that erasing one alias also excludes other aliases of the same proof.
    pub(super) fn step_simp_rules(
        &self,
        m: usize,
        id: usize,
        call: &mut ProofCall,
        shadowed: impl Fn(&str) -> bool,
    ) -> Result<Vec<(String, i64)>> {
        let mut rules = self.simp_rules(m, id, &shadowed);
        if shadowed("erase")
            || !call
                .arguments
                .iter()
                .any(|p| p.text == "erase" && p.arity > 0)
        {
            return Ok(rules);
        }
        let pos = self.modules[m].file.proofs[id].positions[call.action.token];
        let identity = |name: &str| match self.resolve_item(m, name, pos, None).ok().flatten()? {
            Item::Proof(owner, index) => Some((owner, index)),
            _ => None,
        };
        let mut terms = call.arguments.as_slice();
        let mut kept = Vec::new();
        while !terms.is_empty() {
            let (term, rest) = terms.split_at(ProofPath::term_len(terms)?);
            terms = rest;
            if term[0].text != "erase" || term[0].arity == 0 {
                kept.extend_from_slice(term);
                continue;
            }
            let [_, name] = term else {
                bail!("expected erase(lemma)")
            };
            let rule = identity(&name.text).filter(|_| !shadowed(&name.text));
            let index = rules
                .iter()
                .position(|(alias, _)| rule.is_some() && identity(alias) == rule)
                .with_context(|| format!("no visible simp rule {}", name.text))?;
            rules.remove(index);
            call.action.arity -= 1;
        }
        call.arguments = kept;
        Ok(rules)
    }

    /// Proof declarations and contract lemmas occupy different namespaces.
    /// Both use the caller's preceding declarations and direct imports,
    /// including aliases and re-exports. Importing a module does not open it.
    pub(crate) fn registered_rules(
        &self,
        m: usize,
        pos: Position,
        proof: Option<usize>,
        requested: &[&str],
        shadowed: impl Fn(&str) -> bool,
    ) -> Result<Vec<(&str, i64)>, Diagnostic> {
        let visible = self.visible_rules(m, proof, pos);
        let mut result = Vec::new();
        let mut seen = HashSet::new();
        for set in std::iter::once(None).chain(requested.iter().copied().map(Some)) {
            let mut found = false;
            for &(alias, owner, index, rules) in &visible {
                if shadowed(alias) {
                    continue;
                }
                let Some(rule) = rules
                    .iter()
                    .find(|r| r.simp_priority.is_none() && r.set == set)
                else {
                    continue;
                };
                found = true;
                if seen.insert((owner, index)) {
                    result.push((alias, rule.penalty));
                }
            }
            if let Some(name) = set
                && !found
            {
                return Err(Diagnostic::new(
                    "ProofError",
                    pos,
                    format!("no visible rules in set {name}"),
                ));
            }
        }
        Ok(result)
    }

    pub(super) fn search_options(
        &self,
        m: usize,
        id: usize,
        call: &mut ProofCall,
        shadowed: impl Fn(&str) -> bool,
    ) -> Result<Box<SearchOptions>> {
        let file = &self.modules[m].file;
        let pos = file.proofs[id].positions[call.action.token];
        let diagnostic = |e: Diagnostic| anyhow::anyhow!("{}", e.at(&self.modules[m].source));
        let mut options = Box::new(SearchOptions {
            suggest: matches!(call.kind, StepKind::Suggest),
            ..Default::default()
        });
        let mut requested = Vec::new();
        let mut terms = call.arguments.as_slice();
        let mut arguments = vec![];
        let mut explicit = HashSet::new();
        while !terms.is_empty() {
            let (term, rest) = terms.split_at(ProofPath::term_len(terms)?);
            terms = rest;
            let key = &term[0];
            let args = &term[1..];
            let (rule, penalty) = match key.text.as_str() {
                _ if key.arity == 0 => (term, 10),
                "config" => {
                    config(&mut options, args)?;
                    continue;
                }
                "induction" => {
                    let [subject] = args else {
                        bail!("expected induction(variable)")
                    };
                    ensure!(subject.arity == 0, "expected induction(variable)");
                    ensure!(options.induction.is_none(), "duplicate induction variable");
                    options.induction = Some(subject.text.clone());
                    continue;
                }
                "rules" => {
                    for set in args {
                        ensure!(set.arity == 0, "expected a rule set name");
                        if !requested.contains(&set.text.as_str()) {
                            requested.push(set.text.as_str());
                        }
                    }
                    continue;
                }
                "using" => {
                    for solver in args {
                        ensure!(solver.arity == 0, "expected a named search strategy");
                        let Some(Item::Function(owner, slot)) = self
                            .resolve_item(m, &solver.text, pos, None)
                            .map_err(diagnostic)?
                        else {
                            bail!("unknown search strategy {}", solver.text)
                        };
                        let f = &self.modules[owner].file.functions[slot];
                        ensure!(
                            f.parameters.len() == 1
                                && self.is_context_helper(owner, f).map_err(diagnostic)?,
                            "expected a strategy taking only ProofContext, got {}",
                            solver.text
                        );
                        if !options.solvers.contains(&(owner, slot)) {
                            options.solvers.push((owner, slot));
                        }
                    }
                    continue;
                }
                "rule" => {
                    let (rule, tail) = args.split_at(ProofPath::term_len(args)?);
                    let [cost] = tail else {
                        bail!("expected rule(lemma, penalty)")
                    };
                    let penalty = cost
                        .text
                        .parse::<i64>()
                        .ok()
                        .filter(|n| (1..=10000).contains(n))
                        .context("expected a rule penalty in 1..=10000")?;
                    (rule, penalty)
                }
                "add" | "erase" | "safe" | "norm" => {
                    ensure!(key.arity == 1, "expected one argument to {}", key.text);
                    (
                        args,
                        match key.text.as_str() {
                            "erase" => -1,
                            "norm" => -2,
                            "safe" => 0,
                            _ => 10,
                        },
                    )
                }
                _ => (term, 10),
            };
            if let [head] = rule
                && !shadowed(&head.text)
                && let Ok(Some(Item::Proof(owner, index))) =
                    self.resolve_item(m, &head.text, pos, None)
            {
                explicit.insert((owner, index));
            }
            options.penalties.push(penalty);
            arguments.extend_from_slice(rule);
        }

        if !options
            .config
            .iter()
            .any(|(key, n)| key == "simp" && *n == 0)
        {
            for (alias, penalty) in self.simp_rules(m, id, &shadowed) {
                if let Some(Item::Proof(owner, index)) = self
                    .resolve_item(m, &alias, pos, None)
                    .map_err(diagnostic)?
                    && explicit.insert((owner, index))
                {
                    options.penalties.push(penalty);
                    arguments.push(ProofPath {
                        text: alias,
                        token: call.action.token,
                        arity: 0,
                    });
                }
            }
        }
        for (alias, penalty) in self
            .registered_rules(m, pos, Some(id), &requested, &shadowed)
            .map_err(diagnostic)?
        {
            // A local cost or phase overrides a registration of the same
            // resolved lemma, even if it is visible under another alias.
            if !explicit.is_empty()
                && let Some(Item::Proof(owner, index)) =
                    self.resolve_item(m, alias, pos, None).map_err(diagnostic)?
                && explicit.contains(&(owner, index))
            {
                continue;
            }
            options.penalties.push(penalty);
            arguments.push(ProofPath {
                text: alias.into(),
                token: call.action.token,
                arity: 0,
            });
        }
        ensure!(
            options.induction.is_none() || !options.config.iter().any(|(k, _)| k == "induction"),
            "use either induction(variable) or config(induction = true)"
        );
        call.action.arity = options.penalties.len();
        call.arguments = arguments;
        if options.suggest {
            let mut terms = call.arguments.as_slice();
            while let Some(head) = terms.first() {
                if !shadowed(&head.text)
                    && let Ok(Some(Item::Proof(owner, index))) =
                        self.resolve_item(m, &head.text, pos, None)
                {
                    options
                        .aliases
                        .push((self.claim_name(owner, index)?, head.text.clone()));
                }
                terms = &terms[ProofPath::term_len(terms)?..];
            }
        }
        Ok(options)
    }
}
