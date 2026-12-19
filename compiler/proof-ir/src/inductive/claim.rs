//! Close source declarations and named proof applications. Nothing in this
//! translation establishes an equality or discharges an assumption.
use super::*;
use sets::Binding;
use state::Quantifier;
use std::collections::{BTreeMap, HashSet};

// The scope records both named variables and anonymous implication premises.
// Each consumes one de Bruijn index, including inside the predicate of Exists.
fn formula<'a>(
    b: &mut Builder,
    input: &mut &'a [ProofPath],
    depth: usize,
    scope: &mut Vec<Binding<'a>>,
    generics: (&[&str], &[(NameId, ExprId)]),
    atom: &impl Fn(&mut Builder, &[ProofPath], &[Binding<'_>]) -> Result<ExprId>,
) -> Result<ExprId> {
    ensure!(depth <= 64, "too many nested implications or connectives");
    let head = input.first().context("missing proposition")?;
    if head.is_quantifier() {
        let [_, variable, args @ ..] = *input else {
            anyhow::bail!("missing quantifier binder");
        };
        let (domain, rest) = args.split_at(ProofPath::term_len(args)?);
        ensure!(head.arity == 3 && variable.arity == 0, "invalid quantifier");
        let proof_domain = domain[0].is_proof_domain();
        if !proof_domain && let Some(part) = ProofPath::unknown_domain(domain, generics.0)? {
            anyhow::bail!("unknown quantifier domain {}", part.text);
        }
        ensure!(
            !scope.iter().flatten().any(|(s, _)| *s == variable.text),
            "duplicate quantifier binding {}",
            variable.text
        );
        *input = rest;
        let ty = formula(b, &mut &domain[..], depth + 1, scope, generics, atom)?;
        let name = b.name(NameId(0), &variable.text);
        scope.push(Some((&variable.text, ty)));
        let body = formula(b, input, depth + 1, scope, generics, atom)?;
        scope.pop();
        let kind = match head.text.as_str() {
            ProofPath::STRICT_FORALL => Quantifier::StrictForall,
            ProofPath::FORALL => Quantifier::Forall,
            _ if proof_domain => Quantifier::ExistsAt(LevelId(0)),
            _ if let Some(i) = generics.0.iter().position(|&s| s == domain[0].text)
                && let Expr::Sort(u) = b.exprs[generics.1[i].1.0] =>
            {
                Quantifier::ExistsAt(u)
            }
            _ => Quantifier::Exists,
        };
        return b.quantifier(kind, name, ty, body);
    }
    if let Some(name) = head.connective() {
        ensure!(head.arity == 2, "invalid connective");
        *input = &input[1..];
        let lhs = formula(b, input, depth + 1, scope, generics, atom)?;
        let rhs = formula(b, input, depth + 1, scope, generics, atom)?;
        let name = b.path(name)?;
        let op = b.node(Expr::Const(name, Box::new([])));
        return Ok(b.apply(op, &[lhs, rhs]));
    }
    if head.text == ProofPath::IMPLIES {
        ensure!(head.arity == 2, "invalid implication");
        *input = &input[1..];
        let premise = formula(b, input, depth + 1, scope, generics, atom)?;
        scope.push(None);
        let result = formula(b, input, depth + 1, scope, generics, atom)?;
        scope.pop();
        return Ok(b.pi(NameId(0), premise, result));
    }
    let (tokens, rest) = input.split_at(ProofPath::term_len(input)?);
    *input = rest;
    if matches!(
        head.text.as_str(),
        ProofPath::FUNCTION | ProofPath::PRODUCT | ProofPath::SET
    ) {
        let mut args = &tokens[1..];
        let domain = formula(b, &mut args, depth + 1, scope, generics, atom)?;
        if head.text == ProofPath::SET {
            let set = if let Expr::BVar(j) = b.exprs[domain.0]
                && let Some(i) = (generics.1.len() + scope.len()).checked_sub(j as usize + 1)
                && i < generics.0.len()
                && let Expr::Sort(u) = b.exprs[generics.1[i].1.0]
                && let Level::Succ(base) = b.levels[u.0]
            {
                let set = b.path("Set")?;
                b.node(Expr::Const(set, Box::new([base])))
            } else {
                b.set_const("Set")?
            };
            return Ok(b.apply(set, &[domain]));
        }
        if head.text == ProofPath::PRODUCT {
            let second = formula(b, &mut args, depth + 1, scope, generics, atom)?;
            let prod = b.product_const("Prod")?;
            return Ok(b.apply(prod, &[domain, second]));
        }
        scope.push(None);
        let codomain = formula(b, &mut args, depth + 1, scope, generics, atom)?;
        scope.pop();
        let name = b.name(NameId(0), ProofPath::FUNCTION);
        return Ok(b.pi(name, domain, codomain));
    }
    if head.text == ProofPath::PREDICATE {
        let mut args = &tokens[1..];
        let mut domains = Vec::new();
        for _ in 0..head.arity {
            let (domain, rest) = args.split_at(ProofPath::term_len(args)?);
            domains.push(formula(
                b,
                &mut &domain[..],
                depth + 1,
                scope,
                generics,
                atom,
            )?);
            scope.push(None);
            args = rest;
        }
        let mut ty = b.node(Expr::Sort(LevelId(0)));
        for domain in domains.into_iter().rev() {
            scope.pop();
            ty = b.pi(NameId(0), domain, ty);
        }
        return Ok(ty);
    }
    atom(b, tokens, scope)
}

impl Pending {
    /// Estimate retained storage for a source claim built below, including
    /// interned names, variable-size literals and the embedded library.
    pub fn claim_bytes(&self) -> usize {
        let names = self
            .names
            .iter()
            .map(|n| match n {
                Name::Str(_, s) => 16 + s.len(),
                _ => 0,
            })
            .sum::<usize>();
        let values = self
            .exprs
            .iter()
            .map(|e| match e {
                Expr::Str(s) | Expr::Nat(s) => 16 + s.len(),
                Expr::Const(_, levels) if !levels.is_empty() => 16 + size_of_val(&**levels),
                _ => 0,
            })
            .sum::<usize>();
        // Allow for hash buckets, group indexes and small declaration lists.
        4096 + self.names.capacity() * 64
            + names
            + self.exprs.capacity() * size_of::<Expr>()
            + values
            + self.levels.capacity() * size_of::<Level>()
            + self.declarations.capacity() * 384
            + self.groups.capacity() * 256
    }

    /// Names in proof terms have already been resolved by the host. A
    /// strategy gets only the final goal, never a placeholder dependency.
    pub fn claims(items: &[(String, Claim<'_>)]) -> Result<Self> {
        Self::claims_with_steps(items, |_, step, _| {
            anyhow::bail!("unsupported proof step {}", step.text)
        })
    }

    /// A read-only strategy can select one binder of a fully instantiated
    /// subgoal. The returned slot is checked again by the refiner.
    pub fn claims_with_steps(
        items: &[(String, Claim<'_>)],
        select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
    ) -> Result<Self> {
        Self::observe_steps(items, select, |_, _, _| {})
    }

    /// The observer receives a lazy, read-only view just before a step runs.
    pub fn observe_steps(
        items: &[(String, Claim<'_>)],
        select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
        mut observe: impl FnMut(&str, &ProofPath, &dyn Fn() -> ProofState),
    ) -> Result<Self> {
        Self::observe_events(items, select, |name, event, state| {
            if let StepEvent::Before(action) = event {
                observe(name, action, state);
            }
        })
    }

    pub fn observe_events(
        items: &[(String, Claim<'_>)],
        select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
        observe: impl FnMut(&str, StepEvent<'_>, &dyn Fn() -> ProofState),
    ) -> Result<Self> {
        Self::with_strategies(
            items,
            AxiomPolicy::AirrStrict.into(),
            select,
            |_, call, _| anyhow::bail!("unsupported writable strategy {}", call.action.text),
            observe,
        )
    }

    /// A writable step returns its speculative state and either success or
    /// a recoverable failure. Interpreter errors abort all alternatives.
    pub fn with_strategies(
        items: &[(String, Claim<'_>)],
        options: ProofOptions,
        select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
        context: impl FnMut(&str, &ProofCall, Refinement) -> Result<(Refinement, Result<(), String>)>,
        observe: impl FnMut(&str, StepEvent<'_>, &dyn Fn() -> ProofState),
    ) -> Result<Self> {
        Self::with_assistance(items, options, None, select, context, observe)
    }

    /// Only the selected declaration can request evidence for unfinished goals.
    pub fn with_assistance(
        items: &[(String, Claim<'_>)],
        options: ProofOptions,
        assist: Option<LeanAssist<'_>>,
        select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
        context: impl FnMut(&str, &ProofCall, Refinement) -> Result<(Refinement, Result<(), String>)>,
        observe: impl FnMut(&str, StepEvent<'_>, &dyn Fn() -> ProofState),
    ) -> Result<Self> {
        Self::with_definitions(
            items,
            &BTreeMap::new(),
            None,
            options,
            assist,
            select,
            context,
            observe,
        )
    }

    /// The host resolves ordinary functions to their checked structural bodies.
    pub fn with_definitions(
        items: &[(String, Claim<'_>)],
        folds: &BTreeMap<String, NatFold>,
        library: Option<&Pending>,
        options: ProofOptions,
        assist: Option<LeanAssist<'_>>,
        select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
        context: impl FnMut(&str, &ProofCall, Refinement) -> Result<(Refinement, Result<(), String>)>,
        observe: impl FnMut(&str, StepEvent<'_>, &dyn Fn() -> ProofState),
    ) -> Result<Self> {
        let definitions = folds
            .iter()
            .map(|(name, fold)| (name.clone(), NatDefinition::Fold(fold.clone())))
            .collect();
        Self::with_nat_definitions(
            items,
            &definitions,
            library,
            options,
            assist,
            select,
            context,
            observe,
        )
    }

    pub fn with_nat_definitions(
        items: &[(String, Claim<'_>)],
        folds: &BTreeMap<String, NatDefinition>,
        library: Option<&Pending>,
        options: ProofOptions,
        assist: Option<LeanAssist<'_>>,
        select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
        context: impl FnMut(&str, &ProofCall, Refinement) -> Result<(Refinement, Result<(), String>)>,
        observe: impl FnMut(&str, StepEvent<'_>, &dyn Fn() -> ProofState),
    ) -> Result<Self> {
        Self::elaborate(
            items, folds, library, None, options, assist, select, context, observe,
        )
    }

    /// During bootstrap there is no complete library to look up. Only
    /// already assembled declarations can be used to elaborate the next set.
    pub(super) fn from_foundation(
        seed: Builder,
        items: &[(String, Claim<'_>)],
        context: impl FnMut(&str, &ProofCall, Refinement) -> Result<(Refinement, Result<(), String>)>,
    ) -> Result<Self> {
        Self::elaborate(
            items,
            &BTreeMap::new(),
            None,
            Some(seed),
            AxiomPolicy::AirrStrict.into(),
            None,
            |_, call, _| anyhow::bail!("unknown bootstrap strategy {}", call.text),
            context,
            |_, _, _| {},
        )
    }

    fn elaborate(
        items: &[(String, Claim<'_>)],
        folds: &BTreeMap<String, NatDefinition>,
        library: Option<&Pending>,
        seed: Option<Builder>,
        options: ProofOptions,
        assist: Option<LeanAssist<'_>>,
        mut select: impl FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
        mut context: impl FnMut(
            &str,
            &ProofCall,
            Refinement,
        ) -> Result<(Refinement, Result<(), String>)>,
        mut observe: impl FnMut(&str, StepEvent<'_>, &dyn Fn() -> ProofState),
    ) -> Result<Self> {
        let mut select = refine::Select {
            assist,
            local: &mut select,
            context: &mut context,
            options: &options,
        };
        let needs = |uses: fn(&ProofPath) -> bool| items.iter().any(|(_, c)| c.terms().any(uses));
        use crate::frontend::LibraryLayer;
        let bootstrap = seed.is_some();
        let initial = if bootstrap {
            LibraryLayer::Integers
        } else if folds.values().any(|f| f.arity() == 2) {
            LibraryLayer::IntegerOrder
        } else {
            LibraryLayer::Bare
        };
        let layer = items
            .iter()
            .map(|(_, c)| c.library_layer())
            .fold(initial, std::cmp::max);
        let arithmetic = layer >= LibraryLayer::Integers;
        let (mut b, nat, eq, refl) = if layer != LibraryLayer::Bare {
            let mut b = if let Some(b) = seed {
                b
            } else if layer == LibraryLayer::Real {
                let env = library.context("Real requires a Mathlib import (use mathlib::Real)")?;
                Builder {
                    library_terms: env.exprs.len(),
                    implicit_claims: HashSet::new(),
                    operators: Default::default(),
                    names: env.names.clone(),
                    levels: env.levels.clone(),
                    exprs: env.exprs.clone(),
                    declarations: env.declarations.clone(),
                    groups: env.groups.clone(),
                }
            } else {
                Builder::from(Pending::builtins(layer)?)
            };
            let mut find = |s: &str| {
                let name = b.path(s)?;
                ensure!(
                    b.declarations.contains_key(&name),
                    "missing proof library declaration {s}"
                );
                Ok::<_, anyhow::Error>(name)
            };
            let ids = [find("Nat")?, find("Nat.zero")?, find("Nat.succ")?];
            let (eq, refl) = (find("Eq")?, find("Eq.refl")?);
            let [data, zero, succ] = ids.map(|n| b.node(Expr::Const(n, Box::new([]))));
            (b, UnaryIds { data, zero, succ }, eq, refl)
        } else {
            let mut b = Builder::new();
            let nat = unary(&mut b, "Nat", NAT_CONSTRUCTORS, [])?;
            let (eq, refl) = b.equality()?;
            (b, nat, eq, refl)
        };
        let one = b
            .levels
            .iter()
            .position(|l| matches!(l, Level::Succ(LevelId(0))))
            .map(LevelId)
            .unwrap_or_else(|| b.level(Level::Succ(LevelId(0))));
        let perm = needs(|p| p.text == ProofPath::PERM || p.text.starts_with("List::Perm::"));
        if perm || needs(|p| p.text == ProofPath::LIST || p.is_list_term()) {
            b.list_family(perm)?;
            if needs(|p| p.text == "List::length") {
                b.list_length()?;
            }
            if needs(|p| p.text == "List::append") {
                b.list_append()?;
            }
            if needs(|p| p.text == "List::map") {
                b.list_map()?;
            }
            for op in items
                .iter()
                .flat_map(|(_, c)| c.terms())
                .filter_map(ProofPath::list_operation)
            {
                b.list_operation(op)?;
            }
        }
        if needs(|p| p.text == "Bool::dichotomy") {
            b.bool_dichotomy()?;
        }
        if needs(|p| matches!(p.text.as_str(), ProofPath::FIN | "Fin::mk" | ".is_lt")) {
            b.fin_family(nat.data, one)?;
        }
        let eq = b.node(Expr::Const(eq, Box::new([one])));
        let refl = b.node(Expr::Const(refl, Box::new([one])));
        let (add, mul, integers) = if arithmetic {
            let [add, mul, int, iadd, imul] = ["Nat.add", "Nat.mul", "Int", "Int.add", "Int.mul"]
                .map(|s| {
                    let name = b.path(s).expect("fixed constant path");
                    b.node(Expr::Const(name, Box::new([])))
                });
            (add, mul, Some((int, iadd, imul)))
        } else {
            let add = b.nat_operation(nat, one, None)?;
            (add, b.nat_operation(nat, one, Some(add))?, None)
        };
        for (path, fold) in folds {
            let name = b.path(path)?;
            match fold {
                NatDefinition::Fold(fold) => b.nat_fold(name, fold, nat, one, add, mul)?,
                NatDefinition::Tail(tail) => b.nat_tail(name, tail, nat, one)?,
                NatDefinition::Binary { parameters, body } => {
                    b.nat_binary(name, parameters, body, nat)?
                }
            }
        }
        let prop = b.node(Expr::Sort(LevelId(0)));

        let sort = b.node(Expr::Sort(one));
        let mut generic = HashSet::new();
        for (i, (path, claim)) in items.iter().enumerate() {
            if bootstrap {
                b.library_terms = b.exprs.len();
            }
            b.operators.clone_from(&claim.operators);
            let name = b.path(path)?;
            let mut telescope = vec![];
            let mut locals = IndexMap::new();
            let mut levels = Vec::new();
            for (index, &param) in claim.generics.iter().enumerate() {
                generic.insert(name);
                locals.insert(param.to_owned(), telescope.len());
                let ty = if claim.param_sort != ParameterSort::Fixed {
                    let u = b.name(NameId(0), &format!("u_{}", index + 1));
                    levels.push(u);
                    let level = b.level(Level::Param(u));
                    let level = if claim.param_sort == ParameterSort::Type {
                        b.level(Level::Succ(level))
                    } else {
                        level
                    };
                    b.node(Expr::Sort(level))
                } else {
                    sort
                };
                telescope.push((b.name(NameId(0), param), ty));
            }
            let term = |b: &mut Builder,
                        tokens: &[ProofPath],
                        locals: &IndexMap<String, usize>,
                        telescope: &[(NameId, ExprId)],
                        scope: &[Binding<'_>]|
             -> Result<ExprId> {
                let mut stack = vec![];
                let offset = scope.len();
                // Use the operand type even when a generic parameter and
                // numeric parameters occur in the same telescope. The kernel
                // checks every argument against the selected carrier.
                let scalar = tokens.iter().find_map(|part| {
                    let ty = operators::local_type(&part.text, locals, telescope, scope)
                        .map(|(_, ty)| ty);
                    if ty == Some(nat.data)
                        || part.text.as_bytes().first().is_some_and(u8::is_ascii_digit)
                    {
                        Some((nat.data, add, mul))
                    } else {
                        integers.filter(|(int, _, _)| ty == Some(*int))
                    }
                });
                let (carrier, add, mul) = if let Some(ops) = scalar {
                    ops
                } else if !claim.generics.is_empty() {
                    (
                        b.node(Expr::BVar((locals.len() + offset - 1) as u64)),
                        add,
                        mul,
                    )
                } else {
                    (nat.data, add, mul)
                };
                for token in tokens.iter().rev() {
                    ensure!(
                        b.source_terms() < kernel::TERM_LIMIT,
                        "proof term limit exceeded"
                    );
                    let text = token.text.as_str();
                    let mut head = if let Some(j) = scope
                        .iter()
                        .rev()
                        .position(|s| s.is_some_and(|(key, _)| key == text))
                    {
                        b.node(Expr::BVar(j as u64))
                    } else if let Some(&j) = locals.get(text) {
                        b.node(Expr::BVar((locals.len() + offset - 1 - j) as u64))
                    } else if let Some(op) = token.nat_binary_operation() {
                        let name = b.path(op)?;
                        b.node(Expr::Const(name, Box::new([])))
                    } else if let Some((path, arity)) = token.nat_definition() {
                        ensure!(
                            token.arity == arity
                                && folds.get(path).is_some_and(|f| arity == f.arity()),
                            "invalid arguments to Nat definition {path}"
                        );
                        let name = b.path(path)?;
                        b.node(Expr::Const(name, Box::new([])))
                    } else {
                        match text {
                            "Nat" => nat.data,
                            "Int" => integers.context("missing Int library")?.0,
                            "Bool" => {
                                let name = b.path("Bool")?;
                                b.node(Expr::Const(name, Box::new([])))
                            }
                            "Real" => b.real_type()?,
                            "Prop" => prop,
                            ProofPath::SET => b.set_const("Set")?,
                            ProofPath::PRODUCT => b.product_const("Prod")?,
                            ProofPath::FALSE => {
                                let name = b.path("False")?;
                                b.node(Expr::Const(name, Box::new([])))
                            }
                            "==" => b.apply(eq, &[carrier]),
                            "<" | "<=" => b.order_relation(nat.data, text == "<")?,
                            "Eq::refl" => b.apply(refl, &[carrier]),
                            "Nat::pow" | "Nat::skipAt" | "Nat::sum_from_zero" => {
                                let id = b.path(&text.replace("::", "."))?;
                                b.node(Expr::Const(id, Box::new([])))
                            }
                            "Nat::Zero" | "Nat::zero" => nat.zero,
                            "Nat::Succ" | "Nat::succ" => nat.succ,
                            "+" => add,
                            "*" => mul,
                            n if n.as_bytes().first().is_some_and(u8::is_ascii_digit) => {
                                b.nat_literal(n)?
                            }
                            _ => {
                                let id = b.path(text)?;
                                ensure!(
                                    matches!(
                                        b.declarations.get(&id).map(|d| &d.kind),
                                        Some(Kind::Theorem { .. } | Kind::Axiom { .. })
                                    ),
                                    "unknown proof declaration {text}"
                                );
                                let c = b.node(Expr::Const(id, Box::new([])));
                                if generic.contains(&id) {
                                    b.apply(c, &[carrier])
                                } else {
                                    c
                                }
                            }
                        }
                    };
                    for _ in 0..token.arity {
                        let arg = stack.pop().context("missing argument")?;
                        head = b.node(Expr::App(head, arg));
                    }
                    stack.push(head)
                }
                ensure!(stack.len() == 1, "invalid application");
                Ok(stack[0])
            };
            let proposition = |b: &mut Builder,
                               mut input: &[ProofPath],
                               locals: &IndexMap<String, usize>,
                               telescope: &[(NameId, ExprId)]| {
                let ty = formula(
                    b,
                    &mut input,
                    0,
                    &mut vec![],
                    (&claim.generics, telescope),
                    &|b, atom, scope| {
                        if atom[0].text == ProofPath::LIST {
                            return b.list_domain(
                                &atom[1..],
                                locals,
                                telescope,
                                scope,
                                nat.data,
                                integers.map(|t| t.0),
                            );
                        }
                        if atom[0].text == ProofPath::PERM {
                            return b.list_permutation(atom, locals, telescope, scope, nat.data);
                        }
                        let terms = b.resolve_operators(atom, locals, telescope, scope)?;
                        let atom = terms.as_ref();
                        if (claim.param_sort != ParameterSort::Fixed
                            || atom
                                .iter()
                                .any(|p| p.is_list_term() || p.text.starts_with("Bool::")))
                            && let Some(id) =
                                b.polymorphic_atom(atom, locals, telescope, scope, nat.data)?
                        {
                            return Ok(id);
                        }
                        if let Some(id) =
                            b.typed_relation(atom, locals, telescope, scope, nat.data, eq)?
                        {
                            return Ok(id);
                        }
                        if (atom[0].is_refined()
                            || atom[0].is_set_relation()
                            || matches!(atom[0].text.as_str(), "==" | "<" | "<=")
                            || atom[0].arity > 0
                                && (locals.contains_key(&atom[0].text)
                                    || scope.iter().flatten().any(|(s, _)| *s == atom[0].text)))
                            && let Some(id) =
                                sets::relation(b, atom, locals, telescope, scope, nat.data, eq)?
                        {
                            return Ok(id);
                        }
                        term(b, atom, locals, telescope, scope)
                    },
                )?;
                ensure!(input.is_empty(), "unexpected proposition argument");
                Ok(ty)
            };
            for (key, domain) in &claim.binders {
                let ty = if domain[0].text == ProofPath::FAMILY {
                    let u = b.name(NameId(0), &format!("u_{}", levels.len() + 1));
                    levels.push(u);
                    let level = b.level(Level::Param(u));
                    let output = b.node(Expr::Sort(level));
                    let input = proposition(&mut b, &domain[1..], &locals, &telescope)?;
                    b.pi(NameId(0), input, output)
                } else {
                    proposition(&mut b, domain, &locals, &telescope)?
                };
                let idx = locals.len();
                ensure!(
                    locals.insert(key.to_string(), idx).is_none(),
                    "duplicate binder {key}"
                );
                telescope.push((b.name(NameId(0), key), ty));
            }
            let mut ty = proposition(&mut b, &claim.conclusion, &locals, &telescope)?;
            let inferred = claim.param_sort != ParameterSort::Fixed || !claim.implicit.is_empty();
            let mut body = match &claim.evidence {
                ClaimEvidence::Term(parts)
                    if !inferred
                        && claim.generics.len() <= 1
                        && !claim.uses_order()
                        && !claim.terms().any(|p| {
                            p.uses_arithmetic_library()
                                || claim
                                    .operators
                                    .contains_key(ProofPath::operator_key(&p.text))
                                || matches!(p.text.as_str(), ProofPath::LIST | ProofPath::PERM)
                                || p.text == ProofPath::SET
                                || p.text == ProofPath::PRODUCT
                                || p.text == ProofPath::FUNCTION
                                || p.text == ProofPath::STRICT_FORALL
                                || p.is_refined()
                                || p.is_pair_term()
                        })
                        && !parts
                            .iter()
                            .any(|p| p.is_logic_rule() || b.implicit_claims.contains(&p.text)) =>
                {
                    Some(term(&mut b, parts, &locals, &telescope, &[])?)
                }
                ClaimEvidence::Steps(_) | ClaimEvidence::Term(_) => Some(b.refine(
                    path,
                    claim,
                    &locals,
                    &telescope,
                    ty,
                    nat.data,
                    &mut select,
                    &mut observe,
                    &proposition,
                )?),
                ClaimEvidence::Axiom => None,
                ClaimEvidence::Strategy(_) => {
                    ensure!(
                        i + 1 == items.len(),
                        "a strategy must be solved before use as a dependency"
                    );
                    None
                }
            };
            if inferred {
                b.implicit_claims.insert(path.clone());
            }
            for (index, (key, domain)) in telescope.into_iter().enumerate().rev() {
                let implicit = match index.checked_sub(claim.generics.len()) {
                    None => inferred,
                    Some(i) => claim.implicit.binary_search(&i).is_ok(),
                };
                let info = if implicit {
                    BinderInfo::Implicit
                } else {
                    BinderInfo::Default
                };
                ty = b.binder(key, domain, ty, info, false);
                body = body.map(|value| b.binder(key, domain, value, info, true));
            }
            let kind = match &claim.evidence {
                ClaimEvidence::Axiom => Kind::Axiom { is_unsafe: false },
                ClaimEvidence::Term(_) | ClaimEvidence::Steps(_) => Kind::Theorem {
                    value: body.context("missing proof")?,
                    all: vec![name],
                },
                // Only used by into_goal, which reserves the name and
                // inspects the statement before a tactic is invoked.
                ClaimEvidence::Strategy(_) => Kind::Theorem {
                    value: ty,
                    all: vec![name],
                },
            };
            b.declare(name, levels, ty, kind)?;
        }
        Ok(b.pending())
    }
}

impl Builder {
    pub(super) fn is_int(&self, id: ExprId) -> bool {
        matches!(self.exprs[id.0], Expr::Const(name, _)
            if matches!(&self.names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Int"))
    }

    // Default for ordinary data such as Nat.
    pub(super) fn exists_const(&mut self, path: &str) -> Result<ExprId> {
        let name = self.path(path)?;
        let one = self
            .levels
            .iter()
            .position(|l| matches!(l, Level::Succ(LevelId(0))))
            .context("missing Type universe")?;
        Ok(self.node(Expr::Const(name, Box::new([LevelId(one)]))))
    }

    // Exists ranges over Sort u. A bound such as k < n is in Prop (u = 0).
    pub(super) fn witness_const(&mut self, path: &str, kind: Quantifier) -> Result<ExprId> {
        if let Quantifier::ExistsAt(level) = kind {
            let name = self.path(path)?;
            Ok(self.node(Expr::Const(name, Box::new([level]))))
        } else {
            self.exists_const(path)
        }
    }

    pub(super) fn quantifier(
        &mut self,
        kind: Quantifier,
        name: NameId,
        domain: ExprId,
        body: ExprId,
    ) -> Result<ExprId> {
        if kind == Quantifier::Forall {
            return Ok(self.pi(name, domain, body));
        }
        if kind == Quantifier::StrictForall {
            return Ok(self.binder(name, domain, body, BinderInfo::StrictImplicit, false));
        }
        let exists = self.witness_const("Exists", kind)?;
        let predicate = self.binder(name, domain, body, BinderInfo::Default, true);
        Ok(self.apply(exists, &[domain, predicate]))
    }

    // Recurse on b. Addition starts at a and takes successors.
    // Multiplication starts at zero and adds a at each step.
    pub(super) fn nat_operation(
        &mut self,
        nat: UnaryIds,
        one: LevelId,
        add: Option<ExprId>,
    ) -> Result<ExprId> {
        let name = self.path(if add.is_some() { "Nat.mul" } else { "Nat.add" })?;
        let rec = self.path("Nat.rec")?;
        let [a, b, k, ih] = ["a", "b", "k", "ih"].map(|s| self.name(NameId(0), s));
        let rec = self.node(Expr::Const(rec, Box::new([one])));
        let x = self.node(Expr::BVar(1));
        let y = self.node(Expr::BVar(0));
        let motive = self.binder(k, nat.data, nat.data, BinderInfo::Default, true);
        let (base, step) = if let Some(add) = add {
            // Inside a, b, k, ih, the outer a has de Bruijn index 3.
            let outer = self.node(Expr::BVar(3));
            (nat.zero, self.apply(add, &[y, outer]))
        } else {
            (x, self.apply(nat.succ, &[y]))
        };
        let step = self.binder(ih, nat.data, step, BinderInfo::Default, true);
        let step = self.binder(k, nat.data, step, BinderInfo::Default, true);
        let value = self.apply(rec, &[motive, base, step, y]);
        let value = self.binder(b, nat.data, value, BinderInfo::Default, true);
        let value = self.binder(a, nat.data, value, BinderInfo::Default, true);
        let ty = self.nat_binary_type(nat.data);
        self.declare(
            name,
            vec![],
            ty,
            Kind::Definition {
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
                all: vec![name],
            },
        )?;
        Ok(self.node(Expr::Const(name, Box::new([]))))
    }
}
