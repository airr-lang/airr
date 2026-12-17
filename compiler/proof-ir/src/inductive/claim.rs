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
    generics: &[&str],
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
        for part in domain {
            ensure!(
                matches!(part.text.as_str(), "Nat" | "Int" | "Real")
                    || part.is_domain_marker()
                    || generics.contains(&part.text.as_str()),
                "unknown quantifier domain {}",
                part.text
            );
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
        let kind = if head.text == ProofPath::FORALL {
            Quantifier::Forall
        } else {
            Quantifier::Exists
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
            let set = b.set_const("Set")?;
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
        let arithmetic = needs(ProofPath::uses_arithmetic_library);
        let embedded = items.iter().any(|(_, c)| c.uses_embedded_library());
        let (mut b, nat, eq, refl) = if embedded {
            // Each suffix continues the indices of the preceding export.
            // The kernel checks the actual dependencies of the final proof.
            let mut b = if needs(ProofPath::uses_real_library) {
                let env = library.context("Real requires a Mathlib import (use mathlib::Real)")?;
                Builder {
                    library_terms: env.exprs.len(),
                    names: env.names.clone(),
                    levels: env.levels.clone(),
                    exprs: env.exprs.clone(),
                    declarations: env.declarations.clone(),
                    groups: env.groups.clone(),
                }
            } else if arithmetic || needs(ProofPath::uses_classical_library) {
                use std::io::Read;
                let numbers: &[u8] = if arithmetic {
                    include_bytes!("integers.ndjson")
                } else {
                    &[]
                };
                let integer_order: &[u8] = if needs(ProofPath::uses_integer_order_library)
                    || items.iter().any(|(_, c)| {
                        c.uses_order()
                            && c.terms().any(|p| p.text == "Int" || p.is_integer_literal_head())
                    })
                {
                    include_bytes!("integer_order.ndjson")
                } else {
                    &[]
                };
                let inequalities: &[u8] = if !integer_order.is_empty()
                    || needs(ProofPath::uses_inequality_library)
                {
                    include_bytes!("inequalities.ndjson")
                } else {
                    &[]
                };
                let counting: &[u8] = if !inequalities.is_empty()
                    || needs(ProofPath::uses_counting_library)
                {
                    include_bytes!("counting.ndjson")
                } else {
                    &[]
                };
                let naturals: &[u8] = if !counting.is_empty()
                    || needs(ProofPath::uses_natural_library)
                {
                    include_bytes!("naturals.ndjson")
                } else {
                    &[]
                };
                let distrib: &[u8] = if !naturals.is_empty() || needs(|p| p.text == "Int::mul_add")
                {
                    include_bytes!("distributivity.ndjson")
                } else {
                    &[]
                };
                let data = include_bytes!("order.ndjson")
                    .as_slice()
                    .chain(include_bytes!("classical.ndjson").as_slice())
                    .chain(numbers)
                    .chain(distrib)
                    .chain(naturals)
                    .chain(counting)
                    .chain(inequalities)
                    .chain(integer_order);
                Builder::from(Pending::read(data)?)
            } else {
                Builder::from(Pending::order_library()?)
            };
            let mut find = |s: &str| {
                let name = b.path(s)?;
                ensure!(b.declarations.contains_key(&name), "missing proof library declaration {s}");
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
            b.nat_fold(name, fold, nat, one, add, mul)?;
        }
        let prop = b.node(Expr::Sort(LevelId(0)));

        let sort = b.node(Expr::Sort(one));
        let mut generic = HashSet::new();
        for (i, (path, claim)) in items.iter().enumerate() {
            let name = b.path(path)?;
            let mut telescope = vec![];
            let mut locals = IndexMap::new();
            for &param in &claim.generics {
                generic.insert(name);
                locals.insert(param.to_owned(), telescope.len());
                telescope.push((b.name(NameId(0), param), sort));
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
                    let ty = scope
                        .iter()
                        .rev()
                        .flatten()
                        .find(|(s, _)| *s == part.text)
                        .map(|(_, ty)| *ty)
                        .or_else(|| locals.get(&part.text).map(|&i| telescope[i].1));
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
                    } else if let Some(path) = token.nat_fold() {
                        ensure!(
                            folds.contains_key(path) && token.arity == 1,
                            "expected a unary Nat definition"
                        );
                        let name = b.path(path)?;
                        b.node(Expr::Const(name, Box::new([])))
                    } else {
                        match text {
                            "Nat" => nat.data,
                            "Int" => integers.context("missing Int library")?.0,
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
                    &claim.generics,
                    &|b, atom, scope| {
                        if let Some(id) =
                            b.typed_relation(atom, locals, telescope, scope, nat.data, eq)?
                        {
                            return Ok(id);
                        }
                        if (atom[0].subtype_set().is_some()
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
                let ty = proposition(&mut b, domain, &locals, &telescope)?;
                let idx = locals.len();
                ensure!(
                    locals.insert(key.to_string(), idx).is_none(),
                    "duplicate binder {key}"
                );
                telescope.push((b.name(NameId(0), key), ty));
            }
            let mut ty = proposition(&mut b, &claim.conclusion, &locals, &telescope)?;
            let mut body = match &claim.evidence {
                ClaimEvidence::Term(parts)
                    if claim.generics.len() <= 1
                        && !claim.uses_order()
                        && !claim.terms().any(|p| {
                            p.uses_arithmetic_library()
                                || p.text == ProofPath::SET
                                || p.text == ProofPath::PRODUCT
                                || p.text == ProofPath::FUNCTION
                                || p.subtype_set().is_some()
                                || p.is_pair_term()
                        })
                        && !parts.iter().any(ProofPath::is_logic_rule) =>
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
            for (key, domain) in telescope.into_iter().rev() {
                ty = b.pi(key, domain, ty);
                body = body.map(|value| b.binder(key, domain, value, BinderInfo::Default, true));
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
            b.declare(name, vec![], ty, kind)?;
        }
        Ok(b.pending())
    }
}

impl Builder {
    pub(super) fn is_int(&self, id: ExprId) -> bool {
        matches!(self.exprs[id.0], Expr::Const(name, _)
            if matches!(&self.names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Int"))
    }

    // All supported data carriers live in Sort 1.
    pub(super) fn exists_const(&mut self, path: &str) -> Result<ExprId> {
        let name = self.path(path)?;
        let one = self
            .levels
            .iter()
            .position(|l| matches!(l, Level::Succ(LevelId(0))))
            .context("missing Type universe")?;
        Ok(self.node(Expr::Const(name, Box::new([LevelId(one)]))))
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
        let exists = self.exists_const("Exists")?;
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
        let ty = self.pi(b, nat.data, nat.data);
        let ty = self.pi(a, nat.data, ty);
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
