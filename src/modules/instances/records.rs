//! Match a contract against a theorem before expanding program methods.
//! The proof binds its types and operations. Value arguments and named
//! premises are supplied by the caller in declaration order.
use super::*;
use crate::modules::{ReadMethod, ReadReceiver};
use crate::parser::{Clause, Exact, ExactArg};
mod arguments;

pub(crate) enum ReadValue {
    Carrier,
    Item(TypeName),
    Int,
    Bool,
}

impl ReadValue {
    fn domain(&self) -> Domain {
        match self {
            Self::Carrier => Domain::Carrier,
            Self::Item(ty) => Domain::scalar(ty).unwrap_or(Domain::Item),
            Self::Int => Domain::Int,
            Self::Bool => Domain::Bool,
        }
    }
}

pub(crate) struct ReadClaim<'a> {
    pub arguments: Vec<(&'a str, usize, ReadValue)>,
    pub premises: Vec<usize>,
    pub instances: Vec<(usize, usize)>,
}

// The same dot syntax can resolve to two different impls in one goal.
// Check each projection from the theorem on its own actual receiver.
#[derive(Default)]
struct Projections {
    expected: HashMap<String, ReadMethod>,
    actual: HashMap<String, ReadMethod>,
}

impl Projections {
    fn check(&self, source: &ProofPath, head: &ProofPath, tail: &[ProofPath]) -> Result<bool> {
        let Some(expected) = self.expected.get(&source.text) else {
            return Ok(false);
        };
        let (_, method) = source.text.split_once("::").context("missing operation")?;
        ensure!(
            head.text == format!("#read::{method}"),
            "different operations"
        );
        let base = tail
            .first()
            .filter(|p| p.arity == 0)
            .and_then(|p| p.text.strip_prefix("#arg:"))
            .context("expected a record parameter")?;
        ensure!(
            self.actual.get(&format!("{base}::{method}")) == Some(expected),
            "method {method} differs from the selected trait operation"
        );
        Ok(true)
    }
}

fn check_read_calls(nodes: &[(Expr<'_>, Position)]) -> Result<()> {
    for (node, _) in nodes {
        match node {
            Expr::Call {
                dotted: false,
                name,
                ..
            } => {
                bail!("expected a dot call to a trait operation, found {name}")
            }
            Expr::Logical { rhs, .. } => check_read_calls(&rhs.expression)?,
            Expr::Implies(rhs) => check_read_calls(rhs)?,
            Expr::Exists { domain, goal, .. } => {
                check_read_calls(domain)?;
                check_read_calls(goal)?;
            }
            _ => (),
        }
    }
    Ok(())
}

struct Selection {
    instances: Vec<(usize, usize)>,
    projections: Projections,
    methods: HashMap<String, Operation>,
    items: HashMap<String, TypeName>,
}

impl Project<'_> {
    // All values of one carrier must have the same nominal type. A named
    // instance adds a bound to a carrier without consuming a value argument.
    fn select_read_bounds(
        &self,
        caller: usize,
        f: &Function<'_>,
        exact: &Exact<'_>,
        carriers: &[&str],
        bounds: &[(&str, &str, TraitId)],
        binders: &[(&str, &[ProofPath])],
    ) -> Result<Selection> {
        let mut instances = vec![];
        let mut projections = Projections::default();
        let mut methods = HashMap::new();
        let mut items = HashMap::new();
        for &carrier in carriers {
            ensure!(
                bounds.iter().any(|&(_, c, _)| c == carrier),
                "expected a read-only trait bound on {carrier}"
            );
            let mut receivers = vec![];
            for ((formal, ty), actual) in binders.iter().copied().zip(&exact.arguments) {
                if !matches!(ty, [p] if p.arity == 0 && p.text == carrier) {
                    continue;
                }
                let ExactArg::Value(nodes) = actual else {
                    bail!("expected a value parameter for {formal}");
                };
                let [(Expr::Name(base), _)] = nodes.as_slice() else {
                    bail!("expected a record parameter for {formal}");
                };
                let param = f
                    .parameters
                    .iter()
                    .find(|p| p.name == base)
                    .with_context(|| format!("unknown parameter {base}"))?;
                let ty = param.ty.as_ref().context("missing receiver type")?;
                let receiver = self
                    .with_receiver(&ReadReceiver::proof(caller, f, ty), exact.pos, Ok)
                    .map_err(|e| anyhow::anyhow!(e.message))?;
                ensure!(
                    matches!(self.nominal_item(&receiver), Some(Item::Struct(..))),
                    "expected a record for Self"
                );
                if let Some((_, _, first)) = receivers.first() {
                    ensure!(
                        *first == receiver,
                        "expected the same record type for every Self argument"
                    );
                }
                receivers.push((param.name, ty, receiver));
            }
            let (_, ty, _) = receivers
                .first()
                .with_context(|| format!("expected a record parameter for {carrier}"))?;
            for &(instance, _, id) in bounds.iter().filter(|&&(_, c, _)| c == carrier) {
                let required = self.validate_algebraic(id)?;
                ensure!(required.contains(&id), "expected a read-only trait");
                let selected = self
                    .law_methods(ReadReceiver::proof(caller, f, ty), id, &required, exact.pos)
                    .map_err(|e| anyhow::anyhow!(e.message))?;
                instances.extend(selected.instances);
                let item = selected.item.as_ref().and_then(Domain::scalar);
                if let Some(ty) = selected.item {
                    items.insert(format!("{instance}::Item"), ty);
                }
                for target in selected.definitions {
                    let (_, method) = self.function(target.definition);
                    projections
                        .expected
                        .insert(format!("{instance}::{}", method.name), target);
                }
                for method in self.algebra(id)?.methods {
                    for &(base, ty, _) in &receivers {
                        let key = format!("{base}::{}", method.name);
                        let mut op =
                            observation(method).context("expected a read-only operation")?;
                        if let Some(item) = item {
                            for d in op.inputs.iter_mut().chain([&mut op.output]) {
                                if *d == Domain::Item {
                                    *d = item;
                                }
                            }
                        }
                        if let Ok(actual) = self.read_method_target(
                            ReadReceiver::proof(caller, f, ty),
                            method.name,
                            op.inputs.len() - 1,
                            exact.pos,
                        ) {
                            projections.actual.insert(key.clone(), actual);
                        }
                        methods.insert(key, op);
                    }
                }
            }
        }
        Ok(Selection {
            instances,
            projections,
            methods,
            items,
        })
    }

    pub(crate) fn match_read_claim<'a>(
        &self,
        owner: usize,
        claim: &Claim<'a>,
        caller: usize,
        exact: &Exact<'_>,
        f: &Function<'_>,
    ) -> Result<ReadClaim<'a>> {
        ensure!(
            !claim.generics.is_empty() && claim.implicit.is_empty(),
            "expected generic records and explicit theorem arguments"
        );
        let mut bounds = vec![];
        let mut binders = vec![];
        for (formal, ty) in &claim.binders {
            if let Some(path) = ty.first().and_then(ProofPath::instance_trait) {
                let [_, base] = ty.as_slice() else {
                    bail!("expected a bound on a generic record")
                };
                let carrier = base.text.as_str();
                ensure!(
                    base.arity == 0 && claim.generics.contains(&carrier),
                    "expected a bound on a generic record"
                );
                bounds.push((*formal, carrier, self.proof_trait(owner, path, exact.pos)?));
            } else {
                binders.push((*formal, ty.as_slice()));
            }
        }
        ensure!(
            binders.len() == exact.arguments.len(),
            "expected {} arguments, got {}",
            binders.len(),
            exact.arguments.len()
        );
        let selection =
            self.select_read_bounds(caller, f, exact, &claim.generics, &bounds, &binders)?;
        let mut vars = HashMap::new();
        for p in &f.parameters {
            if let Some(domain) = p.ty.as_ref().and_then(Domain::scalar) {
                vars.insert(p.name, (domain, format!("#arg:{}", p.name)));
            }
        }
        let mut arguments = vec![];
        let mut premises = vec![];
        for (slot, ((formal, ty), actual)) in
            binders.iter().copied().zip(&exact.arguments).enumerate()
        {
            let value = match ty {
                [p] if p.arity == 0 && claim.generics.contains(&p.text.as_str()) => {
                    ReadValue::Carrier
                }
                [p] if p.arity == 0 && selection.items.contains_key(&p.text) => {
                    ReadValue::Item(selection.items[&p.text].clone())
                }
                [p] if p.arity == 0 && p.text == "Int" => ReadValue::Int,
                [p] if p.arity == 0 && p.text == "Bool" => ReadValue::Bool,
                _ => {
                    let ExactArg::Premise(slot) = actual else {
                        bail!("expected a named premise for {formal}");
                    };
                    premises.push(*slot);
                    continue;
                }
            };
            let ExactArg::Value(nodes) = actual else {
                bail!("expected a value parameter for {formal}");
            };
            if let [(Expr::Name(base), _)] = nodes.as_slice()
                && !matches!(base.as_str(), "true" | "false" | "i64::MAX" | "i64::MIN")
            {
                let param = f
                    .parameters
                    .iter()
                    .find(|p| p.name == base)
                    .with_context(|| format!("unknown parameter {base}"))?;
                let domain = value.domain();
                let declared = param.ty.as_ref().context("missing argument type")?;
                let valid = match &value {
                    ReadValue::Carrier => true,
                    ReadValue::Item(item) => {
                        let resolve = |t| {
                            self.with_receiver(&ReadReceiver::proof(caller, f, t), exact.pos, Ok)
                                .map_err(|e| anyhow::anyhow!(e.message))
                        };
                        resolve(declared)? == resolve(item)?
                    }
                    _ => Domain::scalar(declared) == Some(domain),
                };
                ensure!(valid, "invalid argument {base} for law parameter {formal}");
                vars.entry(param.name)
                    .or_insert((domain, format!("#arg:{base}")));
            }
            arguments.push((formal, slot, value));
        }
        selection.check_clauses(claim, f, exact, &arguments, &binders, vars)?;
        Ok(ReadClaim {
            arguments,
            premises,
            instances: selection.instances,
        })
    }
}

impl Selection {
    fn check_clauses(
        &self,
        claim: &Claim<'_>,
        f: &Function<'_>,
        exact: &Exact<'_>,
        arguments: &[(&str, usize, ReadValue)],
        binders: &[(&str, &[ProofPath])],
        vars: HashMap<&str, (Domain, String)>,
    ) -> Result<()> {
        let mut names = HashMap::new();
        let forwards = HashMap::new();
        let translate = |nodes: &[(Expr<'_>, Position)], vars: &HashMap<_, _>, goal| {
            check_read_calls(nodes)?;
            law_proposition(nodes, &self.methods, &forwards, vars, "#read", 0, goal)
        };
        let mut values = arguments::Values::default();
        for (formal, slot, value) in arguments {
            let ExactArg::Value(nodes) = &exact.arguments[*slot] else {
                unreachable!()
            };
            let parts = match translate(nodes, &vars, LawGoal::Argument(value.domain())) {
                Ok(parts) => parts,
                Err(e) if arguments::supported(nodes) => values
                    .bind(nodes, value.domain())
                    .with_context(|| format!("invalid argument for law parameter {formal}: {e}"))?,
                Err(e) => {
                    return Err(e)
                        .with_context(|| format!("invalid argument for law parameter {formal}"));
                }
            };
            names.insert(*formal, parts);
        }
        let mut vars = vars;
        vars.extend(values.variables());
        let check = |clause: &Clause<'_>, expected: &[ProofPath]| -> Result<()> {
            ensure!(clause.quantifier.is_none(), "expected a plain proposition");
            let found = translate(
                &values.abstract_arguments(&clause.goal),
                &vars,
                LawGoal::Proposition,
            )?;
            ensure!(
                same_proposition(expected, &found, &names, &self.projections)?,
                "different propositions"
            );
            Ok(())
        };
        for ((formal, expected), actual) in binders.iter().copied().zip(&exact.arguments) {
            if let ExactArg::Premise(i) = actual {
                check(&f.contract.requires[*i], expected)
                    .with_context(|| format!("premise {formal} does not match"))?;
            }
        }
        check(&f.contract.ensures[0], &claim.conclusion)
            .context("conclusion does not match the goal")?;
        Ok(())
    }
}

fn same_proposition(
    expected: &[ProofPath],
    found: &[ProofPath],
    names: &HashMap<&str, Vec<ProofPath>>,
    projections: &Projections,
) -> Result<bool> {
    // Both sides are prefix trees. Count the siblings still waiting outside
    // each binder so a renamed index is visible only in its own body.
    let mut source = expected.iter();
    let mut actual = found.iter();
    let mut pending = 1;
    let mut indices: Vec<(usize, &str, &str)> = Vec::new();
    while let Some(p) = source.next() {
        if pending == 0 {
            return Ok(false);
        }
        pending -= 1;
        let bound = indices
            .iter()
            .rev()
            .find(|(_, n, _)| *n == p.text)
            .map(|&(_, _, n)| n);
        if p.arity == 0
            && bound.is_none()
            && let Some(value) = names.get(p.text.as_str())
        {
            for arg in value {
                if !actual
                    .next()
                    .is_some_and(|q| q.arity == arg.arity && q.text == arg.text)
                {
                    return Ok(false);
                }
            }
            while indices.last().is_some_and(|&(end, _, _)| end == pending) {
                indices.pop();
            }
            continue;
        }
        let Some(mut q) = actual.next() else {
            return Ok(false);
        };
        // A mathematical integer literal can omit the explicit Nat cast.
        if q.text == "Int::ofNat"
            && q.arity == 1
            && p.arity == 0
            && p.text.bytes().all(|b| b.is_ascii_digit())
        {
            let Some(number) = actual.next() else {
                return Ok(false);
            };
            q = number;
        }
        if q.arity != p.arity {
            return Ok(false);
        }
        if p.is_quantifier() {
            // Read-only laws currently bind only integer indices.
            if q.text != p.text || p.arity != 3 {
                return Ok(false);
            }
            let (Some(a), Some(b)) = (source.next(), actual.next()) else {
                return Ok(false);
            };
            if a.arity != 0
                || b.arity != 0
                || ![source.next(), actual.next()]
                    .iter()
                    .all(|t| t.is_some_and(|t| t.text == "Int" && t.arity == 0))
            {
                return Ok(false);
            }
            indices.push((pending, a.text.as_str(), b.text.as_str()));
            pending += 1;
            continue;
        }
        pending += p.arity;
        // The proof parser leaves unary minus on a numeral for elaboration.
        // A read-only law always emits the integer constructor and its Nat.
        if p.text == "#neg" && q.text == "Int::negOfNat" {
            continue;
        }
        if !projections.check(p, q, actual.as_slice())?
            && q.text != bound.filter(|_| p.arity == 0).unwrap_or(&p.text)
        {
            return Ok(false);
        }
        while indices.last().is_some_and(|&(end, _, _)| end == pending) {
            indices.pop();
        }
    }
    Ok(pending == 0 && actual.next().is_none())
}
