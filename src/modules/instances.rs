//! An algebraic instance is a telescope of operations followed by
//! evidence of their laws. The same operations occur in every law and in
//! the result. Projections are ordinary And eliminations in the proof IR.
mod hierarchy;
mod operations;
mod records;
mod synthesis;
pub(crate) use records::ReadValue;
use synthesis::Carrier;

use hierarchy::Algebra;

use super::{Item, Project, TraitId};
use crate::diagnostic::Position;
use crate::parser::{Access, Expr, Function, Trait, TraitMethod, TypeName};
use crate::value::Operator;
use airr_proof_ir::{Claim, ProofPath, ProofSource};
use anyhow::{Context, Result, bail, ensure};
use std::collections::HashMap;

fn static_operations(tr: &Trait<'_>) -> bool {
    !tr.methods.is_empty()
        && tr
            .methods
            .iter()
            .all(|m| m.function.parameters.iter().all(|p| p.name != "self"))
}

// The receiver is the first argument of the proof operation. Its scalar
// arguments follow in declaration order, irrespective of override names.
fn observation(f: &Function<'_>) -> Option<Operation> {
    let (p, args) = f.parameters.split_first()?;
    if p.name != "self"
        || !p.reference
        || p.mutable
        || p.default.is_some()
        || f.is_generic()
        || f.is_async
        || f.infer_raises
        || f.raises.is_some()
        || !matches!(&p.ty, Some(TypeName::Named(n)) if n == "Self")
        || args.is_empty() && !f.contract.requires.is_empty()
    {
        return None;
    }
    let mut inputs = vec![Domain::Carrier];
    for arg in args {
        if arg.reference || arg.mutable || arg.default.is_some() || arg.name == "self" {
            return None;
        }
        inputs.push(Domain::scalar(arg.ty.as_ref()?)?);
    }
    Some(Operation {
        inputs,
        output: Domain::scalar(f.returns.as_ref()?)?,
        borrowed: true,
    })
}

fn read_operation(m: &TraitMethod<'_>) -> bool {
    (!m.provided || m.function.contract.active()) && observation(&m.function).is_some()
}

fn observations(tr: &Trait<'_>) -> bool {
    !tr.methods.is_empty() && tr.methods.iter().all(read_operation)
}

// Expose the borrowed comparison to generic proof clients with both
// operands in the carrier. Runtime verification also checks trait identity.
fn borrowed_equality(f: &Function<'_>) -> bool {
    f.name == "beq"
        && !f.is_generic()
        && !f.is_async
        && !f.const_only
        && !f.allow_panic
        && !f.infer_raises
        && f.raises.is_none()
        && !f.contract.active()
        && matches!(&f.parameters[..], [a, b] if a.name == "self" && b.name != "self")
        && f.parameters.iter().all(|p| {
            p.reference
                && !p.mutable
                && p.default.is_none()
                && matches!(&p.ty, Some(TypeName::Named(n)) if n == "Self")
        })
        && matches!(&f.returns, Some(TypeName::Named(n)) if n == "bool")
}

pub(crate) fn algebraic(tr: &Trait<'_>) -> bool {
    !tr.parents.is_empty()
        || (static_operations(tr) && (!tr.laws.is_empty() || uses_uint64(tr)))
        || (!tr.laws.is_empty() && observations(tr))
}

pub(super) fn uses_uint64(tr: &Trait<'_>) -> bool {
    tr.methods.iter().any(|m| {
        let f = &m.function;
        f.returns
            .iter()
            .chain(f.parameters.iter().filter_map(|p| p.ty.as_ref()))
            .any(|t| matches!(t, TypeName::Named(s) if s == "UInt64"))
    })
}

fn part(text: &str, arity: usize, token: usize) -> ProofPath {
    ProofPath {
        text: text.into(),
        token,
        arity,
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Domain {
    Carrier,
    Item,
    Nat,
    Int,
    Bool,
    Prop,
    UInt64,
}

impl Domain {
    fn scalar(ty: &TypeName) -> Option<Self> {
        match ty {
            TypeName::Named(s) if s == "i64" => Some(Self::Int),
            TypeName::Named(s) if s == "bool" => Some(Self::Bool),
            TypeName::Named(s) if s == "Self::Item" => Some(Self::Item),
            _ => None,
        }
    }

    fn parse(ty: Option<&TypeName>, method: &str) -> Result<Self> {
        match ty {
            Some(TypeName::Named(s)) if s == "Self" => Ok(Self::Carrier),
            Some(TypeName::Named(s)) if s == "Nat" => Ok(Self::Nat),
            Some(TypeName::Named(s)) if s == "Int" => Ok(Self::Int),
            Some(TypeName::Named(s)) if s == "bool" => Ok(Self::Bool),
            Some(TypeName::Named(s)) if s == "UInt64" => Ok(Self::UInt64),
            _ => bail!("expected Self, Nat, Int, UInt64 or bool in {method}"),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Carrier => "Self",
            Self::Item => "Self::Item",
            Self::Nat => "Nat",
            Self::Int => "Int",
            Self::Bool => "Bool",
            Self::Prop => "Prop",
            Self::UInt64 => "UInt64",
        }
    }

    fn emit(
        self,
        carrier: &[ProofPath],
        item: Option<&str>,
        token: usize,
        out: &mut Vec<ProofPath>,
    ) -> Result<()> {
        match self {
            Self::Carrier => out.extend_from_slice(carrier),
            Self::Item => out.push(part(
                item.context("missing associated type Item")?,
                0,
                token,
            )),
            _ => out.push(part(self.name(), 0, token)),
        }
        Ok(())
    }
}

fn parameter_types(f: &Function<'_>, borrowed: bool) -> Result<Vec<Domain>> {
    ensure!(
        !f.is_generic() && !f.is_async && !f.infer_raises && f.raises.is_none(),
        "expected a plain signature for {}",
        f.name
    );
    f.parameters
        .iter()
        .map(|p| {
            ensure!(
                !p.mutable && !p.reference && p.default.is_none() && p.name != "self",
                "expected a by-value parameter in {}",
                f.name
            );
            if borrowed && let Some(scalar) = p.ty.as_ref().and_then(Domain::scalar) {
                return Ok(scalar);
            }
            Domain::parse(p.ty.as_ref(), f.name)
        })
        .collect()
}

struct Operation {
    inputs: Vec<Domain>,
    output: Domain,
    borrowed: bool,
}

impl Operation {
    fn is_operator(&self, inputs: &[Domain]) -> bool {
        self.inputs == inputs && self.output == Domain::Carrier
    }
}

fn operation_signature(f: &Function<'_>) -> Result<Operation> {
    if borrowed_equality(f) {
        return Ok(Operation {
            inputs: vec![Domain::Carrier; 2],
            output: Domain::Bool,
            borrowed: true,
        });
    }
    if let Some(op) = observation(f) {
        return Ok(op);
    }
    let inputs = parameter_types(f, false)?;
    ensure!(
        inputs.len() <= 2,
        "expected a constant, unary or binary operation for {}",
        f.name
    );
    Ok(Operation {
        inputs,
        output: Domain::parse(f.returns.as_ref(), f.name)?,
        borrowed: false,
    })
}

// Validate the exact proposition used by the executable verifier. Checking
// only reflexivity would allow an implementation that always returns true.
pub(crate) fn equality_schema(tr: &Trait<'_>) -> bool {
    let ([m], [law]) = (&tr.methods[..], &tr.laws[..]) else {
        return false;
    };
    let ([a, b], [clause]) = (&law.parameters[..], &law.contract.ensures[..]) else {
        return false;
    };
    if m.provided
        || !borrowed_equality(&m.function)
        || !tr.parameters.is_empty()
        || !tr.parents.is_empty()
        || !tr.associated.is_empty()
        || law.name != "eq_iff"
        || law.allow_panic
        || law.returns.is_some()
        || !law.contract.requires.is_empty()
        || a.name == b.name
        || parameter_types(law, true).ok().as_deref() != Some(&[Domain::Carrier; 2])
    {
        return false;
    }
    let Ok(operation) = operation_signature(&m.function) else {
        return false;
    };
    let methods = HashMap::from([("beq", operation)]);
    let vars = HashMap::from([
        (a.name, (Domain::Carrier, "x".to_owned())),
        (b.name, (Domain::Carrier, "y".to_owned())),
    ]);
    let Ok(goal) = law_equation(clause, &methods, &HashMap::new(), &vars, "E", 0) else {
        return false;
    };
    goal.iter().map(|p| (p.text.as_str(), p.arity)).eq([
        ("<=>", 2),
        ("==", 2),
        ("E::beq", 2),
        ("x", 0),
        ("y", 0),
        ("Bool::true", 0),
        ("==", 2),
        ("x", 0),
        ("y", 0),
    ])
}

// Every result has type Self. Only natCast consumes a natural number.
const OPERATIONS: [(&str, &str, &[Domain]); 5] = [
    ("*", "mul", &[Domain::Carrier; 2]),
    ("+", "add", &[Domain::Carrier; 2]),
    ("0", "zero", &[]),
    ("1", "one", &[]),
    (ProofPath::CAST_LITERAL, "natCast", &[Domain::Nat]),
];

// Numerals, + and * get their type from the enclosing argument or equation.
struct LawTerm {
    domain: Option<Domain>,
    parts: Vec<ProofPath>,
}

impl LawTerm {
    fn proposition(self, token: usize) -> Result<Vec<ProofPath>> {
        match self.domain {
            Some(Domain::Prop) => Ok(self.parts),
            Some(Domain::Bool) => {
                let mut out = vec![part("==", 2, token)];
                out.extend(self.parts);
                out.push(part("Bool::true", 0, token));
                Ok(out)
            }
            _ => bail!("expected a proposition in a read-only law"),
        }
    }
}

// Check the operation domains even for an unused trait. A law never
// executes arbitrary program code.
fn law_type(
    law: &Function<'_>,
    methods: &HashMap<&str, Operation>,
    forwards: &HashMap<&str, operations::Forward<'_>>,
    instance: &str,
    carrier: &[ProofPath],
    item: Option<&str>,
    token: usize,
) -> Result<Vec<ProofPath>> {
    let contract = &law.contract;
    let [clause] = contract.ensures.as_slice() else {
        bail!("expected one equation")
    };
    ensure!(
        law.returns.is_none(),
        "expected a law without a return value"
    );
    let mut vars = HashMap::new();
    let mut ty = vec![];
    let borrowed = methods.values().any(|op| op.borrowed);
    for (param, domain) in law.parameters.iter().zip(parameter_types(law, borrowed)?) {
        // Quantified names must not capture the theorem's parameters.
        let name = format!("{instance}::{}::{}", law.name, param.name);
        ty.extend([ProofPath::forall(token), part(&name, 0, token)]);
        domain.emit(carrier, item, token, &mut ty)?;
        ensure!(
            vars.insert(param.name, (domain, name)).is_none(),
            "duplicate law parameter"
        );
    }
    let equation =
        |c: &crate::parser::Clause<'_>| law_equation(c, methods, forwards, &vars, instance, token);
    for premise in &contract.requires {
        ty.push(part(ProofPath::IMPLIES, 2, token));
        ty.extend(equation(premise).context("invalid law premise")?);
    }
    ty.extend(equation(clause)?);
    Ok(ty)
}

fn law_equation(
    clause: &crate::parser::Clause<'_>,
    methods: &HashMap<&str, Operation>,
    forwards: &HashMap<&str, operations::Forward<'_>>,
    vars: &HashMap<&str, (Domain, String)>,
    instance: &str,
    token: usize,
) -> Result<Vec<ProofPath>> {
    ensure!(
        clause.quantifier.is_none() && clause.apply.is_none() && clause.search.is_none(),
        "expected a plain equation"
    );
    law_proposition(
        &clause.goal,
        methods,
        forwards,
        vars,
        instance,
        token,
        LawGoal::Proposition,
    )
}

enum LawGoal<'a> {
    Proposition,
    Range(&'a str),
    Argument(Domain),
}

fn law_proposition<K: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    nodes: &[(Expr<'_>, Position)],
    methods: &HashMap<K, Operation>,
    forwards: &HashMap<&str, operations::Forward<'_>>,
    vars: &HashMap<&str, (Domain, String)>,
    instance: &str,
    token: usize,
    goal: LawGoal<'_>,
) -> Result<Vec<ProofPath>> {
    let borrowed = methods.values().any(|op| op.borrowed);
    let terms = if matches!(goal, LawGoal::Range(_)) {
        let Some(((Expr::Range, _), terms)) = nodes.split_last() else {
            bail!("expected an index range in a read-only law")
        };
        terms
    } else if borrowed {
        nodes
    } else {
        let Some(((Expr::Binary(Operator::Eq), _), terms)) = nodes.split_last() else {
            bail!("expected an equality")
        };
        terms
    };
    let specialize = |symbol: &str| -> Result<ProofPath> {
        let &(_, method, inputs) = OPERATIONS
            .iter()
            .find(|&&(op, _, _)| ProofPath::operator_key(symbol) == op)
            .context("unknown algebraic operation")?;
        ensure!(
            methods.get(method).is_some_and(|op| op.is_operator(inputs)),
            "expected Self::{method}({}) for {symbol}",
            inputs
                .iter()
                .map(|d| d.name())
                .collect::<Vec<_>>()
                .join(", ")
        );
        Ok(part(&format!("{instance}::{method}"), inputs.len(), token))
    };
    let check = |term: LawTerm, expected: Option<Domain>| -> Result<Vec<ProofPath>> {
        match (term.domain, expected) {
            (None, Some(Domain::Carrier)) => {
                let mut out = Vec::with_capacity(term.parts.len());
                for p in term.parts {
                    out.push(specialize(&p.text)?);
                    if ProofPath::operator_key(&p.text) == ProofPath::CAST_LITERAL {
                        out.push(p);
                    }
                }
                return Ok(out);
            }
            (None, Some(Domain::Int)) if borrowed && term.parts.len() == 1 => {
                let mut out = vec![part("Int::ofNat", 1, token)];
                out.extend(term.parts);
                return Ok(out);
            }
            (None, Some(Domain::Nat) | None) => {}
            _ => ensure!(term.domain == expected, "type mismatch in algebraic law"),
        }
        Ok(term.parts)
    };
    // At runtime an equality yields bool. In the proof language it is a
    // proposition, so b == (n == 0) means (b == Bool::true) <-> (n == 0).
    let equation = |left: LawTerm, right: LawTerm, iff: bool| -> Result<Vec<ProofPath>> {
        let proposition = iff || [left.domain, right.domain].contains(&Some(Domain::Prop));
        let domain = left.domain.or(right.domain);
        let mut ty = vec![part(if proposition { "<=>" } else { "==" }, 2, token)];
        for side in [left, right] {
            if proposition {
                ty.extend(side.proposition(token)?);
            } else {
                ty.extend(check(side, domain).context("expected two sides of the same type")?);
            }
        }
        Ok(ty)
    };
    let mut stack: Vec<LawTerm> = vec![];
    for (node, _) in terms {
        let (domain, parts) = match node {
            Expr::Name(n) if matches!(n.as_str(), "true" | "false") => (
                Some(Domain::Bool),
                vec![part(&format!("Bool::{n}"), 0, token)],
            ),
            Expr::Name(n) if borrowed && matches!(n.as_str(), "i64::MIN" | "i64::MAX") => {
                let (ctor, index) = if n == "i64::MIN" {
                    ("Int::negOfNat", i64::MIN.unsigned_abs())
                } else {
                    ("Int::ofNat", i64::MAX as u64)
                };
                (
                    Some(Domain::Int),
                    vec![part(ctor, 1, token), part(&index.to_string(), 0, token)],
                )
            }
            Expr::Name(n) => {
                let (domain, name) = vars
                    .get(n.as_str())
                    .with_context(|| format!("unknown law variable {n}"))?;
                (Some(*domain), vec![part(name, 0, token)])
            }
            Expr::Number {
                digits,
                negative: false,
            } if digits.bytes().all(|b| b.is_ascii_digit()) => (None, vec![part(digits, 0, token)]),
            Expr::Number {
                digits,
                negative: true,
            } if borrowed => {
                let n = digits.replace('_', "").parse::<u64>()?;
                (
                    Some(Domain::Int),
                    vec![
                        part("Int::negOfNat", 1, token),
                        part(&n.to_string(), 0, token),
                    ],
                )
            }
            Expr::Callee { .. } | Expr::ArgumentValue(_) => continue,
            Expr::Binary(Operator::Eq) | Expr::Iff if borrowed => {
                let right = stack.pop().context("missing right operand")?;
                let left = stack.pop().context("missing left operand")?;
                (
                    Some(Domain::Prop),
                    equation(left, right, matches!(node, Expr::Iff))?,
                )
            }
            Expr::Exists { var, domain, goal } if borrowed => {
                ensure!(!vars.contains_key(var), "index shadows a binding");
                let name = format!("{instance}::#index::{var}");
                let mut parts = vec![
                    ProofPath::exists(token),
                    part(&name, 0, token),
                    part("Int", 0, token),
                    part("&&", 2, token),
                ];
                parts.extend(law_proposition(
                    domain,
                    methods,
                    forwards,
                    vars,
                    instance,
                    token,
                    LawGoal::Range(&name),
                )?);
                let mut scope = vars.clone();
                scope.insert(*var, (Domain::Int, name));
                parts.extend(law_proposition(
                    goal,
                    methods,
                    forwards,
                    &scope,
                    instance,
                    token,
                    LawGoal::Proposition,
                )?);
                (Some(Domain::Prop), parts)
            }
            Expr::Binary(op @ (Operator::Lt | Operator::Le | Operator::Gt | Operator::Ge))
                if borrowed =>
            {
                let mut right = stack.pop().context("missing right operand")?;
                let mut left = stack.pop().context("missing left operand")?;
                if matches!(op, Operator::Gt | Operator::Ge) {
                    std::mem::swap(&mut left, &mut right);
                }
                let symbol = if matches!(op, Operator::Lt | Operator::Gt) {
                    "<"
                } else {
                    "<="
                };
                let mut parts = vec![part(symbol, 2, token)];
                for arg in [left, right] {
                    parts.extend(check(arg, Some(Domain::Int))?);
                }
                (Some(Domain::Prop), parts)
            }
            Expr::Logical { .. } | Expr::Implies(_) if borrowed => {
                let (symbol, rhs) = match node {
                    Expr::Logical { op, rhs } => (op.symbol(), &rhs.expression),
                    Expr::Implies(rhs) => (ProofPath::IMPLIES, rhs),
                    _ => unreachable!(),
                };
                let left = stack.pop().context("missing left operand")?;
                let mut parts = vec![part(symbol, 2, token)];
                parts.extend(left.proposition(token)?);
                parts.extend(law_proposition(
                    rhs,
                    methods,
                    forwards,
                    vars,
                    instance,
                    token,
                    LawGoal::Proposition,
                )?);
                (Some(Domain::Prop), parts)
            }
            Expr::Binary(Operator::Sub) if borrowed => {
                let right = stack.pop().context("missing right operand")?;
                let left = stack.pop().context("missing left operand")?;
                let mut parts = vec![part("-", 2, token)];
                parts.extend(check(left, Some(Domain::Int))?);
                parts.extend(check(right, Some(Domain::Int))?);
                (Some(Domain::Int), parts)
            }
            Expr::Binary(op @ (Operator::Mul | Operator::Add)) => {
                let symbol = if *op == Operator::Mul { "*" } else { "+" };
                let right = stack.pop().context("missing right operand")?;
                let left = stack.pop().context("missing left operand")?;
                let domain = left.domain.or(right.domain);
                if let Some(invalid @ (Domain::Bool | Domain::Prop | Domain::Item)) = domain {
                    bail!("invalid {} operand for {symbol}", invalid.name());
                }
                let head = if domain == Some(Domain::Carrier) {
                    specialize(symbol)?
                } else {
                    part(symbol, 2, token)
                };
                let mut value = vec![head];
                for operand in [left, right] {
                    value.extend(
                        check(operand, domain)
                            .with_context(|| format!("different operand types for {symbol}"))?,
                    );
                }
                (domain, value)
            }
            Expr::Call {
                name,
                dotted,
                arguments,
                types,
                ..
            } => {
                ensure!(
                    types.is_empty()
                        && arguments
                            .iter()
                            .all(|a| a.label.is_none() && a.access == Access::Read),
                    "expected positional arguments in {name}"
                );
                let (head, inputs, output) = if *dotted {
                    let (base, method) = name.split_once("::").context("expected a method")?;
                    let (domain, arg) = vars.get(base).context("unknown law receiver")?;
                    // A theorem may use the same operation name on different
                    // record types. An ordinary trait law has only Self.
                    let op = methods
                        .get(name.as_ref())
                        .or_else(|| methods.get(method))
                        .with_context(|| format!("unknown operation {method}"))?;
                    ensure!(
                        *domain == Domain::Carrier && op.borrowed,
                        "expected a read-only Self method"
                    );
                    ensure!(stack.len() >= arguments.len(), "wrong arity for {name}");
                    stack.insert(
                        stack.len() - arguments.len(),
                        LawTerm {
                            domain: Some(*domain),
                            parts: vec![part(arg, 0, token)],
                        },
                    );
                    (
                        format!("{instance}::{method}"),
                        op.inputs.as_slice(),
                        op.output,
                    )
                } else if name.as_ref() == "Nat::succ" {
                    (name.to_string(), &[Domain::Nat][..], Domain::Nat)
                } else if matches!(name.as_ref(), "Int::ofNat" | "Int::negSucc") {
                    (name.to_string(), &[Domain::Nat][..], Domain::Int)
                } else {
                    let method = name
                        .strip_prefix("Self::")
                        .context("expected a Self method")?;
                    let method = if let Some(forward) = forwards.get(method) {
                        ensure!(
                            arguments.len() == forward.arity && stack.len() >= forward.arity,
                            "wrong arity for {name}"
                        );
                        if forward.flip {
                            let start = stack.len() - forward.arity;
                            stack[start..].reverse();
                        }
                        forward.target
                    } else {
                        method
                    };
                    let op = methods
                        .get(method)
                        .with_context(|| format!("unknown operation {name}"))?;
                    (
                        format!("{instance}::{method}"),
                        op.inputs.as_slice(),
                        op.output,
                    )
                };
                ensure!(
                    inputs.len() == arguments.len() + usize::from(*dotted)
                        && stack.len() >= inputs.len(),
                    "wrong arity for {name}"
                );
                let mut value = vec![part(&head, inputs.len(), token)];
                for (arg, &expected) in stack.drain(stack.len() - inputs.len()..).zip(inputs) {
                    value.extend(
                        check(arg, Some(expected))
                            .with_context(|| format!("wrong argument type for {name}"))?,
                    );
                }
                (Some(output), value)
            }
            _ => bail!("expected an operation, a parameter or a natural literal"),
        };
        stack.push(LawTerm { domain, parts });
    }
    if let LawGoal::Argument(domain) = goal {
        ensure!(stack.len() == 1, "expected one theorem argument");
        let value = stack.pop().unwrap();
        return check(value, Some(domain));
    }
    if let LawGoal::Range(index) = goal {
        ensure!(stack.len() == 2, "expected two index bounds");
        let hi = stack.pop().unwrap();
        let lo = stack.pop().unwrap();
        let mut parts = vec![part("&&", 2, token), part("<=", 2, token)];
        parts.extend(check(lo, Some(Domain::Int))?);
        parts.push(part(index, 0, token));
        parts.push(part("<", 2, token));
        parts.push(part(index, 0, token));
        parts.extend(check(hi, Some(Domain::Int))?);
        return Ok(parts);
    }
    if borrowed {
        ensure!(stack.len() == 1, "expected one read-only proposition");
        return stack.pop().unwrap().proposition(token);
    }
    ensure!(stack.len() == 2, "expected two sides of an equation");
    let right = stack.pop().unwrap();
    equation(stack.pop().unwrap(), right, false)
}

fn telescope(
    shape: &Algebra<'_, '_>,
    instance: &str,
    carrier: &[ProofPath],
    token: usize,
) -> Result<Vec<(String, Vec<ProofPath>)>> {
    let mut methods = HashMap::new();
    let mut binders = vec![];
    let item = shape.item.then(|| format!("{instance}::Item"));
    for &f in &shape.methods {
        let op = operation_signature(f)?;
        let mut ty = vec![];
        for input in &op.inputs {
            ty.push(ProofPath::arrow(token));
            input.emit(carrier, item.as_deref(), token, &mut ty)?;
        }
        op.output.emit(carrier, item.as_deref(), token, &mut ty)?;
        methods.insert(f.name, op);
        binders.push((format!("{instance}::{}", f.name), ty));
    }
    let mut laws = vec![];
    for (block, (_, tr)) in shape.blocks.iter().enumerate() {
        if block + 1 < shape.blocks.len() {
            laws.push(part("&&", 2, token));
        }
        for (i, law) in tr.laws.iter().enumerate() {
            if i + 1 < tr.laws.len() {
                laws.push(part("&&", 2, token));
            }
            laws.extend(
                law_type(
                    law,
                    &methods,
                    &shape.forwards,
                    instance,
                    carrier,
                    item.as_deref(),
                    token,
                )
                .with_context(|| format!("invalid law {}::{}", tr.name, law.name))?,
            );
        }
    }
    if !laws.is_empty() {
        binders.push((instance.into(), laws));
    }
    Ok(binders)
}

struct Local<'a> {
    carrier: String,
    name: &'a str,
    evidence: &'a str,
    distance: HashMap<TraitId, usize>,
    blocks: Vec<TraitId>,
}

// A right-associated conjunction stores the final component directly.
fn project_field(out: &mut Vec<ProofPath>, index: usize, count: usize, token: usize) {
    if index + 1 < count {
        out.push(part("And::left", 1, token));
    }
    out.extend((0..index).map(|_| part("And::right", 1, token)));
}

impl Local<'_> {
    fn project(
        &self,
        out: &mut Vec<ProofPath>,
        target: &Algebra<'_, '_>,
        token: usize,
    ) -> Result<()> {
        if target.blocks.is_empty() {
            return Ok(());
        }
        if self
            .blocks
            .iter()
            .copied()
            .eq(target.blocks.iter().map(|(id, _)| *id))
        {
            out.push(part(self.evidence, 0, token));
            return Ok(());
        }
        // Select blocks by declaration identity in the parent's own order.
        // Diamond parents reuse the same operations and law projections.
        for (i, (id, tr)) in target.blocks.iter().enumerate() {
            if i + 1 < target.blocks.len() {
                out.push(part("And::intro", 2, token));
            }
            let index = self
                .blocks
                .iter()
                .position(|k| k == id)
                .with_context(|| format!("missing evidence for {}", tr.name))?;
            project_field(out, index, self.blocks.len(), token);
            out.push(part(self.evidence, 0, token));
        }
        Ok(())
    }
}

enum Projection {
    Law {
        block: usize,
        index: usize,
        count: usize,
    },
    Parent(TraitId),
}

#[derive(Default)]
pub(super) struct Instances<'a> {
    locals: Vec<Local<'a>>,
    pub(super) evidence_slots: Vec<usize>,
    types: HashMap<(&'a str, usize), Carrier>,
    generics: Vec<&'a str>,
    projections: HashMap<String, (usize, Projection)>,
    forwards: HashMap<String, operations::Forward<'a>>,
}

pub(super) struct Selection {
    pub target: usize,
    pub evidence: Vec<(usize, usize)>,
    pub arity: usize,
    pub args: Vec<ProofPath>,
    pub after_type: bool,
}

impl Selection {
    fn deferred(target: usize, token: usize, marker: &str) -> Self {
        Self {
            target,
            evidence: vec![],
            arity: 1,
            args: vec![part(marker, 0, token)],
            after_type: false,
        }
    }
}

enum InstanceInput {
    Argument { index: usize, remaining: usize },
    Naturals(usize),
}

impl Instances<'_> {
    pub(super) fn qualifier(&self, path: &str) -> Option<TraitId> {
        let (prefix, _) = path.split_once("::")?;
        let local = self.locals.iter().find(|l| l.name == prefix)?;
        local
            .distance
            .iter()
            .find_map(|(&id, &depth)| (depth == 0).then_some(id))
    }

    // Select by the trait declaring the operation. This gives * and pow_add
    // the same priorities even when several children inherit mul.
    fn operation(
        &self,
        project: &Project<'_>,
        carrier: &str,
        method: &str,
        inputs: &[Domain],
    ) -> Result<String> {
        let mut class = None;
        for local in self.locals.iter().filter(|l| l.carrier == carrier) {
            for &id in local.distance.keys() {
                let tr = project.trait_decl(id);
                let Some(member) = tr
                    .methods
                    .iter()
                    .find(|m| !m.provided && m.function.name == method)
                else {
                    continue;
                };
                if !operation_signature(&member.function)?.is_operator(inputs) {
                    continue;
                }
                ensure!(
                    class.is_none_or(|prior| prior == id),
                    "ambiguous operation {method} for {carrier}, use a qualified call"
                );
                class = Some(id);
            }
        }
        let id = class.with_context(|| format!("missing operation {method} for {carrier}"))?;
        let selected = self
            .select(project, id, project.trait_decl(id).name, carrier)?
            .context("missing local operator instance")?;
        Ok(format!("{}::{method}", selected.name))
    }

    pub(super) fn expand(&self, project: &Project<'_>, terms: &mut Vec<ProofPath>) -> Result<()> {
        if self.projections.is_empty() {
            return Ok(());
        }
        let mut out = vec![];
        for arg in terms.drain(..) {
            let Some((local, projection)) = self.projections.get(&arg.text) else {
                out.push(arg);
                continue;
            };
            let first = out.len();
            let local = &self.locals[*local];
            match *projection {
                Projection::Law {
                    block,
                    index,
                    count,
                } => {
                    project_field(&mut out, index, count, arg.token);
                    project_field(&mut out, block, local.blocks.len(), arg.token);
                    out.push(part(local.evidence, 0, arg.token));
                }
                Projection::Parent(id) => {
                    local.project(&mut out, &project.algebra(id)?, arg.token)?
                }
            }
            out.get_mut(first)
                .context("parent has no proof members")?
                .arity += arg.arity;
        }
        *terms = out;
        Ok(())
    }

    fn select(
        &self,
        project: &Project<'_>,
        class: TraitId,
        path: &str,
        carrier: &str,
    ) -> Result<Option<&Local<'_>>> {
        let eligible = self
            .locals
            .iter()
            .filter(|l| l.carrier == carrier && l.distance.contains_key(&class));
        if eligible.clone().next().is_none() {
            return Ok(None);
        }
        let nearest = |source: TraitId, direct: bool| -> Result<_> {
            let candidates = eligible.clone().filter_map(|l| {
                let depth = *l.distance.get(&source)?;
                (!direct || depth == 0).then_some((depth, l))
            });
            let Some((best, selected)) = candidates.clone().min_by_key(|(d, _)| *d) else {
                return Ok(None);
            };
            if let Some((_, other)) = candidates.filter(|(d, _)| *d == best).nth(1) {
                bail!(
                    "ambiguous instance {path}<{carrier}>: {}, {}",
                    selected.name,
                    other.name
                )
            }
            Ok(Some(selected))
        };

        // Follow preferred projections down the hierarchy. For example,
        // select Mul through Monoid so that x * y and pow_add agree.
        let mut target = class;
        loop {
            if let Some(local) = nearest(target, true)? {
                return Ok(Some(local));
            }
            let mut next = None;
            for source in project.preferred_sources(target) {
                if source != target
                    && eligible
                        .clone()
                        .any(|local| local.distance.contains_key(&source))
                    && project.algebra(source)?.distance.contains_key(&target)
                {
                    next = Some(source);
                    break;
                }
            }
            let Some(source) = next else {
                return nearest(target, false);
            };
            target = source;
        }
    }

    // pow_add(a, m, n) and npow_eq_pow(n, a) both use a. For cast_add(m, n) the
    // arguments say nothing about the destination. Use a unique local
    // carrier or let cast_add(R, m, n) specify it.
    pub(super) fn infer<'p>(
        &self,
        project: &Project<'_>,
        caller: usize,
        (owner, index): (usize, usize),
        head: &ProofPath,
        argument: impl Fn(usize) -> Option<&'p [ProofPath]>,
        arity: usize,
        goal: Option<&[ProofPath]>,
        live_domain: Option<&[ProofPath]>,
    ) -> Result<Option<Selection>> {
        let Some((index, path, pos, input)) = project.constrained_proof(owner, index) else {
            return self.infer_instances(project, caller, (owner, index), head.token, argument);
        };
        let id = project.proof_trait(owner, path, pos)?;
        let shape = project.algebra(id)?;
        let comparison = synthesis::comparison(&shape);
        let supported = synthesis::supported(&shape);
        let mut inferred = vec![];
        let mut omitted = 0;
        let mut after_type = false;
        let input = match input {
            InstanceInput::Argument {
                index: arg,
                remaining,
            } => {
                // A function parameter supplies the carrier of its result.
                // In sum_range_add(f, n, m), f still expects one argument.
                let mut carrier = argument(arg).and_then(|terms| {
                    if supported {
                        self.operand_type(terms, remaining)
                    } else {
                        let head = terms.first()?;
                        self.types
                            .get(&(head.text.as_str(), head.arity + remaining))
                            .filter(|t| t.scalar())
                            .cloned()
                    }
                });
                // A leading empty container has no element type. A later
                // argument of the same type may determine it.
                if supported
                    && carrier.is_none()
                    && remaining == 0
                    && let ProofSource::Claim(target) =
                        &project.modules[owner].file.proofs[index].proof
                {
                    let inputs = target.binders.iter().skip(1).enumerate();
                    carrier = inputs.skip(arg + 1)
                        .filter(|(_, (_, domain))| {
                            matches!(&domain[..], [t] if t.arity == 0 && t.text == target.generics[0])
                        })
                        .find_map(|(j, _)| self.operand_type(argument(j)?, 0));
                    if carrier.is_none()
                        && arg == 0
                        && let Some(method) = comparison
                        && let Some(goal) = goal
                        && let Some((ty, values)) =
                            self.comparison_goal(target, method, goal, arity, argument(0))
                    {
                        carrier = Some(ty);
                        inferred = values;
                    }
                    if carrier.is_none()
                        && arg == 0
                        && let Some((n, marker)) = self.omitted_operands(
                            target,
                            &shape,
                            arity,
                            argument(0),
                            goal.is_some(),
                        )
                    {
                        let Some(domain) = live_domain else {
                            return Ok(Some(Selection::deferred(index, head.token, marker)));
                        };
                        carrier = Some(
                            Carrier::from_domain(domain, &self.generics)
                                .context("invalid comparison type in current goal")?,
                        );
                        omitted = n;
                    }
                }
                let Some(value) = carrier else {
                    return Ok(None);
                };
                value
            }
            InstanceInput::Naturals(n) => {
                let name = if arity == n + 1 {
                    let Some([ty]) = argument(0).filter(|p| p[0].arity == 0) else {
                        return Ok(None);
                    };
                    after_type = true;
                    ty.text.as_str()
                } else if arity == n {
                    let mut targets = self
                        .locals
                        .iter()
                        .filter(|s| s.distance.contains_key(&id))
                        .map(|s| s.carrier.as_str());
                    let name = targets
                        .next()
                        .with_context(|| format!("missing local instance {path}"))?;
                    ensure!(
                        targets.all(|t| t == name),
                        "ambiguous target type for {path}, pass the type first"
                    );
                    name
                } else {
                    return Ok(None);
                };
                Carrier::simple(name, true)
            }
        };
        let carrier = &input.name();
        let tr = project.trait_decl(id);
        let token = head.token;
        let mut args = Vec::new();
        if !after_type {
            input.emit(token, &mut args);
        }
        let mut evidence = Vec::new();
        if let Some(selected) = self.select(project, id, path, carrier)? {
            if shape.item {
                args.push(part(&format!("{}::Item", selected.name), 0, token));
            }
            for m in &shape.methods {
                args.push(part(&format!("{}::{}", selected.name, m.name), 0, token));
            }
            selected.project(&mut args, &shape, token)?;
        } else if supported {
            let selected = match self.synthesize(project, caller, id, &input, token) {
                Ok(solution) => solution,
                // A missing instance in a speculative branch is an ordinary
                // mismatch. Ambiguity and exhausted budgets remain fatal.
                Err(e) if live_domain.is_some() && e.is::<synthesis::Unavailable>() => {
                    let failure = format!("{}{e}", ProofPath::MISSING_COMPARISON);
                    return Ok(Some(Selection::deferred(index, token, &failure)));
                }
                Err(e) => return Err(e),
            };
            args.extend(selected.operation);
            args.extend(selected.law);
            evidence = selected.evidence;
        } else if !input.generic && !shape.item && !shape.blocks.is_empty() {
            let name = format!("inst{}", tr.name);
            let (m, i) = match project.module_evidence(id.owner, carrier, &name) {
                Some(evidence) => evidence,
                None => project
                    .imported_evidence(caller, id, carrier, &name)?
                    .with_context(|| format!("missing module instance {path}<{carrier}>"))?,
            };
            let proof = &project.modules[m].file.proofs[i].proof;
            operations::infer(&shape, carrier, proof, token, &mut args).map_err(|e| {
                anyhow::anyhow!("invalid module instance {name} for {path}<{carrier}>: {e}")
            })?;
            args.push(part(&project.claim_name(m, i)?, 0, token));
            evidence.push((m, i));
        } else {
            bail!("missing local instance {path}<{carrier}>")
        }
        args.extend((0..omitted).map(|_| part(ProofPath::COMPARISON_OPERAND, 0, token)));
        args.extend(inferred.iter().flat_map(|term| term.iter().cloned()));
        Ok(Some(Selection {
            target: index,
            evidence,
            arity: shape.methods.len()
                + usize::from(shape.item)
                + inferred.len()
                + omitted
                + usize::from(!shape.blocks.is_empty())
                + usize::from(!after_type),
            args,
            after_type,
        }))
    }
}

impl<'a> Project<'a> {
    fn proof_instances(&self, owner: usize) -> Option<usize> {
        self.modules[owner].child("proof_instances")
    }

    fn constrained_proof(
        &self,
        owner: usize,
        index: usize,
    ) -> Option<(usize, &str, Position, InstanceInput)> {
        let ProofSource::Claim(source) = &self.modules[owner].file.proofs[index].proof else {
            return None;
        };
        if source.generics.len() != 1 || source.param_sort != airr_proof_ir::ParameterSort::Fixed {
            return None;
        }
        // Only a re-export of a sibling proof can supply the constrained
        // form of a theorem with an older explicit interface.
        let index = if let Some(registry) = self.proof_instances(owner)
            && let Some(&Item::Proof(m, i)) = self.modules[registry].exports.get(source.name)
            && m == owner
        {
            i
        } else {
            index
        };
        let decl = &self.modules[owner].file.proofs[index];
        let ProofSource::Claim(target) = &decl.proof else {
            return None;
        };
        let [(_, instance), inputs @ ..] = target.binders.as_slice() else {
            return None;
        };
        let [class, t] = instance.as_slice() else {
            return None;
        };
        if target.generics.as_slice() != [t.text.as_str()] {
            return None;
        }
        let leading = inputs
            .iter()
            .take_while(|(_, ty)| matches!(ty.as_slice(), [p] if p.text == "Nat"))
            .count();
        let input = match inputs.get(leading) {
            None => InstanceInput::Naturals(leading),
            Some((_, ty)) => {
                let (remaining, result) = ProofPath::result_type(ty)?;
                if result.text != t.text {
                    return None;
                }
                InstanceInput::Argument {
                    index: leading,
                    remaining,
                }
            }
        };
        Some((
            index,
            class.instance_trait()?,
            decl.positions[class.token],
            input,
        ))
    }

    fn module_evidence(&self, owner: usize, carrier: &str, name: &str) -> Option<(usize, usize)> {
        let registry = self.proof_instances(owner)?;
        let (Item::Module(module), true) = self.direct(registry, carrier)? else {
            return None;
        };
        match self.direct(module, name)? {
            (Item::Proof(m, i), true) => Some((m, i)),
            _ => None,
        }
    }

    // An extension opts in at its package root. The caller must import the
    // actual proof (possibly renamed), and the registry must name the same
    // trait declaration. Neither a dependency nor a matching name suffices.
    fn imported_evidence(
        &self,
        caller: usize,
        class: TraitId,
        carrier: &str,
        name: &str,
    ) -> Result<Option<(usize, usize)>> {
        let mut selected = None;
        let tr = self.trait_decl(class);
        for import in &self.modules[caller].file.imports {
            let Ok(Item::Proof(m, i)) = self.path(caller, &import.path, false) else {
                continue;
            };
            let root = self.package(m);
            let Some(registry) = self.proof_instances(root) else {
                continue;
            };
            if self.direct(registry, tr.name) != Some((Item::Trait(class), true))
                || self.module_evidence(root, carrier, name) != Some((m, i))
            {
                continue;
            }
            ensure!(
                selected.is_none_or(|prior| prior == (m, i)),
                "ambiguous imported instance {}<{carrier}>",
                tr.name
            );
            selected = Some((m, i));
        }
        Ok(selected)
    }

    // Compare the proposition before expanding any implementation. Two
    // unrelated laws (or two different receivers) can evaluate to the same
    // Boolean on this particular representation.
    pub(crate) fn match_observation_goal(
        &self,
        id: TraitId,
        law: &Function<'_>,
        arguments: &[&str],
        goal: &crate::parser::Clause<'_>,
    ) -> Result<()> {
        let shape = self.algebra(id)?;
        let mut methods = HashMap::new();
        for &f in &shape.methods {
            methods.insert(f.name, operation_signature(f)?);
        }
        let mut formal = HashMap::new();
        let mut actual = HashMap::new();
        for ((p, domain), &name) in law
            .parameters
            .iter()
            .zip(parameter_types(law, true)?)
            .zip(arguments)
        {
            let var = (domain, name.to_owned());
            formal.insert(p.name, var.clone());
            if let Some((previous, _)) = actual.insert(name, var) {
                ensure!(previous == domain, "inconsistent type for {name}");
            }
        }
        let expected = law_equation(
            &law.contract.ensures[0],
            &methods,
            &shape.forwards,
            &formal,
            "inst",
            0,
        )?;
        ensure!(goal.quantifier.is_none(), "expected a plain proposition");
        let found = law_proposition(
            &goal.goal,
            &methods,
            &shape.forwards,
            &actual,
            "inst",
            0,
            LawGoal::Proposition,
        )?;
        ensure!(
            expected.len() == found.len()
                && expected
                    .iter()
                    .zip(found)
                    .all(|(a, b)| a.text == b.text && a.arity == b.arity),
            "different propositions"
        );
        Ok(())
    }

    // Return the required runtime implementations for a hierarchy made up
    // entirely of borrowed observations. Static operations stay proof-only.
    pub(crate) fn validate_algebraic(&self, id: TraitId) -> Result<Vec<TraitId>> {
        let owner = id.owner;
        let tr = self.trait_decl(id);
        let shape = self.algebra(id)?;
        let fields = telescope(&shape, "inst", &[part("Self", 0, 0)], 0)?;
        if fields.iter().flat_map(|(_, ty)| ty).any(|p| {
            matches!(
                p.text.as_str(),
                "Nat" | "Nat::succ" | "Int::ofNat" | "Int::negSucc"
            )
        }) {
            let shadowed = self
                .nat_shadowed(owner, tr.pos)
                .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[owner].source)))?;
            ensure!(!shadowed, "algebraic laws require the standard Nat family");
        }
        for name in ["Int", "UInt64"] {
            if !fields.iter().flat_map(|(_, ty)| ty).any(|p| {
                p.text == name
                    || p.text
                        .split_once("::")
                        .is_some_and(|(prefix, _)| prefix == name)
            }) {
                continue;
            }
            let shadowed = self
                .resolve_item(owner, name, tr.pos, None)
                .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[owner].source)))?;
            ensure!(
                shadowed.is_none(),
                "algebraic laws require the proof type {name}"
            );
        }
        let mut required = Vec::new();
        if !shape.methods.is_empty()
            && shape.forwards.is_empty()
            && shape.methods.iter().all(|f| observation(f).is_some())
        {
            required.extend(shape.distance.keys().copied());
            required.sort_by_key(|t| (t.owner, t.index));
        }
        Ok(required)
    }

    fn proof_trait(&self, owner: usize, path: &str, pos: Position) -> Result<TraitId> {
        let item = self
            .resolve_item(owner, path, pos, None)
            .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[owner].source)))?;
        let Some(Item::Trait(id)) = item else {
            bail!("expected an algebraic trait, got {path}")
        };
        Ok(id)
    }

    pub(super) fn local_instances(
        &self,
        owner: usize,
        claim: &mut Claim<'a>,
        positions: &[Position],
    ) -> Result<Instances<'a>> {
        let mut instances = Instances {
            generics: claim.generics.clone(),
            ..Instances::default()
        };
        if claim
            .binders
            .iter()
            .any(|(_, ty)| ty.first().and_then(ProofPath::instance_trait).is_some())
        {
            self.expand_instance_binders(owner, claim, positions, &mut instances)?;
        }
        // Index both ordinary parameters and the operations introduced by
        // instance expansion. For pow_two(M::pow(a, m)), only the complete
        // application of M::npow returns M.
        for &(param, ref ty) in &claim.binders {
            if let Some((arity, result)) = ProofPath::result_domain(ty)
                && let Some(carrier) = Carrier::from_domain(result, &claim.generics)
            {
                instances.types.insert((param, arity), carrier);
            }
        }
        if instances.locals.is_empty() {
            return Ok(instances);
        }
        // An ambiguous instance does not prevent explicit calls or arithmetic
        // on a different carrier. Defer that error until we know the operands.
        for (symbol, method, inputs) in OPERATIONS {
            if !claim.generics.is_empty()
                && claim
                    .terms()
                    .any(|p| ProofPath::operator_key(&p.text) == symbol)
            {
                let choices = claim
                    .generics
                    .iter()
                    .map(|carrier| {
                        instances
                            .operation(self, carrier, method, inputs)
                            .map_err(|e| e.to_string())
                    })
                    .collect();
                claim.operators.entry(symbol).or_default().choices = choices;
            }
        }
        Ok(instances)
    }

    fn expand_instance_binders(
        &self,
        owner: usize,
        claim: &mut Claim<'a>,
        positions: &[Position],
        instances: &mut Instances<'a>,
    ) -> Result<()> {
        for (instance, ty) in std::mem::take(&mut claim.binders) {
            let Some(name) = ty.first().and_then(ProofPath::instance_trait) else {
                claim.binders.push((instance, ty));
                continue;
            };
            let (class, domain) = ty.split_first().context("missing instance type")?;
            let carrier = Carrier::from_domain(domain, &claim.generics)
                .with_context(|| format!("invalid local instance {instance}"))?
                .name();
            let token = class.token;
            let id = self.proof_trait(owner, name, positions[token])?;
            let shape = self.algebra(id)?;
            // A fixed-universe claim binds its types before its values.
            // The element type is opaque and shared by all parent methods.
            if shape.item {
                ensure!(
                    claim.param_sort == airr_proof_ir::ParameterSort::Fixed,
                    "expected a fixed-universe type parameter for an associated Item"
                );
                let item = self.keep_source(format!("{instance}::Item"));
                claim.generics.push(item);
                instances.generics.push(item);
            }
            // M: Trait uses M::field and a distinct proof binder, since M
            // already denotes the carrier. Named instances bind the proof directly.
            let evidence = if instance == carrier {
                self.keep_source(format!("{instance}::instance"))
            } else {
                instance
            };
            let slot = instances.locals.len();
            for (block, (_, tr)) in shape.blocks.iter().enumerate() {
                for (index, law) in tr.laws.iter().enumerate() {
                    instances.projections.insert(
                        format!("{instance}::{}", law.name),
                        (
                            slot,
                            Projection::Law {
                                block,
                                index,
                                count: tr.laws.len(),
                            },
                        ),
                    );
                }
            }
            for &parent in shape.distance.keys().filter(|&&p| p != id) {
                let key = format!("{instance}::to{}", self.trait_decl(parent).name);
                instances
                    .projections
                    .insert(key, (slot, Projection::Parent(parent)));
            }
            for (key, domain) in telescope(&shape, instance, domain, token)? {
                let param = if key == instance {
                    instances.evidence_slots.push(claim.binders.len());
                    evidence
                } else {
                    self.keep_source(key)
                };
                claim.binders.push((param, domain));
            }
            for (&name, &forward) in &shape.forwards {
                instances
                    .forwards
                    .insert(format!("{instance}::{name}"), forward);
            }
            instances.locals.push(Local {
                carrier,
                name: instance,
                evidence,
                blocks: shape.blocks.iter().map(|(id, _)| *id).collect(),
                distance: shape.distance,
            });
        }
        for index in &mut instances.evidence_slots {
            *index += claim.generics.len();
        }
        Ok(())
    }
}
