//! Read-only proof diagnostics. No expression handles or proof candidates
//! cross the boundary to a CLI or editor.
use crate::{Binder, Expr, ExprId, Level, LevelId, Name, NameId, frontend::precedence as prec};
use indexmap::IndexSet;
use serde::{Deserialize, Serialize};
use std::fmt;

/// One explored alternative. The premise belongs to that branch, not to
/// the surrounding proof state after rollback.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SearchPremise {
    pub rule: String,
    pub premise: String,
    pub depth: i64,
    pub cost: i64,
}

/// Read-only data for a single search call. Keep snapshots, expression IDs
/// and solver replies private to the refiner.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct SearchReport {
    pub nodes: usize,
    pub attempts: usize,
    pub cache_hits: usize,
    pub peak_bytes: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub program_cache_hit: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub induction: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub suggestion: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub blocked: Option<SearchPremise>,
    pub remaining_goals: Vec<String>,
    pub truncated: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub trace: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub search_ns: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tactic_ns: Option<u64>,
}

impl fmt::Display for SearchReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(step) = &self.blocked {
            write!(f, "\n  trying {} left ⊢ {}", step.rule, step.premise)?;
        }
        for goal in &self.remaining_goals {
            write!(f, "\n  search: ⊢ {goal}")?;
        }
        if self.truncated {
            write!(f, "\n  search: …")?;
        }
        if let Some(key) = &self.limit {
            write!(
                f,
                "\n  search stopped at {key} ({} nodes, {} attempts)",
                self.nodes, self.attempts
            )?;
        }
        Ok(())
    }
}

/// An optional search binding suggested by a failed strategy. Only the
/// invoking process can replace the PATH placeholder with an executable.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WorkerHint {
    pub name: String,
    pub device: String,
    pub capability: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub strategy: Option<String>,
}

impl WorkerHint {
    pub fn option(&self) -> String {
        format!("--proof-worker {}@{}=PATH", self.name, self.device)
    }
}

impl fmt::Display for WorkerHint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(strategy) = &self.strategy {
            write!(
                f,
                "for {}, try {strategy}() with {} (choose a trusted executable)",
                self.capability,
                self.option()
            )
        } else {
            write!(f, "choose a trusted executable for {}", self.capability)
        }
    }
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct ProofState {
    pub locals: Vec<LocalBinding>,
    pub facts: Vec<String>,
    pub goals: Vec<String>,
    pub suggestions: Vec<String>,
    pub truncated: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LocalBinding {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
}

impl fmt::Display for ProofState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for local in &self.locals {
            write!(f, "\n  {} : {}", local.name, local.ty)?;
        }
        for (i, fact) in self.facts.iter().enumerate() {
            write!(f, "\n  h{} : {fact}", i + 1)?;
        }
        for goal in &self.goals {
            write!(f, "\n  ⊢ {goal}")?;
        }
        if self.truncated {
            write!(f, "\n  … (proof state truncated)")?;
        }
        for step in &self.suggestions {
            write!(f, "\n  try {step}")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Quantifier {
    Forall,
    StrictForall,
    Exists,
    ExistsAt(LevelId),
}

impl Quantifier {
    pub(crate) fn forall(info: crate::BinderInfo) -> Self {
        if info == crate::BinderInfo::StrictImplicit {
            Self::StrictForall
        } else {
            Self::Forall
        }
    }

    pub(crate) fn is_exists(self) -> bool {
        matches!(self, Self::Exists | Self::ExistsAt(_))
    }

    // Implicitness affects application, not the proposition itself.
    pub(crate) fn same_kind(self, other: Self) -> bool {
        self.is_exists() == other.is_exists()
    }
}

// Recognize the fully applied Exists of a source formula. The kernel
// separately checks the domain, its universe and the predicate.
pub(crate) fn existential<'a>(
    names: &IndexSet<Name>,
    exprs: &'a [Expr],
    f: ExprId,
    x: ExprId,
) -> Option<(Quantifier, &'a Binder)> {
    let Expr::Lam(binder) = &exprs[x.0] else {
        return None;
    };
    let Expr::App(op, _) = exprs[f.0] else {
        return None;
    };
    let Expr::Const(name, levels) = &exprs[op.0] else {
        return None;
    };
    let [level] = levels.as_ref() else {
        return None;
    };
    let kind = Quantifier::ExistsAt(*level);
    matches!(&names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Exists")
        .then_some((kind, binder))
}

// One renderer for kernel binders and partially instantiated subgoals.
// Limit both depth and total work, including shared subexpressions.
pub(crate) enum View<T> {
    Param(usize),
    App(T, T),
    Implies(T, T),
    Lambda(T, T),
    Quantified(Quantifier, String, T, T),
    Bound(usize),
    Atom(String),
    Const(String),
    Unknown,
}

// A finite index carries LT.lt Nat instLTNat i n. Use the same shape to
// recover its bound when elaborating a projection and displaying a goal.
pub(crate) fn nat_lt<T: Copy>(ty: T, view: impl Fn(T) -> View<T>) -> Option<(T, T, T)> {
    if let View::App(f, n) = view(ty)
        && let View::App(lt, i) = view(f)
        && let View::App(op, instance) = view(lt)
        && let View::App(rel, carrier) = view(op)
        && matches!(view(rel), View::Const(s) if s == "LT::lt")
        && matches!(view(carrier), View::Const(s) if s == "Nat")
        && matches!(view(instance), View::Const(s) if s == "instLTNat")
    {
        return Some((lt, i, n));
    }
    None
}

pub(crate) fn label(names: &IndexSet<Name>, mut n: NameId) -> String {
    let mut parts = vec![];
    while let Name::Str(parent, s) = &names[n.0] {
        parts.push(s.as_ref());
        n = *parent;
        if parts.len() > 16 {
            return "…".into();
        }
    }
    parts.reverse();
    parts.join("::")
}

pub(crate) fn raw(
    names: &IndexSet<Name>,
    levels: &[Level],
    exprs: &[Expr],
    id: ExprId,
    local: impl Fn(u64) -> Option<String>,
) -> View<ExprId> {
    match &exprs[id.0] {
        Expr::Lam(b) => View::Lambda(b.domain, b.body),
        Expr::Forall(b) if b.name == NameId(0) => View::Implies(b.domain, b.body),
        Expr::Forall(b) => View::Quantified(
            Quantifier::forall(b.info),
            label(names, b.name),
            b.domain,
            b.body,
        ),
        Expr::App(f, x) => match existential(names, exprs, *f, *x) {
            Some((kind, b)) => View::Quantified(kind, label(names, b.name), b.domain, b.body),
            None => View::App(*f, *x),
        },
        Expr::Const(name, _) => View::Const(label(names, *name)),
        Expr::BVar(i) => local(*i).map_or(View::Bound(*i as usize), View::Atom),
        Expr::Nat(n) => View::Atom(n.to_string()),
        // A level ID is an arena index. Several entries can denote Type.
        Expr::Sort(id) => match levels.get(id.0) {
            Some(Level::Zero) => View::Atom("Prop".into()),
            Some(Level::Succ(LevelId(0))) => View::Atom("Type".into()),
            Some(Level::Succ(u)) if matches!(levels.get(u.0), Some(Level::Param(_))) => {
                View::Atom("Type(_)".into())
            }
            Some(Level::Param(_)) => View::Atom("Sort(_)".into()),
            _ => View::Unknown,
        },
        _ => View::Unknown,
    }
}

// A quantifier may extend all the way to a delimiter. If another operator
// follows, close its scope explicitly, even on the right of an implication.
#[derive(Clone, Copy)]
struct Context {
    min: u8,
    followed: bool,
}

const ROOT: Context = Context {
    min: prec::BINDER,
    followed: false,
};
const TIGHT: Context = Context::left(prec::MUL + 1);

impl Context {
    const fn left(min: u8) -> Self {
        Self {
            min,
            followed: true,
        }
    }

    fn right(self, level: u8, min: u8) -> Self {
        Self {
            min,
            followed: self.followed && self.min <= level,
        }
    }

    fn group(self, level: u8, text: String) -> String {
        let wrap = if level == prec::BINDER {
            self.followed
        } else {
            self.min > level
        };
        if wrap { format!("({text})") } else { text }
    }
}

pub(crate) fn show<T: Copy>(root: T, view: impl Fn(T, usize) -> View<T>) -> String {
    fn render<T: Copy>(
        mut head: T,
        view: &impl Fn(T, usize) -> View<T>,
        depth: usize,
        scope: &mut Vec<String>,
        ctx: Context,
        fuel: &mut usize,
    ) -> String {
        if depth >= 24 {
            return "…".into();
        }
        let mut args = vec![];
        let name = loop {
            if *fuel == 0 {
                return "…".into();
            }
            *fuel -= 1;
            match view(head, scope.len()) {
                View::Bound(i) => {
                    let Some(name) = scope.iter().rev().nth(i).filter(|n| !n.is_empty()) else {
                        return "…".into();
                    };
                    break name.clone();
                }
                View::Quantified(kind, name, domain, body) => {
                    let op = if kind.is_exists() { "exists" } else { "forall" };
                    let ty = render(domain, view, depth + 1, scope, ROOT, fuel);
                    scope.push(name.clone());
                    let body = render(body, view, depth + 1, scope, ROOT, fuel);
                    scope.pop();
                    if kind == Quantifier::Forall && name != crate::ProofPath::FUNCTION {
                        if body == "Prop" {
                            return format!("fn({name}: {ty}) -> Prop");
                        }
                        if let Some(tail) = body.strip_prefix("fn(")
                            && tail.ends_with(") -> Prop")
                        {
                            return format!("fn({name}: {ty}, {tail}");
                        }
                    }
                    if name == crate::ProofPath::FUNCTION {
                        if let Some(tail) = body.strip_prefix("fn(") {
                            return format!("fn({ty}, {tail}");
                        }
                        return format!("fn({ty}) -> {body}");
                    }
                    let name = if kind == Quantifier::StrictForall {
                        format!("implicit {name}")
                    } else {
                        name
                    };
                    let text = match body.strip_prefix(&format!("{op} |")) {
                        Some(tail) => format!("{op} |{name}: {ty}, {tail}"),
                        None => format!("{op} |{name}: {ty}| {body}"),
                    };
                    return ctx.group(prec::BINDER, text);
                }
                View::Implies(p, q) => {
                    if matches!(view(q, scope.len() + 1), View::Const(name) if name == "False") {
                        let lhs = render(p, view, depth + 1, scope, TIGHT, fuel);
                        return ctx.group(prec::NOT, format!("!{lhs}"));
                    }
                    let lhs = render(
                        p,
                        view,
                        depth + 1,
                        scope,
                        Context::left(prec::IMPLIES + 1),
                        fuel,
                    );
                    scope.push(String::new());
                    let rhs = render(
                        q,
                        view,
                        depth + 1,
                        scope,
                        ctx.right(prec::IMPLIES, prec::IMPLIES),
                        fuel,
                    );
                    scope.pop();
                    if rhs == "Prop" {
                        return format!("fn({lhs}) -> Prop");
                    }
                    if let Some(tail) = rhs.strip_prefix("fn(")
                        && tail.ends_with(" -> Prop")
                    {
                        return format!("fn({lhs}, {tail}");
                    }
                    return ctx.group(prec::IMPLIES, format!("{lhs} -> {rhs}"));
                }
                View::App(f, x) => {
                    args.push(x);
                    head = f;
                }
                View::Const(s) => {
                    if matches!(s.as_str(), "AirR::Int::abs" | "AirR::Int::toNat")
                        && args.len() == 1
                    {
                        let arg = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{}({arg})", &s["AirR::".len()..]);
                    }
                    if matches!(
                        s.as_str(),
                        "AirRReal::ofNat" | "Int::ofNat" | "Int::negOfNat" | "Int::negSucc"
                    ) && args.len() == 1
                        && let View::Atom(n) = view(args[0], scope.len())
                        && n.as_bytes().first().is_some_and(u8::is_ascii_digit)
                    {
                        match s.as_str() {
                            "Int::negOfNat" => return format!("-{n}"),
                            "Int::negSucc" => {
                                if let Some(k) =
                                    n.parse::<u128>().ok().and_then(|k| k.checked_add(1))
                                {
                                    return format!("-{k}");
                                }
                            }
                            _ => return n,
                        }
                    }
                    if s == "AirRReal::neg" && args.len() == 1 {
                        let x = render(args[0], view, depth + 1, scope, TIGHT, fuel);
                        return format!("-{x}");
                    }
                    if s == "AirRReal::sum_from_zero"
                        && args.len() == 2
                        && let View::Lambda(_, body) = view(args[1], scope.len())
                    {
                        let name = format!("#{}", scope.len());
                        scope.push(name.clone());
                        let value = render(body, view, depth + 1, scope, ROOT, fuel);
                        scope.pop();
                        let n = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("Real::sum_from_zero(|{name}| {value}, {n})");
                    }
                    if matches!(s.as_str(), "Classical::choose" | "Classical::choose_spec")
                        && args.len() == 3
                    {
                        let evidence = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{s}({evidence})");
                    }
                    if s == "Set::ofPred"
                        && args.len() == 2
                        && let View::Lambda(domain, body) = view(args[0], scope.len())
                    {
                        let ty = render(domain, view, depth + 1, scope, ROOT, fuel);
                        // Generated names beginning with # cannot shadow AirR identifiers.
                        let name = format!("#{}", scope.len());
                        scope.push(name.clone());
                        let body = render(body, view, depth + 1, scope, ROOT, fuel);
                        scope.pop();
                        return format!("{{{name}: {ty} | {body}}}");
                    }
                    if s == "Vector" && args.len() == 2 {
                        let element = render(args[1], view, depth + 1, scope, ROOT, fuel);
                        let n = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("Vector<{element}>({n})");
                    }
                    if matches!(s.as_str(), "Sigma::fst" | "Sigma::snd") && args.len() == 3 {
                        let pair = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{pair}.{}", &s["Sigma::".len()..]);
                    }
                    let operation = match (s.as_str(), args.len()) {
                        ("AirR::Array::size", 2) => Some(("Array::size", 1)),
                        ("AirR::Array::toVector", 2) => Some(("Array::to_vector", 1)),
                        ("Vector::toArray", 3) => Some(("Vector::to_array", 1)),
                        ("AirR::Vector::size", 3) => Some(("Vector::size", 1)),
                        ("AirR::Vector::pack", 2) => Some(("Vector::pack", 1)),
                        ("AirR::Vector::filter", 4) => Some(("Vector::filter", 2)),
                        _ => None,
                    };
                    if let Some((name, arity)) = operation {
                        let shown = args[..arity]
                            .iter()
                            .rev()
                            .map(|&x| render(x, view, depth + 1, scope, ROOT, fuel))
                            .collect::<Vec<_>>();
                        return format!("{name}({})", shown.join(", "));
                    }
                    if s == "List" && args.len() == 1 {
                        let a = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("List<{a}>");
                    }
                    if let Some(op) = s.strip_prefix("AirR::List::") {
                        let arity = match op {
                            "reverse" | "sum" => 1,
                            "take" | "drop" | "filter" | "zip" => 2,
                            "foldl" | "keepIf" => 3,
                            _ => 0,
                        };
                        if arity > 0 && args.len() >= arity {
                            let shown = args[..arity]
                                .iter()
                                .rev()
                                .map(|&x| render(x, view, depth + 1, scope, ROOT, fuel))
                                .collect::<Vec<_>>();
                            return format!("List::{op}({})", shown.join(", "));
                        }
                    }
                    if s == "List::nil" && args.len() == 1 {
                        return s;
                    }
                    if s == "List::length" && args.len() == 2 {
                        let xs = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{s}({xs})");
                    }
                    if matches!(s.as_str(), "List::Perm" | "List::cons" | "List::append")
                        && args.len() == 3
                        || s == "List::map" && args.len() == 4
                    {
                        let a = render(args[1], view, depth + 1, scope, ROOT, fuel);
                        let b = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{s}({a}, {b})");
                    }
                    if s == "Fin" && args.len() == 1 {
                        let n = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("Fin({n})");
                    }
                    if matches!(s.as_str(), "Fin::val" | "Fin::is_lt") && args.len() == 2 {
                        let x = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{x}.{}", &s["Fin::".len()..]);
                    }
                    if s == "Fin::mk" && args.len() == 3 {
                        let x = render(args[1], view, depth + 1, scope, ROOT, fuel);
                        let h = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("Fin::mk({x}, {h})");
                    }
                    if s == "Subtype"
                        && args.len() == 2
                        && let View::Lambda(_, body) = view(args[0], scope.len())
                        && let Some((_, i, n)) = nat_lt(body, |v| view(v, scope.len() + 1))
                        && matches!(view(i, scope.len() + 1), View::Bound(0))
                    {
                        scope.push(String::new());
                        let bound = render(n, view, depth + 1, scope, ROOT, fuel);
                        scope.pop();
                        return format!("Subtype<initial({bound})>");
                    }
                    if s == "Subtype"
                        && args.len() == 2
                        && let View::App(mem, set) = view(args[0], scope.len())
                        && let View::App(op, _) = view(mem, scope.len())
                        && matches!(view(op, scope.len()), View::Const(s) if s == "Set::Mem")
                    {
                        let set = render(set, view, depth + 1, scope, ROOT, fuel);
                        return format!("Subtype<{set}>");
                    }
                    if matches!(s.as_str(), "Subtype::val" | "Subtype::property") && args.len() == 3
                    {
                        let x = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{x}.{}", &s["Subtype::".len()..]);
                    }
                    if s == "Subtype::mk" && args.len() == 4 {
                        let x = render(args[1], view, depth + 1, scope, ROOT, fuel);
                        let h = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("Subtype::mk({x}, {h})");
                    }
                    if matches!((s.as_str(), args.len()), ("Prod", 2) | ("Prod::mk", 4)) {
                        let lhs = render(args[1], view, depth + 1, scope, ROOT, fuel);
                        let rhs = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("({lhs}, {rhs})");
                    }
                    if matches!(s.as_str(), "Prod::fst" | "Prod::snd") && args.len() == 3 {
                        let pair = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("{pair}.{}", usize::from(s == "Prod::snd"));
                    }
                    if s == "Set" && args.len() == 1 {
                        let ty = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        return format!("Set<{ty}>");
                    }
                    if s == "Set::Mem" && args.len() == 3 {
                        let x = render(args[0], view, depth + 1, scope, ROOT, fuel);
                        let set = render(args[1], view, depth + 1, scope, ROOT, fuel);
                        return format!("member({x}, {set})");
                    }
                    if args.len() == 2 && matches!(s.as_str(), "And" | "Or" | "Iff") {
                        let (op, level) = match s.as_str() {
                            "And" => ("&&", prec::AND),
                            "Or" => ("||", prec::OR),
                            _ => ("<->", prec::IFF),
                        };
                        let lhs =
                            render(args[1], view, depth + 1, scope, Context::left(level), fuel);
                        let rhs = render(
                            args[0],
                            view,
                            depth + 1,
                            scope,
                            ctx.right(level, level + 1),
                            fuel,
                        );
                        return ctx.group(level, format!("{lhs} {op} {rhs}"));
                    }
                    // Infix notation would hide which of two local order
                    // instances is responsible for a failed application.
                    if matches!(
                        s.as_str(),
                        "Preorder::toLE"
                            | "Preorder::toLT"
                            | "PartialOrder::toPreorder"
                            | "SemilatticeSup::toPartialOrder"
                            | "SemilatticeInf::toPartialOrder"
                            | "Lattice::toSemilatticeSup"
                    ) && args.len() == 2
                    {
                        args.pop();
                        break s;
                    }
                    if matches!(s.as_str(), "LT::lt" | "LE::le" | "GT::gt" | "GE::ge")
                        && let [.., witness, _] = args.as_slice()
                        && match view(*witness, scope.len()) {
                            View::Atom(_) | View::Bound(_) => true,
                            View::App(f, _) => matches!(view(f, scope.len()), View::App(head, _)
                                if matches!(view(head, scope.len()), View::Const(name)
                                    if matches!(name.as_str(), "Preorder::toLE" | "Preorder::toLT"))),
                            _ => false,
                        }
                    {
                        args.pop(); // implicit carrier
                        break s;
                    }
                    let op = match (s.as_str(), args.len()) {
                        ("LT::lt", 4) => Some("<"),
                        ("LE::le", 4) => Some("<="),
                        ("Eq", 3) => Some("=="),
                        ("Nat::add" | "Int::add" | "AirRReal::add", 2) => Some("+"),
                        ("Nat::mul" | "Int::mul" | "AirRReal::mul", 2) => Some("*"),
                        ("Nat::sub" | "Int::sub" | "AirRReal::sub", 2) => Some("-"),
                        ("Nat::div" | "AirR::Int::ediv" | "AirRReal::div", 2) => Some("/"),
                        ("Nat::mod" | "AirR::Int::emod", 2) => Some("%"),
                        ("AirRReal::lt", 2) => Some("<"),
                        ("AirRReal::le", 2) => Some("<="),
                        _ => None,
                    };
                    if let Some(op) = op {
                        let lhs = render(args[1], view, depth + 1, scope, TIGHT, fuel);
                        let rhs = render(args[0], view, depth + 1, scope, TIGHT, fuel);
                        let text = format!("{lhs} {op} {rhs}");
                        return ctx.group(prec::COMPARE, text);
                    }
                    if let Some(op) = s.strip_prefix("AirRReal::") {
                        break format!("Real::{op}");
                    }
                    break s;
                }
                View::Atom(s) => break s,
                View::Lambda(domain, body) => {
                    // Show the same function values that a proof can name.
                    scope.push(String::new());
                    let mut current = body;
                    let mut chain = Vec::new();
                    while *fuel > 0
                        && let View::App(f, x) = view(current, scope.len())
                    {
                        *fuel -= 1;
                        chain.push(render(f, view, depth + 1, scope, ROOT, fuel));
                        current = x;
                    }
                    let from_input = matches!(view(current, scope.len()), View::Bound(0));
                    scope.pop();
                    if !from_input {
                        break "…".into();
                    }
                    if chain.is_empty() {
                        let ty = render(domain, view, depth + 1, scope, ROOT, fuel);
                        break format!("Function::id({ty})");
                    }
                    break chain
                        .into_iter()
                        .rev()
                        .reduce(|inner, outer| format!("comp({outer}, {inner})"))
                        .unwrap();
                }
                View::Unknown | View::Param(_) => return "…".into(),
            }
        };
        if args.is_empty() {
            return name;
        }
        let args = args
            .into_iter()
            .rev()
            .map(|x| render(x, view, depth + 1, scope, TIGHT, fuel))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{name}({args})")
    }
    // Leave room for a quantified conclusion even when a premise such
    // as numElts has expanded to a bijection in the checked term.
    render(root, &view, 0, &mut vec![], ROOT, &mut 256)
}

impl ProofState {
    pub(crate) fn statement(
        names: &IndexSet<Name>,
        levels: &[Level],
        exprs: &[Expr],
        binders: &[(NameId, ExprId)],
        goals: impl Iterator<Item = String>,
    ) -> Self {
        let mut state = Self::default();
        for &(name, domain) in binders.iter().take(64) {
            let ty = show(domain, |x, under| {
                raw(names, levels, exprs, x, |i| {
                    state
                        .locals
                        .iter()
                        .rev()
                        .nth((i as usize).checked_sub(under)?)
                        .map(|v| v.name.clone())
                })
            });
            state.locals.push(LocalBinding {
                name: label(names, name),
                ty,
            });
        }
        state.truncated = state.locals.len() < binders.len();
        for goal in goals.take(17) {
            if state.goals.len() == 16 {
                state.truncated = true;
                break;
            }
            state.goals.push(goal);
        }
        state.truncated |= state.locals.iter().any(|b| b.ty.contains('…'))
            || state.goals.iter().any(|g| g.contains('…'));
        state
    }
}
