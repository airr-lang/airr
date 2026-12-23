//! Human-readable views of a single, compiler-generated obligation. Names
//! are for display only and never enter the VC archive or solver input.
use super::*;
use airr_proof_ir::{
    LocalBinding, ProofState,
    vc::{Goal, Node::*},
};
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub(super) struct Labels {
    vars: BTreeMap<usize, LocalBinding>,
    indices: HashMap<usize, String>,
}

impl Labels {
    pub fn binder(&mut self, index: usize, name: &str) {
        self.indices.insert(index, name.into());
    }

    pub fn index(&mut self, value: &V, name: &str) {
        if let Var(id, _) = value.node() {
            self.binder(*id, name);
        }
    }

    fn bind(&mut self, value: &V, name: String, ty: String) {
        if let Var(id, _) = value.node() {
            self.vars.entry(*id).or_insert(LocalBinding { name, ty });
        }
    }

    pub fn record(&mut self, base: &str, value: &Term) {
        let Term::Record(record) = value else { return };
        for (field, value) in &record.fields {
            let name = format!("{base}.{field}");
            match value {
                Term::Int(x) => self.bind(x, name, "i64".into()),
                Term::Word(t, x) => self.bind(x, name, format!("{t:?}")),
                Term::Bool(x) => self.bind(x, name, "bool".into()),
                Term::Seq(xs) => {
                    self.bind(&xs.len, format!("{name}.len()"), "i64".into());
                    self.bind(&xs.data, name, format!("Vec<{}>", xs.element));
                }
                _ => (),
            }
        }
    }

    pub fn parameters(&mut self, f: &Function<'_>, vars: &Env) {
        for p in &f.parameters {
            let Some(value) = vars.get(p.name) else {
                continue;
            };
            let Some(ty) = &p.ty else { continue };
            let name = if p.mutable {
                format!("old({})", p.name)
            } else {
                p.name.into()
            };
            match value {
                Term::Record(_) => self.record(&name, value),
                Term::Abstract(receiver) => {
                    for (method, result) in &receiver.fields {
                        let label = format!("{name}.{method}()");
                        match result {
                            Term::Int(x) => self.bind(x, label, "i64".into()),
                            Term::Word(t, x) => self.bind(x, label, format!("{t:?}")),
                            Term::Bool(x) => self.bind(x, label, "bool".into()),
                            Term::Element(t, x) => self.bind(x, label, t.clone()),
                            _ => (),
                        }
                    }
                    for (method, data) in &receiver.indexed {
                        self.bind(data, format!("{name}.{method}"), "Array".into());
                    }
                }
                Term::Seq(xs) => {
                    self.bind(&xs.data, name, ty.to_string());
                    self.bind(&xs.len, format!("{}.len()", p.name), "usize".into());
                }
                Term::Int(x)
                | Term::Word(_, x)
                | Term::Float(_, x, _)
                | Term::Bool(x)
                | Term::Finite(x)
                | Term::Element(_, x) => self.bind(x, name, ty.to_string()),
                _ => (),
            }
        }
    }

    // A by-value parameter can change locally too. The entry symbol still
    // denotes its original value in the hypotheses and the expanded goal.
    pub fn reassigned(&mut self, names: &HashSet<String>) {
        for binding in self.vars.values_mut() {
            if names.contains(&binding.name) {
                binding.name = format!("old({})", binding.name);
            }
        }
    }

    // A loop head and each mutable call introduce fresh values. Display
    // different versions separately even if all have the same source name.
    pub fn version(&mut self, name: &str, value: &Term) {
        let (x, ty) = match value {
            Term::Seq(xs) => (&xs.data, format!("Vec<{}>", xs.element)),
            Term::Int(x) => (x, "i64".into()),
            Term::Float(fmt, x, _) => (x, fmt.name().into()),
            Term::Word(t, x) => (x, format!("{t:?}")),
            Term::Bool(x) => (x, "bool".into()),
            _ => return,
        };
        if let Var(id, _) = x.node() {
            self.bind(x, format!("{name}@{id}"), ty);
        }
    }
}

struct Printer<'a> {
    expand: Option<&'a Conditions>,
    labels: Option<&'a Labels>,
    shifts: Vec<(&'a V, &'a V, &'static str, usize)>,
    used: BTreeMap<usize, LocalBinding>,
    bound: Vec<usize>,
    truncated: bool,
}

impl Printer<'_> {
    fn index(&self, id: usize) -> String {
        self.labels
            .and_then(|l| l.indices.get(&id))
            .cloned()
            .unwrap_or_else(|| format!("?i{id}"))
    }

    fn formula(&mut self, x: &V) -> String {
        self.render(x, 0, 0, &mut 192)
    }

    fn render(&mut self, x: &V, precedence: u8, depth: u8, fuel: &mut usize) -> String {
        if depth >= 24 || *fuel == 0 {
            self.truncated = true;
            return "…".into();
        }
        *fuel -= 1;
        let x = self.expand.map_or(x, |vc| vc.unfold_alias(x));
        let node = x.node();
        // Only abbreviate the actual shared definition. An unrelated if
        // with similar branches must still print as an if.
        if matches!(node, If(..))
            && let Some(&(_, operand, op, count)) = self
                .shifts
                .iter()
                .find(|(expr, ..)| std::ptr::eq(expr.node(), node))
            && let Some(binding) = self.labels.and_then(|labels| labels.vars.get(&count))
        {
            self.used.entry(count).or_insert_with(|| binding.clone());
            let lhs = self.render(operand, 8, depth + 1, fuel);
            return format!("({lhs} {op} {})", binding.name);
        }
        let mut part = |x, p| self.render(x, p, depth + 1, fuel);
        let mut binary = |a, op, b, p: u8| {
            let right = if op == "->" { p } else { p + 1 };
            let s = format!("{} {op} {}", part(a, p + 1), part(b, right));
            if precedence > p { format!("({s})") } else { s }
        };
        match node {
            Int(n) => n.to_string(),
            Bool(b) => b.to_string(),
            Var(id, sort) => {
                if self.bound.contains(id) {
                    return self.index(*id);
                }
                let binding = self.used.entry(*id).or_insert_with(|| {
                    self.labels
                        .and_then(|l| l.vars.get(id))
                        .cloned()
                        .unwrap_or_else(|| LocalBinding {
                            name: self
                                .labels
                                .and_then(|l| l.indices.get(id))
                                .cloned()
                                .unwrap_or_else(|| format!("?v{id}")),
                            ty: format!("{sort:?}"),
                        })
                });
                binding.name.clone()
            }
            Add(a, b) => binary(a, "+", b, 6),
            Sub(a, b) => match x.as_remainder() {
                Some((n, d)) => binary(n, "%", d, 7),
                None => binary(a, "-", b, 6),
            },
            Mul(a, b) => binary(a, "*", b, 7),
            DivPos(a, k) => binary(a, "/", &V::from(i64::from(k.get())), 7),
            Div(a, b) => binary(a, "/", b, 7),
            Lt(a, b) => binary(a, "<", b, 5),
            Le(a, b) => binary(a, "<=", b, 5),
            Eq(a, b) if a.ty() == Sort::Bool => binary(a, "<->", b, 1),
            Eq(a, b) => binary(a, "==", b, 5),
            And(a, b) => binary(a, "&&", b, 4),
            Or(a, b) => binary(a, "||", b, 3),
            Implies(a, b) => binary(a, "->", b, 2),
            Not(a) => match a.node() {
                Eq(a, b) => binary(a, "!=", b, 5),
                _ => format!("!{}", part(a, 8)),
            },
            All(id, body) => {
                self.bound.push(*id);
                let body = self.render(body, 0, depth + 1, fuel);
                self.bound.pop();
                let text = format!("forall |{}: Int| {body}", self.index(*id));
                if precedence > 0 {
                    format!("({text})")
                } else {
                    text
                }
            }
            If(a, b, c) => format!("if({}, {}, {})", part(a, 0), part(b, 0), part(c, 0)),
            Read(a, b) => format!("{}[{}]", part(a, 8), part(b, 0)),
            Write(a, b, c) => format!("write({}, {}, {})", part(a, 0), part(b, 0), part(c, 0)),
            Offset(a, b) => format!("offset({}, {})", part(a, 0), part(b, 0)),
            Append(a, b, c) => format!("append({}, {}, {})", part(a, 0), part(b, 0), part(c, 0)),
            Counts(a, b) => format!("counts({}, {})", part(a, 0), part(b, 0)),
            Transfer(a, b, c) => {
                format!("transfer({}, {}, {})", part(a, 0), part(b, 0), part(c, 0))
            }
            Sum(a, b) => format!("sum({}, {})", part(a, 0), part(b, 0)),
            _ => {
                self.truncated = true;
                "…".into()
            }
        }
    }
}

/// Compare the exact terms used by apply. Show a local alias by its own name
/// even if unfolding it would make both sides print identically.
pub(super) fn mismatch(
    solver: &Solver,
    s: &State,
    theorem: &V,
    goal: &V,
    (a, b): (&V, &V),
) -> String {
    let mut labels = solver.labels.clone();
    for (name, value) in &s.vars {
        labels.version(name, value);
    }
    let mut printer = Printer {
        expand: None,
        labels: Some(&labels),
        shifts: vec![],
        used: BTreeMap::new(),
        bound: vec![],
        truncated: false,
    };
    format!(
        "First difference: {} vs {}. Instantiated: {}. Goal: {}",
        printer.formula(a),
        printer.formula(b),
        printer.formula(theorem),
        printer.formula(goal)
    )
}

fn printer<'a>(vc: &'a Conditions, host: Option<&'a Solver>) -> Printer<'a> {
    Printer {
        expand: Some(vc),
        labels: host.map(|s| &s.labels),
        shifts: host
            .into_iter()
            .flat_map(|s| &s.shifts)
            .map(|((operand, count, _, left), (value, _))| {
                let op = if *left { "<<" } else { ">>" };
                (vc.unfold_alias(value), operand, op, *count)
            })
            .collect(),
        used: BTreeMap::new(),
        bound: vec![],
        truncated: false,
    }
}

#[cfg(feature = "compiler")]
pub(super) fn profile_term(vc: &Conditions, host: Option<&Solver>, x: &V) -> String {
    printer(vc, host).render(x, 0, 0, &mut 24)
}

pub(super) fn state(vc: &Conditions, host: Option<&Solver>, goal: &Goal) -> ProofState {
    let mut printer = printer(vc, host);
    let goals = vec![printer.formula(&goal.conclusion)];
    // Preserve entry assumptions and the most recent path conditions.
    let mut facts = vec![];
    for (i, fact) in goal.facts.iter().enumerate() {
        if i >= 12 && i + 12 < goal.facts.len() {
            printer.truncated = true;
            continue;
        }
        facts.push(printer.formula(fact));
    }
    ProofState {
        goals,
        facts,
        truncated: printer.truncated || printer.used.len() > 64,
        locals: printer.used.into_values().take(64).collect(),
        ..ProofState::default()
    }
}
