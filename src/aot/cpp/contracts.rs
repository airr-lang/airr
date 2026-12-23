//! Public callers have no AirR proof. Use the verifier's typed conditions
//! after input conversion and before any body effect or proved operation.
use super::{Emitter, Project, Ty, host, quote};
use crate::{
    check::{EntryGuards, GuardField},
    diagnostic::{Diagnostic, Position},
    parser::{ConstLiteral, Function, TypeName},
};
use airr_proof_ir::vc::{Node, Sort, V};
use std::{collections::BTreeSet, fmt::Write};

// Match the checked i128 arithmetic of Rust entry guards. This target's
// GCC and Clang provide __int128_t. No wide helper is needed for an i64
// comparison. Check before computing, even on an invalid external input.
const ADD: &str = r#"static __int128_t airr_guard_add(__int128_t a, __int128_t b, std::string_view reason) {
    constexpr auto lo = std::numeric_limits<__int128_t>::min();
    constexpr auto hi = std::numeric_limits<__int128_t>::max();
    if ((b > 0 && a > hi - b) || (b < 0 && a < lo - b))
        throw std::runtime_error(std::string(reason));
    return a + b;
}"#;
const SUB: &str = r#"static __int128_t airr_guard_sub(__int128_t a, __int128_t b, std::string_view reason) {
    constexpr auto lo = std::numeric_limits<__int128_t>::min();
    constexpr auto hi = std::numeric_limits<__int128_t>::max();
    if ((b > 0 && a < lo + b) || (b < 0 && a > hi + b))
        throw std::runtime_error(std::string(reason));
    return a - b;
}"#;
const MUL: &str = r#"static __int128_t airr_guard_mul(__int128_t a, __int128_t b, std::string_view reason) {
    constexpr auto lo = std::numeric_limits<__int128_t>::min();
    constexpr auto hi = std::numeric_limits<__int128_t>::max();
    if (a > 0 ? b < lo / a || b > hi / a : a < 0 && (b > 0 ? a < lo / b : b < hi / a))
        throw std::runtime_error(std::string(reason));
    return a * b;
}"#;
const DIV: &str = r#"static __int128_t airr_guard_div(__int128_t a, __int128_t b, std::string_view reason) {
    if (b == 0 || (a == std::numeric_limits<__int128_t>::min() && b == -1))
        throw std::runtime_error(std::string(reason));
    auto q = a / b;
    return a % b < 0 ? q + (b < 0 ? 1 : -1) : q;
}"#;
const READ: &str = r#"template<class T>
static __int128_t airr_guard_read(const std::vector<T>& xs, __int128_t i, std::string_view reason) {
    if (i < 0 || i >= xs.size()) throw std::runtime_error(std::string(reason));
    return xs[static_cast<std::size_t>(i)];
}"#;

pub(super) fn entry(
    emitter: &mut Emitter,
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
    types: &[Ty],
    args: &[&str],
) -> Result<(), String> {
    let contract = &f.contract;
    if contract.requires.is_empty() && contract.slices.is_empty() {
        return Ok(());
    }
    let module = &project.modules[owner];
    let unsupported = |pos| {
        Diagnostic::new(
            "AbiError",
            pos,
            format!(
                "cannot export {} to C++: cannot generate an equivalent guard for requires",
                f.name
            ),
        )
        .at(&module.source)
    };
    let mut check =
        |pos: Position, invalid: String, detail: String, helpers: BTreeSet<&'static str>| {
            emitter.mark(&module.source, pos.line);
            #[cfg(any(feature = "lsp", feature = "web-packages"))]
            if project.cfg.editor && owner == 0 {
                emitter.sites.push((emitter.code.len(), pos));
            }
            let message = Diagnostic::new("ContractError", pos, detail).at(&module.artifact_source);
            let mut reason = quote(&message);
            emitter.code.push_str("    if (");
            if !helpers.is_empty() {
                emitter
                    .includes
                    .extend(["limits", "stdexcept", "string", "string_view"]);
                emitter.helpers.extend(helpers);
                write!(
                    emitter.code,
                    "constexpr std::string_view reason = {reason}; "
                )
                .unwrap();
                reason = "std::string(reason)".into();
            }
            if f.extern_c {
                writeln!(emitter.code, "{invalid}) return 1;").unwrap();
            } else {
                emitter.includes.insert("stdexcept");
                writeln!(
                    emitter.code,
                    "{invalid}) throw std::runtime_error({reason});"
                )
                .unwrap();
            }
        };

    // Slice lengths are independent of explicit requires clauses. The
    // implicit length of the first slice is already its actual size.
    let parameter = |name: &str| f.parameters.iter().position(|p| p.name == name);
    for (p, id) in f.parameters.iter().zip(args) {
        let Some(bound) = contract.slices.get(p.name) else {
            continue;
        };
        let expected = match bound {
            TypeName::Const(ConstLiteral::Integer(n)) => integer(*n),
            TypeName::Named(n) => {
                if let Some((length, src)) = contract.implicit
                    && length == n
                {
                    if src == p.name {
                        continue;
                    }
                    parameter(src).map(|i| format!("{}.size()", args[i]))
                } else {
                    parameter(n).and_then(|i| scalar(&types[i], args[i].to_owned()))
                }
            }
            _ => None,
        }
        .ok_or_else(|| unsupported(f.pos))?;
        check(
            f.pos,
            format!("__int128_t({id}.size()) != {expected}"),
            format!("slice length failed for {}.{}", f.name, p.name),
            BTreeSet::new(),
        );
    }
    if contract.requires.is_empty() {
        return Ok(());
    }
    let session = project.contracts.borrow();
    let guards = session
        .entry_guards(owner, f)
        .ok_or_else(|| unsupported(f.pos))?;
    for (n, (clause, guard)) in contract.requires.iter().zip(&guards.conditions).enumerate() {
        let detail = format!("precondition {} failed for {}", n + 1, f.name);
        let mut expr = Guard {
            guards,
            types,
            args,
            indices: vec![],
            helpers: BTreeSet::new(),
        };
        let invalid = expr
            .violation(guard)
            .ok_or_else(|| unsupported(clause.pos))?;
        check(clause.pos, invalid, detail, expr.helpers);
    }
    Ok(())
}

fn integer(n: i128) -> Option<String> {
    match i64::try_from(n) {
        Ok(i64::MIN) => Some("INT64_MIN".into()),
        Ok(n) => Some(n.to_string()),
        Err(_) => {
            let magnitude = u64::try_from(n.unsigned_abs()).ok()?;
            let sign = if n < 0 { "-" } else { "" };
            Some(format!("({sign}__int128_t{{{magnitude}ULL}})"))
        }
    }
}

fn scalar(ty: &Ty, value: String) -> Option<String> {
    match ty {
        Ty::I64 | Ty::U8 => Some(value),
        Ty::Usize => Some(format!("__int128_t({value})")),
        _ => None,
    }
}

struct Guard<'a> {
    guards: &'a EntryGuards,
    types: &'a [Ty],
    args: &'a [&'a str],
    indices: Vec<usize>,
    helpers: BTreeSet<&'static str>,
}

impl Guard<'_> {
    fn violation(&mut self, goal: &V) -> Option<String> {
        Some(match goal.node() {
            Node::Le(a, b) => format!("{} < {}", self.expression(b)?, self.expression(a)?),
            Node::Lt(a, b) => format!("{} <= {}", self.expression(b)?, self.expression(a)?),
            Node::Eq(a, b) => format!("{} != {}", self.expression(a)?, self.expression(b)?),
            _ => format!("!{}", self.expression(goal)?),
        })
    }

    fn variable(&self, x: &V, sort: Sort) -> Option<String> {
        let (i, field) = self.guards.parameter(x)?;
        let name = (*self.args.get(i)?).to_owned();
        let ty = self.types.get(i)?;
        match (field, sort) {
            (GuardField::Scalar, Sort::Bool) if *ty == Ty::Bool => Some(name),
            (GuardField::Scalar, Sort::Int) => scalar(ty, name),
            (GuardField::Length, Sort::Int) if matches!(ty, Ty::Vector(_)) => {
                Some(format!("__int128_t({name}.size())"))
            }
            (GuardField::Tag, Sort::Bool) if host::option_item(ty).is_some() => {
                Some(format!("{name}.has_value()"))
            }
            (GuardField::Payload, Sort::Int) => {
                scalar(host::option_item(ty)?, format!("{name}.value_or(0)"))
            }
            _ => None,
        }
    }

    fn expression(&mut self, x: &V) -> Option<String> {
        use Node::*;
        Some(match x.node() {
            Var(k, Sort::Int) if self.indices.contains(k) => format!("index{k}"),
            Var(_, sort) => self.variable(x, *sort)?,
            Int(n) => integer(*n)?,
            Bool(b) => b.to_string(),
            If(c, a, b) => format!(
                "({} ? {} : {})",
                self.expression(c)?,
                self.expression(a)?,
                self.expression(b)?
            ),
            Not(a) => format!("!({})", self.expression(a)?),
            Implies(a, b) => format!("(!({}) || {})", self.expression(a)?, self.expression(b)?),
            Lt(a, b) | Le(a, b) | Eq(a, b) | And(a, b) | Or(a, b) => {
                let op = match x.node() {
                    Lt(..) => "<",
                    Le(..) => "<=",
                    Eq(..) => "==",
                    And(..) => "&&",
                    _ => "||",
                };
                format!("({} {op} {})", self.expression(a)?, self.expression(b)?)
            }
            Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) => {
                let (helper, op) = match x.node() {
                    Add(..) => (ADD, "add"),
                    Sub(..) => (SUB, "sub"),
                    Mul(..) => (MUL, "mul"),
                    _ => (DIV, "div"),
                };
                self.helpers.insert(helper);
                format!(
                    "airr_guard_{op}({}, {}, reason)",
                    self.expression(a)?,
                    self.expression(b)?
                )
            }
            DivPos(a, k) => {
                self.helpers.insert(DIV);
                format!("airr_guard_div({}, {k}, reason)", self.expression(a)?)
            }
            Read(data, index) => {
                let (i, GuardField::Data) = self.guards.parameter(data)? else {
                    return None;
                };
                let Ty::Vector(item) = self.types.get(i)? else {
                    return None;
                };
                item.ty().integer_bits()?;
                self.helpers.insert(READ);
                format!(
                    "airr_guard_read({}, {}, reason)",
                    self.args.get(i)?,
                    self.expression(index)?
                )
            }
            All(id, formula) => {
                let (lo, hi, body) = EntryGuards::range(*id, formula)?;
                // Pass read-only arguments explicitly. A capturing lambda
                // would copy vectors or borrow mutable inputs in Safe C++.
                let outer = std::mem::take(&mut self.helpers);
                let lo = self.expression(lo)?;
                let hi = self.expression(hi)?;
                self.indices.push(*id);
                let invalid = self.violation(body)?;
                self.indices.pop();
                let names = self
                    .args
                    .iter()
                    .map(|name| (*name).to_owned())
                    .chain(self.indices.iter().map(|id| format!("index{id}")))
                    .chain((!self.helpers.is_empty()).then(|| "reason".into()))
                    .collect::<Vec<_>>();
                self.helpers.extend(outer);
                let params = names
                    .iter()
                    .map(|name| format!("[[maybe_unused]] const auto& {name}"))
                    .collect::<Vec<_>>();
                format!(
                    "([]({}) {{\n        for (__int128_t index{id} = {lo}, end{id} = {hi}; index{id} < end{id}; ++index{id}) {{\n            if ({invalid}) return false;\n        }}\n        return true;\n    }}({}))",
                    params.join(", "),
                    names.join(", ")
                )
            }
            _ => return None,
        })
    }
}
