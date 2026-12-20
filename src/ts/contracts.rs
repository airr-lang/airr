//! Public JS callers cannot supply AirR proofs. Lower the verifier's typed
//! entry formulas against checked values, before entering the private body.
use super::{Diagnostic, Emitter, Position, Ty, expression::FAIL, quote};
use crate::{
    check::{EntryGuards, GuardField},
    modules::Project,
    parser::Function,
};
use airr_proof_ir::vc::{Node, Sort, V};

// Keep guard arithmetic consistent with the native entry's checked i128.
// The helper names cannot be shadowed by AirR parameters (e.g. BigInt).
const BIG: &str = "const $big = BigInt;";

const ALL: &str = r#"function $guardAll(lo: bigint, hi: bigint, test: (i: bigint) => boolean): boolean {
  for (let i = lo; i < hi; i++) if (!test(i)) return false;
  return true;
}"#;

const CHECKED: &str = r#"function $guard128(n: bigint, message: string): bigint {
  return BigInt.asIntN(128, n) === n ? n : $fail(message);
}"#;

const DIV: &str = r#"function $guardDiv(a: bigint, b: bigint, message: string): bigint {
  if (b === 0n) $fail(message);
  const q = a / b;
  return $guard128(a % b < 0n ? q + (b < 0n ? 1n : -1n) : q, message);
}"#;

const READ: &str = r#"function $guardRead(xs: readonly (number | bigint)[], i: bigint, message: string): bigint {
  if (i < 0n || i >= BigInt(xs.length)) $fail(message);
  return BigInt(xs[Number(i)]!);
}"#;

pub(super) fn entry(
    emitter: &mut Emitter,
    project: &Project<'_>,
    f: &Function<'_>,
    types: &[Ty],
    args: &mut [String],
) -> Result<Vec<(Position, String)>, Diagnostic> {
    let mut lines = vec![];
    if f.contract.requires.is_empty() {
        return Ok(lines);
    }
    let unsupported = |pos| {
        Diagnostic::new(
            "BackendError",
            pos,
            format!(
                "cannot export {} to TypeScript: cannot generate an equivalent guard for requires",
                f.name
            ),
        )
    };
    let session = project.contracts.borrow();
    let guards = session
        .entry_guards(0, f)
        .ok_or_else(|| unsupported(f.pos))?;
    // Complete every conversion before testing the first condition. A getter
    // must not supply a different value when the private function is called.
    for (i, arg) in args.iter_mut().enumerate() {
        lines.push((f.pos, format!("const $arg{i} = {arg};")));
        *arg = format!("$arg{i}");
    }
    emitter.helpers.insert(FAIL);
    for (n, (clause, guard)) in f
        .contract
        .requires
        .iter()
        .zip(&guards.conditions)
        .enumerate()
    {
        let text = quote(
            &Diagnostic::new(
                "ContractError",
                clause.pos,
                format!("precondition {} failed for {}", n + 1, f.name),
            )
            .at(&project.modules[0].artifact_source),
        );
        let message = format!("$requires{n}");
        let test = Guard {
            guards,
            types,
            emitter,
            indices: vec![],
            message: &message,
        }
        .expression(guard)
        .ok_or_else(|| unsupported(clause.pos))?;
        lines.push((clause.pos, format!("const {message} = {text};")));
        lines.push((clause.pos, format!("if (!({test})) $fail({message});")));
    }
    Ok(lines)
}

struct Guard<'a> {
    guards: &'a EntryGuards,
    types: &'a [Ty],
    emitter: &'a mut Emitter,
    indices: Vec<usize>,
    message: &'a str,
}

impl Guard<'_> {
    fn variable(&mut self, x: &V, sort: Sort) -> Option<String> {
        let (i, field) = self.guards.parameter(x)?;
        let name = format!("$arg{i}");
        let int = match (self.types.get(i)?, field, sort) {
            (Ty::Bool, GuardField::Scalar, Sort::Bool) => return Some(name),
            (
                Ty::I64 | Ty::Usize | Ty::RustNumber(super::RustNumber::U64),
                GuardField::Scalar,
                Sort::Int,
            ) => {
                return Some(name);
            }
            (t, GuardField::Scalar, Sort::Int) if t.integer_bits().is_some() => name,
            (Ty::Vector(_), GuardField::Length, Sort::Int) => format!("{name}.length"),
            (Ty::Enum(e), field, sort) => {
                let tag = match e.0.name.as_str() {
                    "Option" => "Some",
                    "Result" => "Ok",
                    _ => return None,
                };
                match (field, sort) {
                    (GuardField::Tag, Sort::Bool) => {
                        return Some(format!(r#"({name}.tag === "{tag}")"#));
                    }
                    (GuardField::Payload, Sort::Int) => {
                        format!(r#"{name}.tag === "{tag}" ? {name}.value : 0n"#)
                    }
                    (GuardField::Error, Sort::Int) if tag == "Ok" => {
                        format!(r#"{name}.tag === "Err" ? {name}.error : 0n"#)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        self.emitter.helpers.insert(BIG);
        Some(format!("$big({int})"))
    }

    fn expression(&mut self, x: &V) -> Option<String> {
        use Node::*;
        let message = self.message;
        Some(match x.node() {
            Var(k, Sort::Int) if self.indices.contains(k) => format!("$index{k}"),
            Var(_, sort) => self.variable(x, *sort)?,
            Int(n) => format!("{n}n"),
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
                    Eq(..) => "===",
                    And(..) => "&&",
                    _ => "||",
                };
                format!("({} {op} {})", self.expression(a)?, self.expression(b)?)
            }
            Add(a, b) | Sub(a, b) | Mul(a, b) => {
                self.emitter.helpers.insert(CHECKED);
                let op = match x.node() {
                    Add(..) => "+",
                    Sub(..) => "-",
                    _ => "*",
                };
                format!(
                    "$guard128({} {op} {}, {message})",
                    self.expression(a)?,
                    self.expression(b)?
                )
            }
            Div(a, _) | DivPos(a, _) => {
                self.emitter.helpers.extend([DIV, CHECKED]);
                let b = match x.node() {
                    Div(_, b) => self.expression(b)?,
                    DivPos(_, k) => format!("{k}n"),
                    _ => unreachable!(),
                };
                format!("$guardDiv({}, {b}, {message})", self.expression(a)?)
            }
            Read(data, index) => {
                let (i, GuardField::Data) = self.guards.parameter(data)? else {
                    return None;
                };
                let Ty::Vector(element) = self.types.get(i)? else {
                    return None;
                };
                element.ty().integer_bits()?;
                self.emitter.helpers.insert(READ);
                format!(
                    "$guardRead($arg{i}, {}, {message})",
                    self.expression(index)?
                )
            }
            All(id, formula) => {
                let (lo, hi, body) = EntryGuards::range(*id, formula)?;
                let lo = self.expression(lo)?;
                let hi = self.expression(hi)?;
                self.indices.push(*id);
                let test = self.expression(body)?;
                self.indices.pop();
                self.emitter.helpers.insert(ALL);
                format!("$guardAll({lo}, {hi}, $index{id} => {test})")
            }
            _ => return None,
        })
    }
}
