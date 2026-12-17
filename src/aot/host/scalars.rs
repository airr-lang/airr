use crate::{
    check::{Checked, Instruction, Step},
    diagnostic::Diagnostic,
    dialect::Rewrites,
    value::{BigOp, Operator, RegexOp, Ty},
};

pub(super) fn regex(step: &Step, op: RegexOp, args: &[usize]) -> Option<String> {
    Some(match (op, args) {
        (RegexOp::Compile, [text]) => {
            let loc = Diagnostic::new("RegexError", step.pos, "").at(&step.source);
            format!(
                "airr_std::pattern::Pattern::new(&_value{text}).map_err(|e| format!(\"{{}}{{e}}\", {loc:?}))?"
            )
        }
        (RegexOp::Test, [re, text]) => format!("_value{re}.is_match(&_value{text})"),
        (RegexOp::Next, [re, text, start, end]) => format!(
            "airr_std::pattern::next_match(&_value{re}, &_value{text}, _value{start}, _value{end})"
        ),
        (RegexOp::Replace | RegexOp::ReplaceAll, [re, text, replacement]) => {
            let method = if op == RegexOp::Replace {
                "replace"
            } else {
                "replace_all"
            };
            format!("_value{re}.{method}(&_value{text}, &*_value{replacement}).into_owned()")
        }
        _ => return None,
    })
}

// Keep the machine integer for num-bigint's scalar multiplication overload.
pub(super) fn scalar_multipliers(p: &Checked, rw: &mut Rewrites) {
    for (id, step) in p.steps.iter().enumerate() {
        let op = rw.instructions.get(&id).unwrap_or(&step.instruction);
        if let Instruction::Apply(Operator::Big(BigOp::Mul), args) = op {
            for i in [1, 0] {
                let arg = args[i];
                let from = rw
                    .instructions
                    .get(&arg)
                    .unwrap_or(&p.steps[arg].instruction);
                if let Instruction::Apply(Operator::Big(BigOp::FromInt), input) = from {
                    let args = vec![args[1 - i], input[0]];
                    rw.instructions
                        .insert(id, Instruction::Apply(Operator::Big(BigOp::Mul), args));
                    break;
                }
            }
        }
    }
}

pub(super) fn bigint(
    step: &Step,
    op: BigOp,
    args: &[usize],
    take: impl Fn(usize) -> Option<String>,
    steps: &[Step],
) -> Option<String> {
    let operand = |id: usize| take(id).unwrap_or_else(|| format!("&_value{id}"));
    Some(match (op, args) {
        (BigOp::Parse, [text]) => {
            let loc = Diagnostic::new("ParseError", step.pos, "").at(&step.source);
            format!(
                "_value{text}.parse::<airr_std::BigInt>().map_err(|e| format!(\"{{}}{{e}}\", {loc:?}))?"
            )
        }
        (BigOp::FromInt, [n]) => format!("airr_std::BigInt::from(_value{n})"),
        (BigOp::Text, [n]) => format!("_value{n}.to_string()"),
        (BigOp::Neg, [n]) => format!("-{}", operand(*n)),
        (BigOp::Mul, [a, b]) if steps[*b].ty == Ty::I64 => {
            format!("{} * _value{b}", operand(*a))
        }
        (_, [a, b]) => {
            let symbol = match op {
                BigOp::Add => "+",
                BigOp::Sub => "-",
                BigOp::Mul => "*",
                BigOp::Div => "/",
                BigOp::Rem => "%",
                BigOp::Eq => "==",
                BigOp::Ne => "!=",
                BigOp::Lt => "<",
                BigOp::Le => "<=",
                BigOp::Gt => ">",
                BigOp::Ge => ">=",
                _ => return None,
            };
            let expr = format!("{} {symbol} {}", operand(*a), operand(*b));
            if matches!(op, BigOp::Div | BigOp::Rem) {
                let error =
                    Diagnostic::new("DivisionByZeroError", step.pos, "integer division by zero")
                        .at(&step.source);
                format!(
                    "{{ if _value{b}.sign() == airr_std::Sign::NoSign {{ return Err({error:?}.into()); }} {expr} }}"
                )
            } else {
                expr
            }
        }
        _ => return None,
    })
}

pub(in crate::aot) fn natural(op: crate::value::NatOp, a: &str, b: Option<&str>) -> Option<String> {
    use crate::value::NatOp::*;
    Some(match op {
        Tag => format!("({a}).tag()"),
        ToIndex => format!("({a}).to_index()"),
        FromIndex => format!("airr_std::Nat::from_index({a})"),
        Even => format!("({a}).is_even()"),
        Pred => format!("({a}).pred()"),
        Succ => format!("({a}).succ()"),
        Add | Sub | Mul | Rem => {
            let method = match op {
                Add => "plus",
                Sub => "minus",
                Mul => "times",
                _ => "modulo",
            };
            format!("({a}).{method}(&({}))", b?)
        }
        Eq | Ne | Lt | Le | Gt | Ge => {
            let symbol = match op {
                Eq => "==",
                Ne => "!=",
                Lt => "<",
                Le => "<=",
                Gt => ">",
                Ge => ">=",
                _ => return None,
            };
            format!("(({a}) {symbol} ({}))", b?)
        }
    })
}
