//! Keep the checked block boundaries: the interpreter and compiled function
//! charge the same steps before entering a block, including its terminator.
use super::{Checked, Inputs, Instruction, Operator, RustNumber, Terminator, Ty, Value};
use crate::value::EnumType;
use std::fmt::Write;

// Limit temporary register storage and source size independently of fuel.
// Bigger programs can still run in the interpreter.
const MAX_SLOTS: usize = 65_536;
const MAX_SOURCE: usize = 256 * 1024;

fn tuple(items: impl Iterator<Item = String>) -> String {
    let mut result = String::from("(");
    for item in items {
        write!(result, "{item},").unwrap();
    }
    result.push(')');
    result
}

fn fields<'a>(types: impl Iterator<Item = &'a Ty>, budget: &mut usize) -> Option<String> {
    let items = types
        .map(|ty| initial(ty, budget))
        .collect::<Option<Vec<_>>>()?;
    Some(tuple(items.into_iter()))
}

// Model records and enums with Copy fields. Reserve space
// for all variants; only the active one can be projected.
fn initial(ty: &Ty, budget: &mut usize) -> Option<String> {
    *budget = budget.checked_sub(1)?;
    Some(match ty {
        Ty::I64 => "0i64".into(),
        Ty::Usize | Ty::String => "0usize".into(),
        Ty::U8 => "0u8".into(),
        Ty::RustNumber(n) => format!("0{}", n.name()),
        Ty::Char => "'\\0'".into(),
        Ty::F64 => "0f64".into(),
        Ty::Bool => "false".into(),
        Ty::Null => "()".into(),
        // Recursive payloads cannot be encoded as fixed-width Copy slots.
        Ty::Struct(s) if s.is_box() => return None,
        Ty::Struct(_) if ty.array_parts().is_some() => {
            let (item, len) = ty.array_parts()?;
            let before = *budget;
            let value = initial(item, budget)?;
            *budget = budget.checked_sub((before - *budget).checked_mul(len.saturating_sub(1))?)?;
            format!("[{value};{len}]")
        }
        Ty::Struct(s) => fields(s.0.fields.iter().map(|f| &f.ty), budget)?,
        Ty::Enum(e) => variant(e, None, budget)?,
        _ => return None,
    })
}

fn variant(e: &EnumType, active: Option<(usize, String)>, budget: &mut usize) -> Option<String> {
    let mut values = vec![format!("{}i64", active.as_ref().map_or(0, |p| p.0))];
    for (i, v) in e.0.variants.iter().enumerate() {
        values.push(match &active {
            Some((tag, value)) if *tag == i => value.clone(),
            _ => fields(v.fields.iter(), budget)?,
        });
    }
    Some(tuple(values.into_iter()))
}

fn construct_variant(e: &EnumType, tag: usize, fields: String) -> Option<String> {
    let mut budget = MAX_SLOTS;
    variant(e, Some((tag, fields)), &mut budget)
}

fn aggregate(ty: &Ty, fields: Vec<String>) -> String {
    if ty.array_parts().is_none() {
        return tuple(fields.into_iter());
    }
    if let Some(first) = fields.first()
        && fields.iter().all(|f| f == first)
    {
        return format!("[{first};{}]", fields.len());
    }
    format!("[{}]", fields.join(","))
}

fn literal(value: &Value, inputs: &mut Inputs) -> Option<String> {
    match value {
        Value::Null => Some("()".into()),
        Value::Struct(_, items) | Value::Variant(_, _, items) => {
            let fields = items
                .0
                .iter()
                .map(|v| literal(v, inputs))
                .collect::<Option<Vec<_>>>()?;
            if let Value::Variant(e, tag, _) = value {
                construct_variant(e, *tag, tuple(fields.into_iter()))
            } else {
                Some(aggregate(&value.ty(), fields))
            }
        }
        _ => {
            let n = inputs.push(value)?;
            Some(match value {
                Value::I128(_) | Value::U128(_) => format!(
                    "(input[{n}] as u128 | (input[{}] as u128) << 64) as {:?}",
                    n + 1,
                    value.ty()
                ),
                Value::Char(_) => format!("char::from_u32(input[{n}] as u32).unwrap()"),
                Value::F32(_) => format!("f32::from_bits(input[{n}] as u32)"),
                Value::F64(_) => format!("f64::from_bits(input[{n}])"),
                Value::Bool(_) => format!("input[{n}] != 0"),
                _ => format!("input[{n}] as _"),
            })
        }
    }
}

fn output(ty: &Ty, name: &str) -> Option<String> {
    if let Some((item, _)) = ty.array_parts() {
        let inner = output(item, "item")?;
        return Some(format!("for item in {name} {{ {inner} }}"));
    }
    Some(match ty {
        Ty::Struct(s) => {
            let mut out = String::new();
            for (i, field) in s.0.fields.iter().enumerate() {
                out.push_str(&output(&field.ty, &format!("{name}.{i}"))?);
            }
            out
        }
        Ty::Enum(e) => {
            // Only the active payload follows the tag in the result and cache.
            let mut out = format!("out.push({name}.0 as u64); match {name}.0 {{");
            for (tag, variant) in e.0.variants.iter().enumerate() {
                write!(out, "{tag} => {{").unwrap();
                for (i, ty) in variant.fields.iter().enumerate() {
                    out.push_str(&output(ty, &format!("{name}.{}.{i}", tag + 1))?);
                }
                out.push_str("},");
            }
            out.push_str("_ => unreachable!(), }");
            out
        }
        Ty::RustNumber(RustNumber::I128 | RustNumber::U128) => {
            format!("out.push({name} as u64); out.push((({name} as u128) >> 64) as u64);")
        }
        Ty::RustNumber(RustNumber::F32) => format!("out.push({name}.to_bits() as u64);"),
        Ty::F64 => format!("out.push({name}.to_bits());"),
        Ty::Null => String::new(),
        Ty::I64 | Ty::Usize | Ty::RustNumber(_) | Ty::U8 | Ty::String | Ty::Bool | Ty::Char => {
            format!("out.push({name} as u64);")
        }
        _ => return None,
    })
}

// Rust implements tuple equality through arity twelve. Wider shapes are
// still supported by the interpreter. Inactive variant fields are zeroed.
fn comparable(ty: &Ty) -> bool {
    if let Some((item, _)) = ty.array_parts() {
        return comparable(item);
    }
    match ty {
        Ty::Struct(s) => s.0.fields.len() <= 12 && s.0.fields.iter().all(|f| comparable(&f.ty)),
        Ty::Enum(e) => {
            e.0.variants.len() < 12
                && e.0
                    .variants
                    .iter()
                    .all(|v| v.fields.len() <= 12 && v.fields.iter().all(comparable))
        }
        _ => true,
    }
}

fn apply(p: &Checked, id: usize, op: &Operator, args: &[usize]) -> Option<String> {
    use Operator::*;
    let ty = &p.steps[id].ty;
    let operands = || args.iter().map(|i| format!("v{i}"));
    match op {
        Construct(_) => return Some(aggregate(ty, operands().collect())),
        Variant(e, tag) => return construct_variant(e, *tag, tuple(operands())),
        _ => {}
    }
    let a = *args.first()?;
    let lhs = &p.steps[a].ty;
    if args.len() == 1 {
        return Some(match op {
            ScalarCast(t) => format!("v{a} as {t:?}"),
            Not => format!("!v{a}"),
            Pos => format!("v{a}"),
            Neg if *lhs == Ty::I64 => format!("v{a}.checked_neg().ok_or(({id},0))?"),
            Neg if lhs.is_float() => format!("-v{a}"),
            IsNan if lhs.is_float() => format!("v{a}.is_nan()"),
            IsFinite if lhs.is_float() => format!("v{a}.is_finite()"),
            Field(name) => {
                let i = lhs.fields()?.iter().position(|f| f.name == *name)?;
                if lhs.array_parts().is_some() {
                    format!("v{a}[{i}]")
                } else {
                    format!("v{a}.{i}")
                }
            }
            Discriminant => format!("v{a}.0"),
            Payload(tag, i) => format!(
                "{{ if v{a}.0 != {tag} {{ return Err(({id},0)); }} v{a}.{}.{i} }}",
                tag + 1
            ),
            _ => return None,
        });
    }
    let b = args[1];
    let rhs = &p.steps[b].ty;
    if matches!(op, Index | SetElement) {
        let error = format!("({id},v{b} as u64)");
        return Some(if let Some(c) = args.get(2) {
            format!(
                "{{ let mut copy = v{a}; *copy.get_mut(v{b} as usize).ok_or({error})? = v{c}; copy }}"
            )
        } else {
            format!("*v{a}.get(v{b} as usize).ok_or({error})?")
        });
    }
    let symbol = match op {
        Eq => "==",
        Ne => "!=",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        _ => "",
    };
    if lhs == rhs && lhs.is_float() && !symbol.is_empty() {
        return Some(format!("v{a} {symbol} v{b}"));
    }
    if *lhs == Ty::F64 || *rhs == Ty::F64 {
        let promote = |i, ty: &Ty| match ty {
            Ty::F64 => Some(format!("v{i}")),
            Ty::I64 => Some(format!(
                "{{ let x = v{i} as f64; if x as i128 != v{i} as i128 {{ return Err(({id},0)); }} x }}"
            )),
            _ => None,
        };
        if symbol.is_empty() {
            return None;
        }
        return Some(format!(
            "({}) {symbol} ({})",
            promote(a, lhs)?,
            promote(b, rhs)?
        ));
    }
    if matches!(op, Eq | Ne | Lt | Le | Gt | Ge) {
        if lhs != rhs
            || !(matches!(
                lhs,
                Ty::I64 | Ty::Usize | Ty::RustNumber(_) | Ty::U8 | Ty::Char
            ) || (matches!(op, Eq | Ne) && comparable(lhs)))
        {
            return None;
        }
        return Some(format!("v{a} {symbol} v{b}"));
    }
    if lhs != rhs || !matches!(lhs, Ty::I64 | Ty::Usize) {
        return None;
    }
    let method = match op {
        Add => "checked_add",
        Sub => "checked_sub",
        Mul => "checked_mul",
        Div => "checked_div",
        Rem => "checked_rem",
        WrappingAdd => "wrapping_add",
        WrappingSub => "wrapping_sub",
        WrappingMul => "wrapping_mul",
        _ => return None,
    };
    let mut expr = format!("v{a}.{method}(v{b})");
    if matches!(op, Add | Sub | Mul | Div | Rem) {
        write!(expr, ".ok_or(({id},v{b} as u64))?").unwrap();
    }
    Some(expr)
}

pub(super) fn body(p: &Checked, blocks: &[Vec<usize>], inputs: &mut Inputs) -> Option<String> {
    let mut budget = MAX_SLOTS;
    if p.steps.len() > 2048 || p.blocks.len() > 256 {
        return None;
    }
    let mut code = String::from(
        "(input: Vec<u64>, limit: usize) -> Result<(Vec<u64>, usize), (usize,u64)> {\n",
    );
    for (i, step) in p.steps.iter().enumerate() {
        let init = initial(&step.ty, &mut budget)?;
        writeln!(code, "let mut v{i} = {init};").unwrap();
    }
    let limit = p.steps.len();
    writeln!(
        code,
        "let mut fuel = limit; let mut block = 0usize; loop {{ match block {{"
    )
    .unwrap();
    for (index, ids) in blocks.iter().enumerate() {
        writeln!(
            code,
            "{index} => {{ fuel = fuel.checked_sub({}).ok_or(({limit},0))?;",
            ids.len() + 1
        )
        .unwrap();
        for &id in ids {
            let expr = match &p.steps[id].instruction {
                Instruction::Literal(value) => literal(value, inputs)?,
                Instruction::Alias(i) => format!("v{i}"),
                Instruction::Apply(op, args) => apply(p, id, op, args)?,
                _ => return None,
            };
            writeln!(code, "v{id} = {expr};").unwrap();
            if code.len() > MAX_SOURCE {
                return None;
            }
        }
        match p.blocks[index].end.as_ref()? {
            Terminator::Branch { condition, yes, no } => {
                writeln!(code, "block = if v{condition} {{ {yes} }} else {{ {no} }};").unwrap()
            }
            Terminator::Jump { to, args } => {
                // A tuple assignment reads every source before any write.
                let registers = |ids: &[usize]| tuple(ids.iter().map(|i| format!("v{i}")));
                if !args.is_empty() {
                    writeln!(
                        code,
                        "{} = {};",
                        registers(&p.blocks[*to].arguments),
                        registers(args)
                    )
                    .unwrap();
                }
                writeln!(code, "block = {to};").unwrap();
            }
            Terminator::Return => {
                let result = p.outputs[0];
                let out = output(&p.steps[result].ty, &format!("v{result}"))?;
                writeln!(
                    code,
                    "let mut out = Vec::new(); {out} return Ok((out, limit - fuel));"
                )
                .unwrap();
            }
            _ => return None,
        }
        code.push_str("}\n");
    }
    code.push_str("_ => unreachable!(),\n} } }\n");
    (code.len() <= MAX_SOURCE).then_some(code)
}
