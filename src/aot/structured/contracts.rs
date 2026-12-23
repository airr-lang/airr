//! Rust callers have no AirR evidence. Validate the public boundary before
//! executing operations proved only under preconditions. Unsupported guards
//! prevent export. No postcondition, entry snapshot or loop proof is emitted.
use super::*;
use crate::check::{EntryGuards, GuardField};
use crate::parser::{ConstLiteral, TypeName};
use airr_proof_ir::vc::{Node, Sort, V, float::Format};

pub(super) fn entry(project: &Project<'_>, owner: usize, f: &Function<'_>) -> Option<String> {
    let c = &f.contract;
    let mut code = String::new();
    for p in &f.parameters {
        // A Rust slice of zero-sized elements can exceed isize::MAX.
        // The program and its proof both use signed machine lengths.
        if c.active()
            && let Some(TypeName::Applied {
                constructor,
                arguments,
            }) = &p.ty
            && constructor == "Vec"
            && !matches!(&arguments[..], [TypeName::Named(n)] if matches!(n.as_str(), "i64" | "bool"))
        {
            let name = parameter_name(p.name)?;
            writeln!(
                code,
                "assert!({name}.len() <= i64::MAX as usize, \"ContractError\");"
            )
            .ok()?;
        }
        let Some(bound) = c.slices.get(p.name) else {
            continue;
        };
        let name = parameter_name(p.name)?;
        let n = match bound {
            TypeName::Named(n) => {
                if let Some((length, src)) = c.implicit
                    && length == n
                {
                    if src == p.name {
                        continue;
                    }
                    format!("{}.len() as i128", parameter_name(src)?)
                } else {
                    scalar(f, n)?
                }
            }
            TypeName::Const(ConstLiteral::Integer(n)) => format!("{n}_i128"),
            _ => return None,
        };
        writeln!(
            code,
            "assert_eq!({name}.len() as i128, {n}, \"ContractError\");"
        )
        .ok()?;
    }
    if !c.requires.is_empty() {
        // Use the same typed formulas as verification, including expanded
        // predicates. A missing guard must prevent an external export.
        let session = project.contracts.borrow();
        let guards = session.entry_guards(owner, f)?;
        for guard in &guards.conditions {
            let goal = expression(f, guards, &[], guard)?;
            writeln!(code, "assert!({goal}, \"ContractError\");").ok()?;
        }
    }
    // Rust callers have no proof of the preconditions. Keep the guard
    // outside the AirR body's cost and report its panic path separately.
    if f.no_alloc && !code.is_empty() && (project.cfg.resource_report || project.cfg.vc_report) {
        project.contracts.borrow_mut().record_entry_guard(f.name);
    }
    Some(code)
}

fn scalar(f: &Function<'_>, name: &str) -> Option<String> {
    if matches!(name, "true" | "false") {
        return Some(name.into());
    }
    if let Some((length, src)) = f.contract.implicit
        && length == name
    {
        return Some(format!("({}.len() as i128)", parameter_name(src)?));
    }
    let p = f.parameters.iter().find(|p| p.name == name)?;
    let name = parameter_name(name)?;
    let value = if p.mutable || p.reference {
        format!("(*{name})")
    } else {
        name.into()
    };
    match p.ty.as_ref()? {
        TypeName::Named(t)
            if matches!(t.as_str(), "i64" | "u8" | "u16" | "usize" | "u64" | "u32") =>
        {
            Some(format!("({value} as i128)"))
        }
        TypeName::Named(t) if t == "bool" => Some(value),
        TypeName::Named(t) if matches!(t.as_str(), "f32" | "f64") => {
            let fmt = if t == "f32" { Format::F32 } else { Format::F64 };
            let nan = fmt.infinity() + 1;
            let mask = fmt.sign() - 1;
            Some(format!(
                "(if {value}.is_nan() {{ {nan}_i128 }} else if {value}.is_sign_negative() {{ {mask}_i128 - {value}.to_bits() as i128 }} else {{ {value}.to_bits() as i128 }})"
            ))
        }
        _ => None,
    }
}

fn expression(
    f: &Function<'_>,
    inputs: &EntryGuards,
    indices: &[(usize, String)],
    x: &V,
) -> Option<String> {
    let sub = |v| expression(f, inputs, indices, v);
    Some(match x.node() {
        Node::All(id, formula) => {
            let (lo, hi, body) = EntryGuards::range(*id, formula)?;
            let mut name = format!("__airr_index_{id}");
            while f.parameters.iter().any(|p| p.name == name) {
                name.push('_');
            }
            let mut nested = indices.to_vec();
            nested.push((*id, name.clone()));
            let test = expression(f, inputs, &nested, body)?;
            format!("({}..{}).all(|{name}| {test})", sub(lo)?, sub(hi)?)
        }
        Node::Var(id, Sort::Int)
            if let Some((_, name)) = indices.iter().rev().find(|(k, _)| k == id) =>
        {
            name.clone()
        }
        Node::Read(data, index) => {
            let i = match index.node() {
                Node::Int(n) => format!("{}usize", usize::try_from(*n).ok()?),
                _ => format!(
                    "<usize as ::core::convert::TryFrom<i128>>::try_from({}).expect(\"ContractError\")",
                    sub(index)?
                ),
            };
            let (arg, GuardField::Data) = inputs.parameter(data)? else {
                return None;
            };
            let p = f.parameters.get(arg)?;
            let Some(TypeName::Applied {
                constructor,
                arguments,
            }) = &p.ty
            else {
                return None;
            };
            let [TypeName::Named(n)] = arguments.as_slice() else {
                return None;
            };
            if constructor != "Vec" {
                return None;
            }
            let name = parameter_name(p.name)?;
            let cell = format!("{name}.get({i}).expect(\"ContractError\")");
            match n.as_str() {
                "i64" | "u8" | "u64" | "usize" => format!("(*{cell} as i128)"),
                "f32" | "f64" => format!("({cell}.to_bits() as i128)"),
                _ => return None,
            }
        }
        Node::Var(_, Sort::Int | Sort::Bool) => {
            let (arg, field) = inputs.parameter(x)?;
            let p = f.parameters.get(arg)?;
            if let Some(TypeName::Applied { constructor, .. }) = &p.ty {
                let name = parameter_name(p.name)?;
                // An absent payload is never unwrapped on a failing guard.
                match (constructor.as_str(), field) {
                    ("Vec", GuardField::Length) => format!("({name}.len() as i128)"),
                    ("Option", GuardField::Tag) => format!("{name}.is_some()"),
                    ("Option", GuardField::Payload) => {
                        format!("({name}.as_ref().copied().unwrap_or_default() as i128)")
                    }
                    ("Result", GuardField::Tag) => format!("{name}.is_ok()"),
                    ("Result", GuardField::Payload) => {
                        format!("({name}.as_ref().ok().copied().unwrap_or_default() as i128)")
                    }
                    ("Result", GuardField::Error) => {
                        format!("({name}.as_ref().err().copied().unwrap_or_default() as i128)")
                    }
                    _ => return None,
                }
            } else if matches!(field, GuardField::Scalar) {
                scalar(f, p.name)?
            } else if matches!(field, GuardField::FloatBits) {
                let name = parameter_name(p.name)?;
                format!("({name}.to_bits() as i128)")
            } else {
                return None;
            }
        }
        Node::Bool(b) => b.to_string(),
        Node::Int(n) => format!("({n}_i128)"),
        Node::DivPos(x, k) => format!("({}).div_euclid({k}_i128)", sub(x)?),
        Node::Div(a, b) => format!(
            "({}).checked_div_euclid({}).expect(\"ContractError\")",
            sub(a)?,
            sub(b)?
        ),
        Node::If(c, a, b) => format!("(if {} {{ {} }} else {{ {} }})", sub(c)?, sub(a)?, sub(b)?),
        Node::Not(a) => format!("!({})", sub(a)?),
        Node::Implies(a, b) => format!("(!({}) || {})", sub(a)?, sub(b)?),
        Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
            let op = match x.node() {
                Node::Add(..) => "checked_add",
                Node::Sub(..) => "checked_sub",
                _ => "checked_mul",
            };
            format!("({}).{op}({}).expect(\"ContractError\")", sub(a)?, sub(b)?)
        }
        Node::Lt(a, b) | Node::Le(a, b) | Node::Eq(a, b) | Node::And(a, b) | Node::Or(a, b) => {
            let op = match x.node() {
                Node::Lt(..) => "<",
                Node::Le(..) => "<=",
                Node::Eq(..) => "==",
                Node::And(..) => "&&",
                _ => "||",
            };
            format!("({} {op} {})", sub(a)?, sub(b)?)
        }
        _ => return None,
    })
}

impl<'p, 'a> Emitter<'p, 'a> {
    /// Fold the entry check and the sole read into one safe lookup. The
    /// checked conversion rejects negative indices (and truncation). A miss
    /// still reports the external contract failure, before any body effect.
    pub(super) fn guarded_read(
        &self,
        f: &Function<'_>,
        body: &[Statement<'_>],
        inputs: &[Ty],
    ) -> Option<String> {
        if !std::ptr::eq(body, f.body.as_slice()) || !f.is_module_export() {
            return None;
        }
        let (base, index, at) = self
            .project
            .contracts
            .borrow()
            .checked_entry_read(self.module, f)?;
        let (frame, site) = self.site_in_frame(at)?;
        let step = frame.steps.get(site.value)?;
        let Instruction::Apply(Operator::Index, operands) = &step.instruction else {
            return None;
        };
        let [xs, i] = operands.as_slice() else {
            return None;
        };
        let entry = &frame.blocks.first()?.arguments;
        let Ty::Vector(item) = inputs.get(base)? else {
            return None;
        };
        if !std::ptr::eq(frame, self.checked)
            || entry.get(base)? != xs
            || entry.get(index)? != i
            || frame.steps.get(*xs)?.ty != inputs[base]
            || frame.steps.get(*i)?.ty != Ty::I64
            || inputs.get(index)? != &Ty::I64
            || step.ty != item.ty()
            || !matches!(step.ty, Ty::I64 | Ty::Bool)
        {
            return None;
        }
        let xs = parameter_name(f.parameters[base].name)?;
        let i = parameter_name(f.parameters[index].name)?;
        Some(format!(
            "<usize as ::core::convert::TryFrom<i64>>::try_from({i}).ok().and_then(|{i}| {xs}.get({i})).expect(\"ContractError\")\n"
        ))
    }
}
