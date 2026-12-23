//! Choose names and simplify local, single-use values before printing a function.
use super::{Checked, Instruction, Step, Target, Terminator, Ty, expression, inline};
use crate::value::{Operator, ResultDiagnostic, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Emit {
    Value,
    Mutable,
    // Keep the operand template until its sole consumer is printed.
    Inline,
    Skip,
    Statement,
    // A synchronous host call immediately followed by `?`.
    JsValue { check: usize, output: usize },
}

pub(super) struct Locals {
    pub names: Vec<String>,
    pub emit: Vec<Emit>,
    pub uses: Vec<usize>,
    pub folded: BTreeMap<usize, String>,
}

#[derive(Default)]
struct Names {
    taken: BTreeSet<String>,
    next: BTreeMap<String, usize>,
}

pub(super) fn available(name: &str) -> bool {
    inline::operand(name)
        && !matches!(
            name,
            "_" | "block"
                | "console"
                | "globalThis"
                | "process"
                | "Reflect"
                | "Error"
                | "TypeError"
                | "RangeError"
                | "Symbol"
                | "Promise"
                | "Map"
                | "Set"
                | "TextEncoder"
                | "TextDecoder"
                | "Uint8Array"
                | "ArrayBuffer"
                | "DataView"
                | "started"
                | "now"
        )
}

impl Names {
    fn fresh(&mut self, name: &str) -> String {
        if available(name) && self.taken.insert(name.into()) {
            return name.into();
        }
        let n = self.next.entry(name.into()).or_insert(1);
        loop {
            *n += 1;
            let candidate = format!("{name}_{n}");
            if self.taken.insert(candidate.clone()) {
                return candidate;
            }
        }
    }
}

pub(super) fn scalar(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::I64
            | Ty::Usize
            | Ty::U8
            | Ty::RustNumber(_)
            | Ty::BigInt
            | Ty::Nat
            | Ty::F64
            | Ty::String
            | Ty::Char
            | Ty::Null
            | Ty::Bool
    )
}

fn uses(p: &Checked, returns: bool) -> Vec<usize> {
    let mut counts = vec![0; p.steps.len()];
    for s in &p.steps {
        if !s.analysis_only {
            for &id in s.instruction.inputs() {
                counts[id] += 1;
            }
        }
    }
    for block in &p.blocks {
        match &block.end {
            Some(Terminator::Jump { args, .. }) => {
                for &id in args {
                    counts[id] += 1;
                }
            }
            Some(Terminator::Branch { condition: id, .. } | Terminator::Panic(id)) => {
                counts[*id] += 1
            }
            _ => {}
        }
    }
    if returns {
        for &id in &p.outputs {
            counts[id] += 1;
        }
    }
    counts
}

// TS rejects comparisons of disjoint literal types, even in checks that
// are meant to fail at runtime. Keep those operands at their AirR width.
fn needs_width(s: &Step, steps: &[Step]) -> bool {
    use Operator::*;
    #[cfg(feature = "compiler")]
    if super::policy::at_entry(&s.instruction) {
        return true;
    }
    match &s.instruction {
        Instruction::Apply(Big(_) | Nat(_) | Eq | Ne | AssertEq | AssertNe, _) => true,
        Instruction::Apply(Div | Rem, ids) if s.ty != Ty::F64 => {
            !super::numeric::plain_division(s, &steps[ids[1]])
        }
        _ => false,
    }
}

// Only the script-level throwing check can be fused. A Result inspected by
// the caller or forwarded by a raises function must keep both variants.
fn immediate_check(steps: &[Step], uses: &[usize], id: usize) -> bool {
    let Some([call, check, out]) = steps.get(id..id + 3) else {
        return false;
    };
    uses[id] == 2
        && uses[id + 1] == 0
        && call.block == check.block
        && call.block == out.block
        && !check.analysis_only
        && !out.analysis_only
        && matches!(&check.instruction,
            Instruction::Apply(Operator::CheckResult { diagnostic: ResultDiagnostic::Generic }, args)
                if args == &[id])
        && matches!(&out.instruction,
            Instruction::Apply(Operator::Payload(0, 0), args) if args == &[id])
}

// Only fuse adjacent steps. Each accepted consumer evaluates the operand
// exactly once, without a callback, short circuit or conditional conversion.
fn consumes_once(s: &Step, mode: Emit) -> bool {
    use Operator::*;
    match &s.instruction {
        Instruction::Apply(Print, _) => mode == Emit::Statement,
        Instruction::Apply(Add | Sub | Mul | Neg | SaturatingInteger(_), _) => {
            matches!(s.ty, Ty::F64 | Ty::I64)
        }
        Instruction::Apply(Div, _) => s.ty == Ty::F64,
        Instruction::Apply(Lt | Le | Gt | Ge | Not, _) => s.ty == Ty::Bool,
        Instruction::Apply(Assert | Variant(..), _) => true,
        _ => false,
    }
}

fn inline_steps(p: &Checked, uses: &[usize], emit: &mut [Emit], returns: bool) {
    use Operator::*;
    let mut next = vec![None; p.blocks.len()];
    for (id, s) in p.steps.iter().enumerate().rev() {
        if s.analysis_only || s.ty == Ty::Type || emit[id] == Emit::Skip {
            continue;
        }
        let following = next[s.block].replace((id, 0));
        let backedge = following.is_none()
            && scalar(&s.ty)
            && matches!(&p.blocks[s.block].end,
                Some(Terminator::Jump { to, args }) if *to < s.block && args.contains(&id));
        if uses[id] != 1 || emit[id] != Emit::Value || s.binding_name.is_some() && !backedge {
            continue;
        }
        let Instruction::Apply(op, _) = &s.instruction else {
            continue;
        };
        // The return annotation gives a fresh array literal its element type.
        if matches!(op, Vector)
            && following.is_none()
            && returns
            && p.outputs == [id]
            && matches!(p.blocks[s.block].end, Some(Terminator::Return))
        {
            emit[id] = Emit::Inline;
            continue;
        }
        // Leave calls, effects and storage operations at their original sites.
        if !matches!(
            op,
            Add | Sub
                | Mul
                | Div
                | Rem
                | Neg
                | SaturatingInteger(_)
                | WrappingAdd
                | WrappingSub
                | WrappingMul
                | Eq
                | Ne
                | Lt
                | Le
                | Gt
                | Ge
                | Not
                | Variant(..)
                | Format(_)
                | Length
                | IsNan
                | IsFinite
                | Sqrt
                | AbsF64
        ) || matches!(s.ty, Ty::Vector(_))
        {
            continue;
        }
        if let Some((user, depth)) = following {
            let consumer = &p.steps[user];
            if depth >= 8
                || !consumer.instruction.inputs().contains(&id)
                || !consumes_once(consumer, emit[user])
                || matches!(s.ty, Ty::Enum(_))
                    && !matches!(consumer.instruction, Instruction::Apply(Variant(..), _))
            {
                continue;
            }
            next[s.block] = Some((id, depth + 1));
        } else {
            let direct = match &p.blocks[s.block].end {
                Some(Terminator::Return) => returns && p.outputs == [id],
                Some(Terminator::Branch { condition, .. }) => *condition == id,
                Some(Terminator::Jump { args, .. }) => backedge || args.as_slice() == [id],
                _ => false,
            };
            if !direct {
                continue;
            }
        }
        emit[id] = Emit::Inline;
    }
}

impl Locals {
    pub fn vars(&self, ids: &[usize]) -> String {
        ids.iter()
            .map(|&id| self.names[id].as_str())
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn new(p: &Checked, returns: bool) -> Self {
        Self::with_reserved(p, returns, BTreeSet::new())
    }

    pub fn with_reserved(p: &Checked, returns: bool, taken: BTreeSet<String>) -> Self {
        let mut uses = uses(p, returns);
        let mut typed = vec![false; p.steps.len()];
        for s in p.steps.iter().filter(|s| needs_width(s, &p.steps)) {
            for &id in s.instruction.inputs() {
                typed[id] = true;
            }
        }
        let mut names = vec![String::new(); p.steps.len()];
        let mut emit = vec![Emit::Value; p.steps.len()];
        let folded = super::format::constants(&p.steps, &mut uses, &mut emit);
        let mut scope = Names {
            taken,
            ..Default::default()
        };
        for (id, s) in p.steps.iter().enumerate() {
            if emit[id] == Emit::Skip && s.ty == Ty::Null {
                names[id] = "null".into();
                continue;
            }
            if let Some(name) = s.binding_name.as_deref()
                && name.chars().all(|c| c == '_' || c.is_alphanumeric())
                && name.starts_with(|c: char| c == '_' || c.is_alphabetic())
            {
                names[id] = scope.fresh(name);
            }
        }
        for (id, s) in p.steps.iter().enumerate() {
            if s.analysis_only || emit[id] == Emit::Skip {
                continue;
            }
            match &s.instruction {
                Instruction::Literal(value)
                    if s.binding_name.is_none() && uses[id] <= 1 && !typed[id] && scalar(&s.ty) =>
                {
                    if let Some(text) = expression::literal(value) {
                        // A second unary minus must not turn into JS decrement.
                        names[id] = if text.starts_with('-') {
                            format!("({text})")
                        } else {
                            text
                        };
                        emit[id] = Emit::Skip;
                    }
                }
                Instruction::Apply(
                    Operator::Print
                    | Operator::Assert
                    | Operator::AssertEq
                    | Operator::AssertNe
                    | Operator::AssertAbsDiffEq
                    | Operator::AssertRelativeEq
                    | Operator::AssertUlpsEq,
                    _,
                ) if uses[id] == 0 => emit[id] = Emit::Statement,
                Instruction::Apply(Operator::Eq | Operator::Ne, ids)
                    if expression::tag_test(&p.steps, ids).is_some() =>
                {
                    for &arg in ids {
                        if uses[arg] == 1 && p.steps[arg].binding_name.is_none() {
                            emit[arg] = Emit::Skip;
                        }
                    }
                }
                Instruction::TsCall(call, args) if matches!(call.target, Target::Js { .. }) => {
                    for &arg in args {
                        if let Instruction::Alias(input) = p.steps[arg].instruction
                            && p.steps[arg].binding_name.is_none()
                            && matches!(
                                p.steps[input].instruction,
                                Instruction::Literal(Value::String(_))
                            )
                        {
                            names[arg] = names[input].clone();
                            emit[arg] = Emit::Skip;
                        }
                    }
                    if matches!(&call.target, Target::Js { name, fallible: true, .. } if name != "wait")
                        && immediate_check(&p.steps, &uses, id)
                    {
                        let output = id + 2;
                        emit[id] = Emit::JsValue {
                            check: id + 1,
                            output,
                        };
                        emit[id + 1] = Emit::Skip;
                        emit[output] = Emit::Skip;
                        if names[output].is_empty() {
                            names[output] = scope.fresh("result");
                        }
                    }
                }
                _ => {}
            }
            if names[id].is_empty() {
                names[id] = scope.fresh(&format!("v{id}"));
            }
        }
        inline_steps(p, &uses, &mut emit, returns);
        Self {
            names,
            emit,
            uses,
            folded,
        }
    }
}
