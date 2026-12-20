//! Choose names and simplify local, single-use values before printing a function.
use super::{Checked, Instruction, Step, Target, Terminator, Ty, inline, quote};
use crate::value::{Operator, ResultDiagnostic, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Emit {
    Value,
    Skip,
    Print,
    // A synchronous host call immediately followed by `?`.
    JsValue { check: usize, output: usize },
}

pub(super) struct Locals {
    pub names: Vec<String>,
    pub emit: Vec<Emit>,
}

#[derive(Default)]
struct Names {
    taken: BTreeSet<String>,
    next: BTreeMap<String, usize>,
}

impl Names {
    fn fresh(&mut self, name: &str) -> String {
        if inline::operand(name)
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
            && self.taken.insert(name.into())
        {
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

impl Locals {
    pub fn new(p: &Checked, returns: bool) -> Self {
        let uses = uses(p, returns);
        let mut names = vec![String::new(); p.steps.len()];
        let mut emit = vec![Emit::Value; p.steps.len()];
        let mut scope = Names::default();
        for (id, s) in p.steps.iter().enumerate() {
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
                Instruction::Apply(Operator::Print, _) if uses[id] == 0 => emit[id] = Emit::Print,
                Instruction::TsCall(call, args) if matches!(call.target, Target::Js { .. }) => {
                    // Inline only unnamed string constants; never move a call
                    // or duplicate an expression with observable side effects.
                    for &arg in args {
                        let source = match p.steps[arg].instruction {
                            Instruction::Alias(input)
                                if p.steps[arg].ty == Ty::String
                                    && p.steps[arg].binding_name.is_none() =>
                            {
                                input
                            }
                            _ => arg,
                        };
                        if let Instruction::Literal(Value::String(text)) =
                            &p.steps[source].instruction
                        {
                            if uses[source] == 1
                                && uses[arg] == 1
                                && p.steps[source].binding_name.is_none()
                            {
                                names[source] = quote(text);
                                emit[source] = Emit::Skip;
                            }
                            if source != arg {
                                names[arg] = names[source].clone();
                                emit[arg] = Emit::Skip;
                            }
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
        Self { names, emit }
    }
}
