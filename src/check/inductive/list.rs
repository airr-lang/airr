//! Interpret the two constructor branches of a checked generic function.
//! The tail has its own identity, even when it happens to be empty.
use super::{
    Checked, Diagnostic, EnumType, Family, FunctionId, Instruction, Operator, Project, Terminator,
    Ty, UnaryTerm, Value, error, list_variants,
};
use crate::check::{Argument, Call, Compiler};
use airr_proof_ir::{ListBody, ListConstructor};
use anyhow::{Result, bail, ensure};
use std::collections::HashMap;

pub(super) struct Definition {
    pub list: EnumType,
    pub natural: Option<EnumType>,
    pub body: ListBody,
}

pub(super) fn definition(
    project: &Project<'_>,
    owner: usize,
    index: usize,
    element: &Ty,
) -> Result<Definition, Diagnostic> {
    let id = FunctionId::Free(owner, index);
    let (_, f) = project.function(id);
    let invalid = || {
        error(
            project,
            owner,
            f.pos,
            f.name,
            "expected a pure generic list function",
        )
    };
    let [param] = f.generics.as_slice() else {
        return Err(invalid());
    };
    if f.is_async
        || f.const_only
        || f.allow_panic
        || f.tile
        || f.return_origins.is_reference()
        || f.raises.is_some()
        || f.infer_raises
        || !f.const_parameters.is_empty()
        || !f.bounds.is_empty()
        || f.parameters.iter().any(|p| p.mutable || p.reference)
    {
        return Err(invalid());
    }
    let bindings = HashMap::from([(param.to_string(), element.clone())]);
    let resolve = |ty| project.bound_type(owner, ty, &bindings, None, f.pos);
    let inputs = f
        .parameters
        .iter()
        .map(|p| resolve(p.ty.as_ref().ok_or_else(invalid)?))
        .collect::<Result<Vec<_>, _>>()?;
    let output = resolve(f.returns.as_ref().ok_or_else(invalid)?)?;
    let (list, list_first) = match inputs.as_slice() {
        [Ty::Enum(list)] => (list, true),
        [Ty::Enum(list), x] if x == element && output == *element => (list, true),
        [x, Ty::Enum(list)] if x == element && output == *element => (list, false),
        _ => return Err(invalid()),
    };
    if list.0.arguments.as_slice() != std::slice::from_ref(element) {
        return Err(invalid());
    }
    let fail = |e: anyhow::Error| error(project, owner, f.pos, f.name, e);
    let variants = list_variants(list, element).map_err(fail)?;
    let cons = usize::from(matches!(variants[0], ListConstructor::Nil(_)));
    let standard;
    let natural = match &output {
        Ty::Nat => {
            standard = project.nat_layout(f.pos)?;
            Some(Family::new(project, &standard).map_err(fail)?)
        }
        Ty::Enum(data) if data != list => Some(Family::new(project, data).map_err(fail)?),
        _ if output == Ty::Enum(list.clone()) || output == *element => None,
        _ => return Err(invalid()),
    };

    // Preserve a self-call as a typed edge in this isolated checker. This
    // graph is never executed. Only the recursor below can consume the edge.
    let mut compiler = Compiler::new(project);
    compiler.defining = Some(id);
    compiler
        .functions
        .register_call(id, false, inputs.clone(), output.clone());
    let args: Vec<_> = inputs
        .iter()
        .map(|ty| compiler.parameter(owner, ty.clone(), f.pos))
        .collect();
    let (mut locals, places) = compiler.caller_places(f, &args);
    let call = Call {
        name: f.name,
        arguments: &vec![Argument::default(); args.len()],
        places: &places,
        types: &[],
        pos: f.pos,
    };
    let checked = (|| {
        let result = compiler.call_function(owner, id, None, call, args, &mut locals)?;
        compiler.finish(result, 0, &locals)
    })()
    .map_err(|e: Diagnostic| e.in_file(&project.modules[owner].source))?;
    let branch = Branch {
        list,
        cons,
        natural: natural.as_ref(),
        list_first,
    };
    let body = branch.lower(&checked).map_err(fail)?;
    Ok(Definition {
        list: list.clone(),
        natural: natural.map(|n| n.layout.clone()),
        body,
    })
}

struct Branch<'a> {
    list: &'a EnumType,
    cons: usize,
    natural: Option<&'a Family<'a>>,
    list_first: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Input,
    Fallback,
    Head,
    BoxedTail,
    Tail,
    Empty,
    Number(UnaryTerm),
    BoxedNumber(UnaryTerm),
    Tag(i64),
    Flag(bool),
    Unit,
}

impl Branch<'_> {
    fn lower(&self, p: &Checked) -> Result<ListBody> {
        use Slot::*;
        let mut blocks = vec![vec![]; p.blocks.len()];
        for (i, s) in p.steps.iter().enumerate() {
            match &s.instruction {
                Instruction::BlockArgument(_) => continue,
                Instruction::Literal(Value::Null | Value::I64(_) | Value::Bool(_))
                | Instruction::Alias(_) => {}
                Instruction::Literal(Value::Nat(_))
                | Instruction::Apply(Operator::Nat(crate::value::NatOp::Succ), _)
                    if self.natural.is_some_and(Family::is_nat) => {}
                Instruction::Apply(Operator::Variant(e, _), _)
                    if e == self.list || self.natural.is_some_and(|n| n.layout == e) => {}
                Instruction::Apply(
                    Operator::Owners(_)
                    | Operator::Payload(..)
                    | Operator::Discriminant
                    | Operator::Eq
                    | Operator::BoxTake(..)
                    | Operator::BoxNew(_),
                    _,
                ) => {}
                Instruction::Apply(Operator::Call(call), _) if call.index == 0 => {}
                _ => bail!(
                    "unsupported operation in list definition at {}:{}",
                    s.pos.line,
                    s.pos.column
                ),
            }
            blocks[s.block].push(i);
        }
        let nil = self.evaluate(p, &blocks, false)?;
        let cons = self.evaluate(p, &blocks, true)?;
        match (nil, cons) {
            (Fallback, Head) => Ok(ListBody::Head {
                list_first: self.list_first,
            }),
            (Empty, Tail) => Ok(ListBody::Tail),
            (Number(UnaryTerm::Closed(base)), Number(step)) => Ok(ListBody::Count { base, step }),
            _ => bail!(
                "unsupported list branches, expected head with fallback, tail or a natural number fold"
            ),
        }
    }

    fn evaluate(&self, p: &Checked, blocks: &[Vec<usize>], nonempty: bool) -> Result<Slot> {
        use Slot::*;
        use UnaryTerm::{Closed, Open};
        let mut slots = vec![Unit; p.steps.len()];
        for (i, &id) in p.blocks[0].arguments.iter().enumerate() {
            slots[id] = if (i == 0) == self.list_first {
                Input
            } else {
                Fallback
            };
        }
        let mut block = 0;
        let mut visited = vec![false; p.blocks.len()];
        loop {
            ensure!(
                !std::mem::replace(&mut visited[block], true),
                "loop in list definition"
            );
            for &id in &blocks[block] {
                slots[id] = match &p.steps[id].instruction {
                    Instruction::Alias(i) => slots[*i],
                    Instruction::Literal(Value::Null) => Unit,
                    Instruction::Literal(Value::Nat(n))
                        if n.as_str() == "0" && self.natural.is_some() =>
                    {
                        Number(Closed(0))
                    }
                    Instruction::Literal(Value::Bool(b)) => Flag(*b),
                    Instruction::Literal(Value::I64(i)) => Tag(*i),
                    Instruction::Apply(op, args) => match (op, args.as_slice()) {
                        (Operator::Owners(_), _) => Unit,
                        (Operator::Discriminant, [x]) if slots[*x] == Input => {
                            Tag(if nonempty { self.cons } else { 1 - self.cons } as i64)
                        }
                        (Operator::Eq, [i, j]) if let (Tag(a), Tag(b)) = (slots[*i], slots[*j]) => {
                            Flag(a == b)
                        }
                        (Operator::Payload(tag, field), [x])
                            if nonempty && *tag == self.cons && slots[*x] == Input =>
                        {
                            match field {
                                0 => Head,
                                1 => BoxedTail,
                                _ => bail!("invalid list projection"),
                            }
                        }
                        (Operator::BoxTake(..), [x]) if slots[*x] == BoxedTail => Tail,
                        (Operator::Variant(e, tag), []) if e == self.list && *tag != self.cons => {
                            Empty
                        }
                        (Operator::Call(_), [x]) => {
                            ensure!(
                                nonempty && slots[*x] == Tail,
                                "structural recursion requires the direct list tail"
                            );
                            ensure!(self.natural.is_some(), "unsupported recursive list result");
                            Number(Open(0))
                        }
                        (Operator::BoxNew(_), [x]) if let Number(n) = slots[*x] => BoxedNumber(n),
                        (Operator::Nat(crate::value::NatOp::Succ), [x])
                            if self.natural.is_some()
                                && let Number(n) = slots[*x] =>
                        {
                            Number(match n {
                                Closed(k) => Closed(k + 1),
                                Open(k) => Open(k + 1),
                            })
                        }
                        (Operator::Variant(e, tag), [])
                            if self
                                .natural
                                .is_some_and(|n| n.layout == e && *tag != n.step) =>
                        {
                            Number(Closed(0))
                        }
                        (Operator::Variant(e, tag), [x])
                            if self
                                .natural
                                .is_some_and(|n| n.layout == e && *tag == n.step) =>
                        {
                            let BoxedNumber(value) = slots[*x] else {
                                bail!("invalid successor")
                            };
                            Number(match value {
                                Closed(n) => Closed(n + 1),
                                Open(n) => Open(n + 1),
                            })
                        }
                        _ => bail!(
                            "unsupported list operation at {}:{}",
                            p.steps[id].pos.line,
                            p.steps[id].pos.column
                        ),
                    },
                    _ => bail!("invalid list instruction"),
                }
            }
            match p.blocks[block].end.as_ref() {
                Some(Terminator::Return) => return Ok(slots[p.outputs[0]]),
                Some(Terminator::Jump { to, args }) => {
                    let values: Vec<_> = args.iter().map(|&src| slots[src]).collect();
                    for (&dst, value) in p.blocks[*to].arguments.iter().zip(values) {
                        slots[dst] = value;
                    }
                    block = *to;
                }
                Some(Terminator::Branch { condition, yes, no }) => {
                    let Flag(b) = slots[*condition] else {
                        bail!("unknown list branch")
                    };
                    block = if b { *yes } else { *no };
                }
                _ => bail!("unsupported list control flow"),
            }
        }
    }
}
