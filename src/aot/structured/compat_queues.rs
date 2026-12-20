//! The Rust REPL can keep the concrete collection between cells.
use super::*;
use crate::value::RecordType;

pub(super) fn matches(s: &RecordType) -> bool {
    s.0.module == "std/src/compat.airr::queues"
        && matches!(s.0.name.as_str(), "Deque" | "PriorityQueue")
}

impl Emitter<'_, '_> {
    pub(super) fn compat_queues_type(&self, s: &RecordType) -> Option<String> {
        let item = self.rust_type(s.0.arguments.first()?)?;
        let name = match s.0.name.as_str() {
            "Deque" => "VecDeque",
            "PriorityQueue" => "BinaryHeap",
            _ => return None,
        };
        Some(format!("std::collections::{name}<{item}>"))
    }
}

pub(super) fn construct<'p, 'a>(
    name: &str,
    step: &Step,
    args: Vec<Value>,
) -> Option<Operand<'p, 'a>> {
    let v = args.into_iter().next()?;
    let kind = match name {
        "deque" => "VecDeque",
        "priority_queue" => "BinaryHeap",
        _ => return None,
    };
    Some(Operand::Value(Value {
        code: format!("std::collections::{kind}::from(({}).to_vec())", v.code),
        ty: step.ty.clone(),
        local: false,
        fallible: v.fallible,
    }))
}

pub(super) fn method<'p, 'a>(
    name: &str,
    step: &Step,
    receiver: Operand<'p, 'a>,
    args: Vec<Operand<'p, 'a>>,
) -> Option<Operand<'p, 'a>> {
    let v = receiver.value()?;
    let owner = v.receiver();
    let mut fallible = v.fallible;
    let code = match name {
        "len" => format!("({owner}.len() as i64)"),
        "front" | "back" | "peek" => format!("{owner}.{name}().cloned()"),
        "pop_front" | "pop_back" | "pop" | "is_empty" => format!("{owner}.{name}()"),
        "push_front" | "push_back" | "push" => {
            let item = args.into_iter().next()?.value()?;
            fallible |= item.fallible;
            format!("{owner}.{name}(({}).to_owned())", item.code)
        }
        _ => return None,
    };
    Some(Operand::Value(Value {
        code,
        ty: step.ty.clone(),
        local: false,
        fallible,
    }))
}
