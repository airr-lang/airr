//! Dynamic constants own their elements. A write produces a new value for
//! the updated binding and leaves earlier snapshots and named constants alone.
use super::{Budget, Diagnostic, Operator, Step, Ty, Value, Values, equal, exceeded, unsupported};
use crate::value::{Element, HashOp, UnicodeScalar};
use airr_native::host_std;

pub(super) fn supported(op: &Operator, args: &[usize], steps: &[Step]) -> bool {
    use Operator::*;
    match op {
        Vector | Append | ReserveHint | Filled(_) | Repeat | CheckedLength | Indices
        | StringLen | Nchar | Paste0 | CopyBorrowed => true,
        Length => matches!(steps[args[0]].ty, Ty::Vector(_) | Ty::Hash(_)),
        Index | SetElement | StoreElement | Slice => {
            matches!(steps[args[0]].ty, Ty::Vector(_)) && steps[args[1]].ty == Ty::I64
        }
        Hash(op) => matches!(
            op,
            HashOp::New(_)
                | HashOp::Finish
                | HashOp::Bytes
                | HashOp::Keys
                | HashOp::Entries
                | HashOp::Rebind
                | HashOp::Len
                | HashOp::Contains
                | HashOp::Get(..)
                | HashOp::Previous(_)
                | HashOp::Put
                | HashOp::Remove
                | HashOp::SetInsert
                | HashOp::SetRemove
        ),
        _ => false,
    }
}

// Count logical payload even when two equal strings share storage. Saturate
// before comparing so a huge repeat cannot wrap into a small allocation.
fn payload(value: &Value) -> usize {
    match value {
        Value::Vector(_, fields)
        | Value::Hash(_, _, fields)
        | Value::Closure(_, fields)
        | Value::Struct(_, fields)
        | Value::Variant(_, _, fields) => size(fields.0.iter()),
        Value::String(s) | Value::Nat(s) => s.len(),
        _ => 0,
    }
}

pub(super) fn size<'a>(items: impl Iterator<Item = &'a Value>) -> usize {
    items.fold(0usize, |n, value| {
        n.saturating_add(size_of::<Value>())
            .saturating_add(payload(value))
    })
}

impl Budget {
    pub(super) fn check_box(&self, step: &Step, value: &Value) -> Result<(), Diagnostic> {
        // Recursive values are cloned and dropped by the host. Limit the
        // nesting of their representation even when a loop builds the value.
        const MAX_BOX_DEPTH: usize = 128;
        self.check_bytes(step, size(std::iter::once(value)))?;
        let mut stack = vec![(value, 1)];
        while let Some((v, depth)) = stack.pop() {
            if depth > MAX_BOX_DEPTH {
                let mut message =
                    format!("const boxed value nesting limit exceeded ({MAX_BOX_DEPTH})");
                super::add_callers(&mut message, step.caller.as_deref());
                return Err(Diagnostic::new("CompileError", step.pos, message));
            }
            if let Value::Variant(_, _, items)
            | Value::Struct(_, items)
            | Value::Vector(_, items)
            | Value::Closure(_, items)
            | Value::Hash(_, _, items) = v
            {
                let next = depth + usize::from(matches!(v, Value::Struct(s, _) if s.is_box()));
                stack.extend(items.0.iter().map(|x| (x, next)));
            }
        }
        Ok(())
    }

    // An array or tuple can duplicate an otherwise legal container
    // many times. Check before cloning the fields into the aggregate.
    pub(super) fn check_fields<'a>(
        &self,
        step: &Step,
        fields: impl Iterator<Item = &'a Value> + Clone,
    ) -> Result<(), Diagnostic> {
        fn contains_container(value: &Value) -> bool {
            match value {
                Value::Vector(..) | Value::Hash(..) | Value::Nat(_) => true,
                Value::Struct(s, _) if s.is_box() => true,
                Value::Struct(_, items) | Value::Variant(_, _, items) | Value::Closure(_, items) => {
                    items.0.iter().any(contains_container)
                }
                _ => false,
            }
        }
        if self.script || fields.clone().any(contains_container) {
            self.check_bytes(step, size(fields))?;
        }
        Ok(())
    }

    pub(super) fn check_bytes(&self, step: &Step, bytes: usize) -> Result<(), Diagnostic> {
        if bytes > self.max_value_bytes || bytes > isize::MAX as usize {
            let mut error = if self.script {
                Diagnostic::new(
                    "LimitError",
                    step.pos,
                    format!("script value exceeds {} bytes", self.max_value_bytes),
                )
            } else {
                exceeded(
                    step.pos,
                    "const value size in bytes",
                    "max_value_bytes",
                    self.max_value_bytes,
                )
            };
            super::add_callers(&mut error.message, step.caller.as_deref());
            return Err(error);
        }
        Ok(())
    }
}

fn count(step: &Step, value: &Value) -> Result<usize, Diagnostic> {
    let Value::I64(n) = value else {
        return Err(unsupported(step));
    };
    usize::try_from(*n).map_err(|_| {
        Diagnostic::new(
            "LengthError",
            step.pos,
            format!("negative vector length {n}"),
        )
    })
}

pub(super) fn apply(
    step: &Step,
    op: &Operator,
    args: &[usize],
    values: &[Value],
    budget: &Budget,
    owner: Option<Value>,
) -> Result<Option<Value>, Diagnostic> {
    use Operator::*;
    let arg = |i: usize| &values[args[i]];
    let error = || unsupported(step);
    let element = || match &step.ty {
        Ty::Vector(el) => Ok(el.clone()),
        _ => Err(error()),
    };
    let result = match op {
        Vector => {
            budget.check_bytes(step, size(args.iter().map(|&id| &values[id])))?;
            Value::Vector(
                element()?,
                Values(args.iter().map(|&id| values[id].clone()).collect()),
            )
        }
        Filled(_) | Repeat => {
            let el = element()?;
            let n = count(step, arg(args.len() - 1))?;
            let seed = if *op == Repeat {
                arg(0).clone()
            } else {
                match el {
                    Element::I64 => Value::I64(0),
                    Element::Usize => Value::Usize(0),
                    Element::F64 => Value::F64(0),
                    Element::Bool => Value::Bool(false),
                    Element::U8 => Value::U8(0),
                    Element::Char => Value::Char(UnicodeScalar('\0')),
                    Element::String => Value::String("".into()),
                    _ => return Err(error()),
                }
            };
            budget.check_bytes(step, n.saturating_mul(size(std::iter::once(&seed))))?;
            Value::Vector(el, Values(vec![seed; n]))
        }
        CheckedLength => Value::I64(count(step, arg(0))? as i64),
        Length => match arg(0) {
            Value::Vector(_, xs) => Value::I64(xs.0.len() as i64),
            Value::Hash(table, _, entries) => Value::I64((entries.0.len() / table.0.len()) as i64),
            _ => return Err(error()),
        },
        Append | ReserveHint | Indices | Slice | Index | SetElement | StoreElement => {
            let Value::Vector(el, xs) = owner.as_ref().unwrap_or_else(|| arg(0)) else {
                return Ok(None);
            };
            let n = xs.0.len();
            let index = || {
                arg(1).array_slot(n).ok_or_else(|| {
                    Diagnostic::new(
                        "IndexError",
                        step.pos,
                        format!("index {} outside vector of length {n}", arg(1)),
                    )
                })
            };
            match op {
                Index if let Value::Vector(selector, positions) = arg(1) => {
                    if *selector == Element::Bool && positions.0.len() != n {
                        return Err(Diagnostic::new(
                            "ShapeError",
                            step.pos,
                            format!("mask length {} differs from vector length {n}", positions.0.len()),
                        ));
                    }
                    let mut selected = Vec::new();
                    let mut bytes = 0usize;
                    for (i, position) in positions.0.iter().enumerate() {
                        let slot = match position {
                            Value::Bool(false) => continue,
                            Value::Bool(true) => i,
                            _ => position.array_slot(n).ok_or_else(|| {
                                Diagnostic::new(
                                    "IndexError",
                                    step.pos,
                                    format!("index {position} outside vector of length {n}"),
                                )
                            })?,
                        };
                        // Repeated indices can multiply the payload of a single element.
                        let item = &xs.0[slot];
                        bytes = bytes.saturating_add(size(std::iter::once(item)));
                        budget.check_bytes(step, bytes)?;
                        selected.push(item.clone());
                    }
                    return Ok(Some(Value::Vector(el.clone(), Values(selected))));
                }
                Index => return Ok(Some(xs.0[index()?].clone())),
                Indices => {
                    return Ok(Some(Value::Vector(
                        Element::I64,
                        Values((0..n as i64).map(Value::I64).collect()),
                    )));
                }
                Append => {
                    let bytes = if el.uses_heap() {
                        size(xs.0.iter().chain(std::iter::once(arg(1))))
                    } else {
                        (n + 1).saturating_mul(size_of::<Value>())
                    };
                    budget.check_bytes(step, bytes)?;
                }
                _ => {}
            }
            let Value::Vector(el, mut xs) = owner.unwrap_or_else(|| arg(0).clone()) else {
                return Err(error());
            };
            match op {
                Append => xs.0.push(arg(1).clone()),
                // Capacity is unobservable. Do not allocate a user's hint.
                ReserveHint => {}
                Slice => {
                    let (lo, hi) = arg(1)
                        .array_slot(n + 1)
                        .zip(arg(2).array_slot(n + 1))
                        .filter(|(lo, hi)| lo <= hi)
                        .ok_or_else(|| {
                            Diagnostic::new(
                                "IndexError",
                                step.pos,
                                "slice requires 0 <= start <= end <= vector length",
                            )
                        })?;
                    xs.0.truncate(hi);
                    xs.0.drain(..lo);
                }
                _ => {
                    xs.0[index()?] = arg(2).clone();
                    if el.uses_heap() {
                        budget.check_bytes(step, size(xs.0.iter()))?;
                    }
                }
            }
            Value::Vector(el, xs)
        }
        Nchar | StringLen => {
            let Value::String(text) = arg(0) else {
                return Err(error());
            };
            if *op == StringLen {
                Value::Usize(text.len())
            } else {
                let mode = match args.get(1).map(|&id| &values[id]) {
                    Some(Value::String(mode)) => mode.as_str(),
                    None => "chars",
                    _ => return Err(error()),
                };
                Value::I64(
                    host_std::nchar(text, mode)
                        .map_err(|e| Diagnostic::new("ArgumentError", step.pos, e))?,
                )
            }
        }
        Paste0 => {
            let mut out = String::new();
            for &id in args {
                let rendered;
                let part = match &values[id] {
                    Value::String(s) => s.as_str(),
                    Value::Char(ch) => {
                        rendered = ch.0.to_string();
                        &rendered
                    }
                    other => {
                        rendered = other.to_string();
                        &rendered
                    }
                };
                budget.check_bytes(step, out.len().saturating_add(part.len()))?;
                out.push_str(part);
            }
            Value::String(out.into())
        }
        Eq | Ne | Lt | Le | Gt | Ge if matches!(step.ty, Ty::Vector(Element::Bool)) => {
            fn items(value: &Value) -> &[Value] {
                match value {
                    Value::Vector(_, xs) => &xs.0,
                    one => std::slice::from_ref(one),
                }
            }
            let compare = |a: &Value, b: &Value| {
                if matches!(op, Eq | Ne) {
                    return equal(a, b) == (*op == Eq);
                }
                // The checker only permits ordering on like numeric types.
                let order = match (a, b) {
                    (Value::I64(x), Value::I64(y)) => x.partial_cmp(y),
                    (Value::F64(x), Value::F64(y)) => {
                        f64::from_bits(*x).partial_cmp(&f64::from_bits(*y))
                    }
                    _ => None,
                };
                order.is_some_and(|o| match op {
                    Lt => o.is_lt(),
                    Le => o.is_le(),
                    Gt => o.is_gt(),
                    _ => o.is_ge(),
                })
            };
            let mask = host_std::vector_storage::compare(items(arg(0)), items(arg(1)), compare, "")
                .map_err(|why| Diagnostic::new("ShapeError", step.pos, why))?;
            Value::Vector(
                Element::Bool,
                Values(mask.into_iter().map(Value::Bool).collect()),
            )
        }
        Hash(HashOp::Finish) => {
            let Value::Vector(_, items) = arg(0) else { return Err(error()) };
            let bytes = items.0.iter().map(|b| match b {
                Value::U8(b) => Ok(*b), _ => Err(error()),
            }).collect::<Result<Vec<_>, _>>()?;
            Value::U64(host_std::hash_finish(&bytes))
        }
        Hash(HashOp::Bytes) => {
            let mut out = vec![];
            arg(0).hash_input(&mut out).ok_or_else(error)?;
            budget.check_bytes(step, out.len().saturating_mul(size_of::<Value>()))?;
            Value::Vector(Element::U8, Values(out.into_iter().map(Value::U8).collect()))
        }
        Hash(HashOp::Keys) => {
            let Value::Hash(table, _, items) = arg(0) else { return Err(error()) };
            let keys = items.0.iter().step_by(table.0.len());
            budget.check_bytes(step, size(keys.clone()))?;
            Value::Vector(element()?, Values(keys.cloned().collect()))
        }
        Hash(HashOp::Entries) => {
            let Value::Hash(table, _, items) = arg(0) else { return Err(error()) };
            let element = element()?;
            let Ty::Struct(pair) = element.ty() else { return Err(error()) };
            let entries = items.0.chunks_exact(table.0.len());
            // Each pair adds a tuple and, for sets, a null value.
            let extra = entries.len().saturating_mul((3 - table.0.len()) * size_of::<Value>());
            budget.check_bytes(step, size(items.0.iter()).saturating_add(extra))?;
            let pairs = entries.map(|entry| {
                let value = entry.get(1).cloned().unwrap_or(Value::Null);
                Value::Struct(pair.clone(), Values(vec![entry[0].clone(), value]))
            });
            Value::Vector(element, Values(pairs.collect()))
        }
        Hash(op) => table(step, op, args, values, budget, owner)?,
        CopyBorrowed => {
            let Value::Struct(s, fields) = arg(0) else {
                return Err(error());
            };
            if !s.is_borrow() {
                return Err(error());
            }
            fields.0[0].clone()
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}

fn same_key(a: &Value, b: &Value) -> bool {
    match (a, b) {
        // A manual impl has already selected the stored representative.
        // Match its exact payload even when an ignored field contains NaN.
        (Value::Struct(s, _), Value::Struct(..)) if s.named_layout() => a == b,
        (Value::Struct(s, items), Value::Vector(_, query)) if s.is_array() => {
            items.0.len() == query.0.len() && items.0.iter().zip(&query.0).all(|(a, b)| equal(a, b))
        }
        (Value::String(text), Value::Vector(Element::U8, bytes))
        | (Value::Vector(Element::U8, bytes), Value::String(text)) => {
            text.bytes().map(Value::U8).eq(bytes.0.iter().cloned())
        }
        _ => equal(a, b),
    }
}

fn find(entries: &Values, key: &Value, width: usize) -> Option<usize> {
    entries.0.chunks_exact(width)
        .position(|entry| same_key(&entry[0], key))
        .map(|i| width * i)
}

pub(super) fn maps_equal(x: &Values, y: &Values, width: usize) -> bool {
    x.0.len() == y.0.len()
        && x.0.chunks_exact(width).all(|entry| {
            find(y, &entry[0], width).is_some_and(|i| width == 1 || equal(&entry[1], &y.0[i + 1]))
        })
}

// Keep entries in insertion order. No runtime hash buckets, seeds or
// addresses are part of a constant. The checker still enforces loan lifetimes.
fn table(
    step: &Step,
    op: &HashOp,
    args: &[usize],
    values: &[Value],
    budget: &Budget,
    owner: Option<Value>,
) -> Result<Value, Diagnostic> {
    use HashOp::*;
    if let New(ty) = op {
        return Ok(Value::Hash(ty.clone(), 0, Values(vec![])));
    }
    let Value::Hash(ty, revision, entries) = owner.as_ref().unwrap_or(&values[args[0]]) else {
        return Err(unsupported(step));
    };
    let width = ty.0.len();
    match op {
        Len => return Ok(Value::I64((entries.0.len() / width) as i64)),
        Rebind => return Ok(owner.unwrap_or_else(|| values[args[0]].clone())),
        _ => {}
    }
    let key = &values[args[1]];
    let index = find(entries, key, width);
    Ok(match op {
        Contains => Value::Bool(index.is_some()),
        Get(option, _) | Previous(option) => {
            let some = option
                .0
                .variants
                .iter()
                .position(|v| v.name == "Some")
                .ok_or_else(|| unsupported(step))?;
            let Some(i) = index else {
                return Ok(Value::Variant(option.clone(), 1 - some, Values(vec![])));
            };
            let mut item = entries.0[i + 1].clone();
            if let Get(_, source) = op {
                let Ty::Struct(view) = &option.0.arguments[0] else {
                    return Err(unsupported(step));
                };
                item = Value::Struct(
                    view.clone(),
                    Values(vec![
                        item,
                        Value::String(source.clone().into()),
                        Value::I64(*revision as i64),
                    ]),
                );
            }
            Value::Variant(option.clone(), some, Values(vec![item]))
        }
        Put | Remove | SetInsert | SetRemove => {
            let Value::Hash(ty, revision, mut updated) =
                owner.unwrap_or_else(|| values[args[0]].clone())
            else {
                return Err(unsupported(step));
            };
            let insert = matches!(op, Put | SetInsert);
            if let Some(i) = index {
                if !insert {
                    updated.0.drain(i..i + width);
                } else if width == 2 {
                    updated.0[i + 1] = values[args[2]].clone();
                }
            } else if insert {
                updated.0.push(key.clone());
                if width == 2 {
                    updated.0.push(values[args[2]].clone());
                }
            }
            budget.check_bytes(step, size(updated.0.iter()))?;
            let next = Value::Hash(ty, revision.wrapping_add(1), updated);
            if matches!(op, SetInsert | SetRemove) {
                let Ty::Struct(pair) = &step.ty else { return Err(unsupported(step)) };
                Value::Struct(pair.clone(), Values(vec![Value::Bool(insert != index.is_some()), next]))
            } else {
                next
            }
        }
        _ => return Err(unsupported(step)),
    })
}
