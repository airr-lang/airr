use super::*;

pub(super) fn operation(
    step: &Step,
    op: &Operator,
    args: &[usize],
    steps: &[Step],
    vector: VectorStorage,
) -> Option<String> {
    use Operator::*;
    let error = |kind, msg| format!("{:?}", step.runtime_error(kind, msg));
    let name = |i| format!("_value{i}");
    let slice = |id: usize| {
        if steps[id].ty == Ty::ByteView {
            format!("_value{id}.as_bytes()")
        } else {
            format!("&_value{id}.as_slice()")
        }
    };
    let wrap = |items: String| {
        if scalar_vector(&step.ty) {
            match vector {
                VectorStorage::SharedView => {
                    Some(format!("airr_std::ScalarVector::from_vec({items})"))
                }
                VectorStorage::Owned | VectorStorage::Snapshot => Some(items),
                VectorStorage::FixedView => None,
            }
        } else {
            Some(format!("airr_std::SharedVector::from_vec({items})"))
        }
    };
    match (op, args) {
        (Index, [v, i]) if steps[*v].ty.array_parts().is_some() => {
            let access = format!("_value{v}.get(_value{i} as usize).cloned()");
            Some(checked_index(step, "array", *v, *i, &access))
        }
        (SetElement, [v, i, item]) if steps[*v].ty.array_parts().is_some() => {
            let owner = value(steps, *v);
            let element = value(steps, *item);
            let (_, len) = steps[*v].ty.array_parts()?;
            let slot = if let Instruction::Literal(index) = &steps[*i].instruction
                && let Some(n) = index.array_slot(len)
            {
                format!("a[{n}]")
            } else {
                let access = format!("a.get_mut(_value{i} as usize)");
                format!("*{}", checked_index(step, "array", *v, *i, &access))
            };
            Some(format!("{{ let mut a = {owner}; {slot} = {element}; a }}"))
        }
        (SliceSlot(_), [v, index]) => {
            let Ty::Struct(slot) = option_item(&step.ty)? else { return None };
            let value = aggregates::construct(slot, vec![format!("_value{index} as i64")]);
            Some(format!("((_value{index} as usize) < _value{v}.len()).then_some({value})"))
        }
        (SliceFirst(_), [v]) => Some(if vector == VectorStorage::FixedView && scalar_vector(&steps[*v].ty) {
            format!("_value{v}.get(0)")
        } else {
            format!("_value{v}.as_slice().first().cloned()")
        }),
        (CopyBytes, [v]) => wrap(format!("({}).to_vec()", slice(*v))),
        (FromUtf8, [v]) => {
            let loc = error("Utf8Error", "");
            Some(format!(
                "String::from(std::str::from_utf8({}).map_err(|e| format!(\"{{}}{{e}}\", {loc}))?)",
                slice(*v)
            ))
        }
        (Index, [v, at]) if matches!(steps[*at].ty, Ty::Vector(_)) => {
            let mask = steps[*at].ty.vector_element()? == Ty::Bool;
            let (method, err) = if mask {
                ("mask", "ShapeError")
            } else {
                ("gather", "IndexError")
            };
            wrap(format!(
                "airr_std::vector_storage::{method}({}, {}, {})?",
                slice(*v),
                slice(*at),
                error(err, "")
            ))
        }
        (SetRange, [v, lo, hi, items]) => wrap(format!(
            "airr_std::vector_storage::replace({}, _value{lo}, _value{hi}, {}, {})?",
            slice(*v),
            slice(*items),
            error(
                "ShapeError",
                "replacement must have the same length as the borrowed slice"
            )
        )),
        (Eq | Ne | Lt | Le | Gt | Ge, [a, b]) if matches!(step.ty, Ty::Vector(_)) => {
            let operands = |id: usize| {
                if matches!(steps[id].ty, Ty::Vector(_)) {
                    slice(id)
                } else {
                    format!("std::slice::from_ref(&_value{id})")
                }
            };
            let cmp = match op {
                Eq => "==",
                Ne => "!=",
                Lt => "<",
                Le => "<=",
                Gt => ">",
                _ => ">=",
            };
            wrap(format!(
                "airr_std::vector_storage::compare({}, {}, |a, b| a {cmp} b, {})?",
                operands(*a),
                operands(*b),
                error("ShapeError", "")
            ))
        }
        (Slice, [v, lo, hi]) if !scalar_vector(&step.ty) => Some(format!(
            "_value{v}.slice(_value{lo},_value{hi}).ok_or({})?",
            error(
                "IndexError",
                "slice requires 0 <= start <= end <= vector length"
            )
        )),
        (Vector, items) if !scalar_vector(&step.ty) => wrap(format!(
            "vec![{}]",
            items
                .iter()
                .map(|i| value(steps, *i))
                .collect::<Vec<_>>()
                .join(", ")
        )),
        (Filled(_) | Repeat, [rest @ .., n]) if !scalar_vector(&step.ty) => {
            let seed = rest
                .first()
                .map_or_else(|| "Default::default()".into(), |i| value(steps, *i));
            let loc = error("LengthError", "");
            wrap(format!(
                "airr_std::vector_storage::filled({seed}, _value{n}).map_err(|e| format!(\"{{}}{{e}}\",{loc}))?"
            ))
        }
        (Append | ReserveHint, [v, item]) if !scalar_vector(&step.ty) => {
            let method = if *op == Append {
                "append"
            } else {
                "reserve_hint"
            };
            Some(format!("_value{v}.{method}({})", value(steps, *item)))
        }
        (SetElement | StoreElement, [v, i, item]) if !scalar_vector(&step.ty) => {
            let method = if *op == StoreElement {
                "store_element"
            } else {
                "set_element"
            };
            let loc = error("IndexError", "");
            Some(format!(
                "_value{v}.{method}(_value{i}, {}).map_err(|e| format!(\"{{}}{{e}}\", {loc}))?",
                value(steps, *item)
            ))
        }
        (FormatFixed, [v, n]) => {
            let prefix = error("ArgumentError", "");
            let number = name(*v);
            let text = if steps[*v].ty == Ty::I64 {
                format!(
                    "if digits == 0 {{ {number}.to_string() }} else {{ format!(\"{{}}.{{}}\", {number}, \"0\".repeat(digits)) }}"
                )
            } else {
                format!(
                    "if {number}.is_finite() {{ format!(\"{{{number}:.digits$}}\") }} else {{ airr_std::FloatText({number}).to_string() }}"
                )
            };
            Some(format!(
                "{{ let digits = airr_std::fixed_digits(_value{n}).map_err(|e| format!(\"{{}}{{e}}\",{prefix}))?; {text} }}"
            ))
        }
        _ => None,
    }
}
