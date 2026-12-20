//! Lower checked worker frames and their disjoint write paths to scoped threads.
use super::*;
use crate::value::{RegionStep, ThreadOp};

fn token(ty: &Ty) -> Option<usize> {
    let Ty::Struct(s) = ty else { return None };
    if !s.is_thread_scope() {
        return None;
    }
    let Ty::Errors(region) = &s.0.arguments[0] else {
        return None;
    };
    region.0.first()?.parse().ok()
}

// Freeze scalar vectors once for transfer. Rebuild aggregate fields in the worker.
pub(super) fn transfer(ty: &Ty, code: &str, send: bool) -> Option<String> {
    Some(match ty {
        Ty::I64 | Ty::RustNumber(_) | Ty::ByteView
        | Ty::Usize
        | Ty::U8
        | Ty::Char
        | Ty::Bool
        | Ty::F64
        | Ty::Null
        | Ty::String
        | Ty::Stream(_) => code.into(),
        Ty::Vector(_) if scalar_vector(ty) => {
            if send {
                format!("({code}).freeze()")
            } else {
                format!("({code}).into_local()")
            }
        }
        Ty::Vector(el) => {
            let item = transfer(&el.ty(), "item", send)?;
            if send {
                format!(
                    "({code}).as_slice().iter().cloned().map(|mut item| {item}).collect::<Vec<_>>()"
                )
            } else {
                format!(
                    "airr_std::SharedVector::from_vec(({code}).into_iter().map(|item| {item}).collect())"
                )
            }
        }
        Ty::Struct(s) if s.is_native_handle() => if send { format!("({code}).take()") } else {format!("airr_std::native_value::NativeValue::new({code})")},
        Ty::Struct(s) if s.is_borrow() => transfer(&s.0.fields[0].ty, code, send)?,
        Ty::Struct(s) if s.is_box() => format!(
            "Box::new({})",
            transfer(&s.0.arguments[0], &format!("*({code})"), send)?
        ),
        Ty::Struct(s) if s.named_layout() && !crate::aot::columns::contains_vector(ty) => code.into(),
        Ty::Struct(s) if s.named_layout() => {
            // Transfer frozen columns as a tuple and restore the record
            // on the receiving thread, where local storage is available.
            let fields = s.0.fields.iter().enumerate().map(|(i, f)| {
                let name = if send { aggregates::field(s, i) } else { i.to_string() };
                transfer(&f.ty, &format!("record.{name}"), send)
            }).collect::<Option<Vec<_>>>()?;
            let result = if send { tuple(fields) } else { aggregates::construct(s, fields) };
            // The input expression may itself clone the entire record.
            format!("{{ let mut record = {code}; {result} }}")
        }
        Ty::Struct(_) | Ty::Closure(_) => {
            let fields = ty.fields()?;
            tuple(
                fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| transfer(&f.ty, &format!("({code}).{i}"), send))
                    .collect::<Option<_>>()?,
            )
        }
        ty if let Some(item) = option_item(ty) => {
            format!("({code}).map(|mut item| {})", transfer(item, "item", send)?)
        }
        ty if let Some((ok, err)) = result_items(ty) => format!(
            "({code}).map(|mut item| {}).map_err(|mut error| {})",
            transfer(ok, "item", send)?,
            transfer(err, "error", send)?
        ),
        _ => return None,
    })
}

fn replace(
    ty: &Ty,
    root: &str,
    path: &[RegionStep],
    offsets: &mut impl Iterator<Item = String>,
    item: &str,
    error: &str,
) -> Option<String> {
    let Some((first, rest)) = path.split_first() else {
        return Some(item.into());
    };
    Some(match first {
        RegionStep::Field(i) => {
            let field = match ty { Ty::Struct(s) => super::aggregates::field(s, *i), _ => i.to_string() };
            let update = replace(
                &ty.fields()?.get(*i)?.ty,
                &format!("node.{field}.clone()"),
                rest,
                offsets,
                item,
                error,
            )?;
            format!("{{ let mut node = {root}; node.{field} = {update}; node }}")
        }
        RegionStep::Boxed => {
            let Ty::Struct(s) = ty else { return None };
            format!(
                "Box::new({})",
                replace(
                    &s.0.arguments[0],
                    &format!("*({root})"),
                    rest,
                    offsets,
                    item,
                    error
                )?
            )
        }
        RegionStep::Element => {
            let index = offsets.next()?;
            let old = format!("node.get({index} as usize).ok_or({error:?})?");
            let update = replace(&ty.vector_element()?, &old, rest, offsets, item, error)?;
            format!(
                "{{ let node = {root}; node.set_element({index}, {update}).map_err(|_| {error:?})? }}"
            )
        }
        RegionStep::Range => {
            let lo = offsets.next()?;
            let hi = offsets.next()?;
            if rest.is_empty() {
                return Some(format!(
                    "({root}).replacing_range({lo}, {hi}, &{item}, {error:?})?"
                ));
            }
            let slice = format!("node.slice({lo}, {hi}).ok_or({error:?})?");
            let update = replace(ty, &slice, rest, offsets, item, error)?;
            format!(
                "{{ let node = {root}; let part = {update}; let next = airr_std::vector_storage::replace(&node.as_slice(), {lo}, {hi}, &part.as_slice(), {error:?})?; airr_std::SharedVector::from_vec(next) }}"
            )
        }
    })
}

pub(super) fn declarations(program: &Checked, rust: &mut String) -> Result<(), Diagnostic> {
    for (id, step) in program.steps.iter().enumerate() {
        match &step.instruction {
            Instruction::Apply(Operator::Thread(ThreadOp::ScopeMerge(_)), _) => {
                let ty = rust_type(&step.ty).ok_or_else(|| unsupported(step))?;
                writeln!(
                    rust,
                    "let patches{id} = airr_std::scoped::Writes::<{ty}>::default();"
                )
                .unwrap();
            }
            _ => {}
        }
    }
    // Finish callbacks borrow their patch queues. Drop groups first on every exit.
    for step in &program.steps {
        if let Instruction::Apply(Operator::Thread(ThreadOp::Scope(region)), _) = &step.instruction
        {
            writeln!(
                rust,
                "let group{region} = airr_std::scoped::Group::default();"
            )
            .unwrap();
        }
    }
    Ok(())
}

pub(super) fn operation(
    program: &Checked,
    id: usize,
    op: &ThreadOp,
    args: &[usize],
    workers: &[usize],
) -> Option<String> {
    let steps = &program.steps;
    match op {
        ThreadOp::Scope(_) | ThreadOp::ScopeEnd => Some("()".into()),
        ThreadOp::ScopeWait(_) => Some(format!("group{}.wait()?", token(&steps[args[0]].ty)?)),
        ThreadOp::ScopeMerge(_) => Some(format!("patches{id}.apply({})?", value(steps, args[1]))),
        ThreadOp::Join(_) if matches!(&steps[args[0]].ty,Ty::Struct(s) if s.is_scoped_handle()) => {
            Some(format!("_value{}.join()?", args[0]))
        }
        ThreadOp::ScopedSpawn(worker, count, _, writes) => {
            let region = token(&steps[args[0]].ty)?;
            let child = &program.workers[*worker];
            let worker = workers[*worker];
            let result = &child.steps[child.outputs[0]].ty;
            let prefix = steps[id].runtime_error("ThreadError", "");
            let shape =
                steps[id].runtime_error("ShapeError", "scoped write must preserve its range");
            let mut code = String::from("{");
            let mut params = vec!["&std::cell::Cell::new(0)".to_owned()];
            for (i, &arg) in args[1..2 + count].iter().enumerate() {
                let ty = &steps[arg].ty;
                let input = if scalar_vector(ty) {
                    format!("_value{arg}")
                } else {
                    value(steps, arg)
                };
                let send = transfer(ty, &input, true)?;
                writeln!(code, "let input{i} = {send};").unwrap();
                params.push(transfer(ty, &format!("input{i}"), false)?);
            }
            let send = transfer(result, "out", true)?;
            writeln!(code,"let native = std::thread::Builder::new().spawn_scoped(thread_scope, move || -> Result<_,String> {{ let mut out = worker{worker}({})?; Ok({send}) }}).map_err(|e| format!(\"{{}}{{e}}\", {prefix:?}))?;",params.join(", ")).unwrap();
            let receive = transfer(result, "out", false)?;
            let mut finish = format!(
                "let out = native.join().map_err(|_| format!(\"{{}}worker panicked\", {prefix:?}))??; let out = {receive};"
            );
            let mut offsets = args[2 + count..]
                .iter()
                .enumerate()
                .map(|(i, &arg)| {
                    let name = format!("index{i}");
                    writeln!(code, "let {name} = _value{arg};").unwrap();
                    name
                })
                .collect::<Vec<_>>()
                .into_iter();
            for (i, write) in writes.0.iter().enumerate() {
                let (merge,step) = steps.iter().enumerate().find(|(_,s)| matches!(&s.instruction,Instruction::Apply(Operator::Thread(ThreadOp::ScopeMerge(root)), sources) if root == &write.root && token(&steps[sources[0]].ty) == Some(region)))?;
                writeln!(code, "let writes{i} = &patches{merge};").unwrap();
                let patch = replace(&step.ty, "root", &write.path, &mut offsets, "item", &shape)?;
                writeln!(
                    finish,
                    "let item = out.{}; writes{i}.push(move |root| Ok({patch}));",
                    i + 1
                )
                .unwrap();
            }
            let output = if writes.0.is_empty() { "out" } else { "out.0" };
            writeln!(
                code,
                "group{region}.register(move || {{ {finish} Ok({output}) }}) }}"
            )
            .unwrap();
            Some(code)
        }
        _ => None,
    }
}
