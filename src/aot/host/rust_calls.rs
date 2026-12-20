use super::*;
use crate::rust_crates::RustFunction;

/// Keep borrowed results in Rust's own representation. Arc's RefCell guard
/// must be released at the last read, before a later try_unwrap or scope exit.
#[derive(Default)]
pub(super) struct ReceiverViews {
    pub types: std::collections::BTreeMap<usize, String>,
    pub expressions: std::collections::BTreeMap<usize, String>,
    pub guards: std::collections::BTreeMap<usize, usize>,
    pub releases: std::collections::BTreeMap<usize, Vec<usize>>,
}

impl ReceiverViews {
    pub fn analyze(
        program: &Checked,
        rewrites: &Rewrites,
        live: &[bool],
        outer: &mut [bool],
        vector: VectorStorage,
    ) -> Result<Self, Diagnostic> {
        let mut views = Self::default();
        let mut guards = std::collections::BTreeMap::new();
        let mut last = std::collections::BTreeMap::new();
        for (id, step) in program.steps.iter().enumerate() {
            if !live[id] || step.analysis_only {
                continue;
            }
            let op = rewrites.instructions.get(&id).unwrap_or(&step.instruction);
            for &input in op.inputs() {
                if views.types.contains_key(&input)
                    && matches!(
                        op,
                        Instruction::Apply(
                            Operator::Construct(_)
                                | Operator::Variant(..)
                                | Operator::Vector
                                | Operator::Append,
                            _
                        )
                    )
                {
                    return Err(Diagnostic::new("BorrowError", step.pos,
                        "storing this native view needs an owned value. Clone the payload or use an explicit Rust adapter")
                        .in_file(&step.source));
                }
                if let Some(&guard) = guards.get(&input) {
                    last.insert(guard, id);
                }
            }
            match op {
                Instruction::RustCall(f, args) if f.borrows_receiver() => {
                    let owner = args[0];
                    let path = &f.path;
                    if path.ends_with("::HashMap::get") {
                        let query = match program.steps[args[1]].ty {
                            Ty::Vector(_) => format!("_value{}.as_slice()", args[1]),
                            Ty::ByteView => format!("_value{}.as_bytes()", args[1]),
                            _ => format!("&_value{}", args[1]),
                        };
                        let get = format!("{path}(&_value{owner}, {query})");
                        if let Some(Ty::String) = option_item(&step.ty) {
                            views.types.insert(id, "Option<&str>".into());
                            views
                                .expressions
                                .insert(id, format!("{get}.map(String::as_str)"));
                            outer[owner] |= outer[id];
                        } else {
                            views.expressions.insert(id, format!("{get}.copied()"));
                        }
                    } else if path.ends_with("::Arc::as_ref") {
                        let item = match &step.ty {
                            Ty::String => "str".into(),
                            Ty::Vector(_) => crate::value::native_type_argument(&step.ty)
                                .ok_or_else(|| unsupported(step))?,
                            _ => {
                                views
                                    .expressions
                                    .insert(id, format!("*{path}(&*_value{owner}.get())"));
                                continue;
                            }
                        };
                        views.types.insert(id, format!("&{item}"));
                        let suffix = if step.ty == Ty::String {
                            ".as_str()"
                        } else {
                            ""
                        };
                        views
                            .expressions
                            .insert(id, format!("{path}(&*_guard{id}){suffix}"));
                        views.guards.insert(id, owner);
                        guards.insert(id, id);
                        last.insert(id, id);
                    }
                }
                Instruction::Apply(Operator::Unwrap | Operator::Payload(0, 0), args)
                    if views.types.contains_key(&args[0]) && step.ty == Ty::String =>
                {
                    views.types.insert(id, "&str".into());
                }
                Instruction::Alias(_) | Instruction::Apply(Operator::Print, _) => {
                    let input = op.inputs()[0];
                    if let Some(ty) = views.types.get(&input).cloned() {
                        if !step.receiver_view {
                            let owned = if step.ty == Ty::String {
                                format!("_value{input}.to_owned()")
                            } else if vector == VectorStorage::SharedView
                                || !scalar_vector(&step.ty)
                            {
                                format!("airr_std::SharedVector::from_vec(_value{input}.to_vec())")
                            } else {
                                format!("_value{input}.to_vec()")
                            };
                            views.expressions.insert(id, owned);
                            continue;
                        }
                        views.types.insert(id, ty);
                        if let Some(&guard) = guards.get(&input) {
                            guards.insert(id, guard);
                        }
                    }
                }
                _ => {}
            }
            if guards.contains_key(&id) && outer[id] {
                return Err(Diagnostic::new("BorrowError", step.pos,
                    "this Arc view crosses a control-flow boundary. Borrow inside the branch or use an explicit Rust adapter").in_file(&step.source));
            }
        }
        for (guard, site) in last {
            views.releases.entry(site).or_default().push(guard);
        }
        Ok(views)
    }
}

// Keep a native Rust record for local calls and field reads. A record passed
// through a block argument or an AirR aggregate needs stable backing storage.
pub(super) fn local_records(
    program: &Checked,
    rewrites: &Rewrites,
    live: &[bool],
    outer: &[bool],
) -> Vec<bool> {
    let instruction = |id: usize| {
        rewrites
            .instructions
            .get(&id)
            .unwrap_or(&program.steps[id].instruction)
    };
    let mut native = (0..program.steps.len()).map(|id|
        live[id] && !outer[id] &&
        matches!(instruction(id), Instruction::RustCall(f, _) if f.signature.as_ref().is_ok_and(|s|
            s.output.record().is_some() && s.inputs.iter().all(|(_, t)| t.record().is_none()))))
        .collect::<Vec<_>>();
    if !native.iter().any(|&v| v) {
        return native;
    }
    for (i, step) in program.steps.iter().enumerate() {
        if !live[i] || step.analysis_only {
            continue;
        }
        let op = instruction(i);
        for &arg in op.inputs() {
            native[arg] &= match op {
                Instruction::RustCall(f, _) => f
                    .signature
                    .as_ref()
                    .is_ok_and(|s| s.output.record().is_none()),
                Instruction::Apply(Operator::Field(_), _) => true,
                _ => false,
            };
        }
    }
    for block in &program.blocks {
        if let Some(Terminator::Jump { args, .. }) = &block.end {
            for &id in args {
                native[id] = false;
            }
        }
    }
    for &id in &program.outputs {
        native[id] = false;
    }
    native
}

fn vec_argument(name: &str, scalar: bool, storage: VectorStorage) -> String {
    if storage == VectorStorage::SharedView || !scalar {
        format!("airr_std::native_value::copy_vec(&({name}).native_vec())")
    } else {
        format!("airr_std::native_value::copy_vec(&({name}))")
    }
}

fn owned_argument(ty: &RustType, name: &str, storage: VectorStorage) -> String {
    match ty {
        RustType::Object(crate::value::RustObject::Chars) => format!("({name}).take().as_chars()"),
        RustType::Object(crate::value::RustObject::PathBuf) =>
            format!("::std::path::PathBuf::from(({name}).take().into_os_string())"),
        RustType::Object(crate::value::RustObject::OsString) =>
            format!("({name}).take().into_os_string()"),
        RustType::Generic(crate::value::NativeGeneric::SendError, t) => format!(
            "::std::sync::mpsc::SendError({})",
            owned_argument(t, &format!("({name}).0"), storage)
        ),
        RustType::Generic(crate::value::NativeGeneric::Mutex, _) => format!("::std::sync::Arc::into_inner(({name}).take()).expect(\"live mutex loan\")"),
        RustType::Generic(crate::value::NativeGeneric::PhantomData, _) => name.into(),
        RustType::Generic(_, _) => format!("({name}).take()"),
        RustType::Object(o) if o.copyable() => format!("*({name}).get()"),
        RustType::Object(_) | RustType::Opaque(_) => format!("({name}).take()"),
        RustType::Collection(crate::rust_crates::Container::Vec, items) => vec_argument(
            name,
            matches!(items.as_slice(), [RustType::Scalar(_)]),
            storage,
        ),
        RustType::Tuple(fields) => {
            let fields = fields
                .iter()
                .enumerate()
                .map(|(i, ty)| owned_argument(ty, &format!("parts.{i}"), storage))
                .collect();
            format!("{{ let parts={name}; {} }}", tuple(fields))
        }
        RustType::Option(t) => {
            let item = owned_argument(t, "item", storage);
            if item == "item" {
                name.into()
            } else {
                format!("({name}).map(|item| {item})")
            }
        }
        RustType::Result(ok, err) => {
            let mut value = name.to_owned();
            for (method, t) in [("map", ok), ("map_err", err)] {
                let item = owned_argument(t, "item", storage);
                if item != "item" {
                    write!(value, ".{method}(|item| {item})").unwrap();
                }
            }
            value
        }
        _ => name.into(),
    }
}

pub(super) fn call(
    id: usize,
    function: &RustFunction,
    ids: &[usize],
    values: crate::aot::flow::Values<'_>,
    vector: VectorStorage,
    str_view: bool,
    native_records: &[bool],
    workers: &[usize],
) -> Option<String> {
    let crate::aot::flow::Values(steps, _, _, views) = values;
    let step = &steps[id];
    let sig = function.signature.as_ref().ok()?;
    if let [owner] = ids
        && !views.contains_key(owner)
        && function.path.starts_with("::std::")
        && function.path.ends_with("::Path::new")
        && let Some(text) = values.take(id, *owner)
    {
        return Some(format!(
            "airr_std::native_value::NativeValue::new(airr_std::native_value::NativePath::new({text}))"
        ));
    }
    if function.borrows_receiver()
        && let [owner] = ids
        && (function.path.ends_with("::Path::parent")
            || function.path.ends_with("::Path::file_name"))
    {
        let path = &function.path;
        let source = if steps[*owner].ty == Ty::String {
            let text = values
                .take(id, *owner)
                .filter(|_| !views.contains_key(owner))
                .unwrap_or_else(|| format!("_value{owner}.to_owned()"));
            format!("&airr_std::native_value::NativePath::new({text})")
        } else {
            format!("&*_value{owner}.get()")
        };
        return Some(format!(
            "{{ let source = {source}; {path}(::std::path::Path::new(source)).map(|part| airr_std::native_value::NativeValue::new(source.component(part.as_ref()))) }}"
        ));
    }
    // AirR stores a guard together with the allocation it locks. Ownership
    // operations transfer that whole slot, including its unlock obligation.
    if let Some((&first, rest)) = ids.split_first()
        && matches!(&steps[first].ty, Ty::Struct(s) if s.is_mutex_guard() || s.native_generic() == Some(crate::value::NativeGeneric::Mutex))
    {
        match (function.path.as_str(), rest) {
            ("::std::mem::drop", []) => return Some(format!("drop(_value{first}.take())")),
            ("::std::mem::swap", [b]) => {
                return Some(format!(
                    "{{ ::std::mem::swap(&mut *_value{first}.get_mut(), &mut *_value{b}.get_mut()); ((), _value{first}.clone(), _value{b}.clone()) }}"
                ));
            }
            ("::std::mem::replace", [b]) => {
                return Some(format!(
                    "{{ let old = ::std::mem::replace(&mut *_value{first}.get_mut(), _value{b}.take()); (airr_std::native_value::NativeValue::new(old), _value{first}.clone()) }}"
                ));
            }
            ("::std::sync::Arc::new", []) => {
                return Some(format!(
                    "airr_std::native_value::NativeValue::new(_value{first}.take())"
                ));
            }
            _ => {}
        }
    }
    if let Some(op) = function.thread {
        use crate::rust_crates::RustThread;
        let [arg] = *ids else { return None };
        return Some(match op {
            RustThread::Spawn => {
                let worker = workers[function.callback.as_ref()?.0];
                let Ty::Struct(handle) = &step.ty else {
                    return None;
                };
                let output = &handle.0.arguments[0];
                let captures = scoped::transfer(&steps[arg].ty, &value(steps, arg), true)?;
                let input = scoped::transfer(&steps[arg].ty, "captures", false)?;
                let send = scoped::transfer(output, "out", true)?;
                let recv = scoped::transfer(output, "item", false)?;
                format!(
                    "{{ let captures={captures}; let task=::std::thread::spawn(move || {{ let mut out=worker{worker}(&std::cell::Cell::new(0),{input})?; Ok({send}) }}); airr_std::native_value::NativeValue::new(airr_std::native_value::native_join(task,|item| {recv})) }}"
                )
            }
            RustThread::Join => format!(
                "match _value{arg}.take().join() {{ Ok(r) => Ok(r?), Err(panic) => Err(airr_std::native_value::NativeValue::new(panic)) }}"
            ),
            RustThread::IsFinished => format!("_value{arg}.get().is_finished()"),
            RustThread::Thread => format!(
                "airr_std::native_value::NativeValue::new(_value{arg}.get().thread().clone())"
            ),
        });
    }
    if let Some((worker, _)) = &function.callback {
        let worker = workers[*worker];
        if let Some(cb) = &sig.callable {
            let n = ids.len() - sig.inputs.iter().filter(|(_, ty)| ty.writable()).count();
            let captures = (n..ids.len()).map(|i| format!("state{i}")).collect::<Vec<_>>();
            let mut code = String::from("{ ");
            for (&id, name) in ids[n..].iter().zip(&captures) {
                write!(code, "let mut {name} = _value{id}; ").ok()?;
            }
            let params: Vec<_> = (0..cb.inputs.len()).map(|i| format!("arg{i}")).collect();
            let closure = ids[cb.slot];
            let environment = if steps[closure].ty.owns_resources() {
                let Ty::Closure(layout) = &steps[closure].ty else { return None };
                let mut owned = Vec::new();
                let mut worker = Vec::new();
                for (i, field) in layout.0.captures.iter().enumerate() {
                    let source = format!("_value{closure}.{i}");
                    let input = format!("environment.{i}");
                    if field.ty.owns_resources() {
                        owned.push(format!("{source}.take()"));
                        worker.push(format!("airr_std::native_value::NativeValue::new({input})"));
                    } else {
                        owned.push(source);
                        worker.push(input);
                    }
                }
                // Rust drops each transferred handle with the FnOnce, including
                // the path where the native function never calls it.
                write!(code, "let environment = {}; ", tuple(owned)).ok()?;
                tuple(worker)
            } else { format!("_value{closure}") };
            let mut args = vec!["_exit_code".to_owned(), environment];
            args.extend(params.iter().chain(&captures).cloned());
            let invoke = format!("worker{worker}({}).expect(\"infallible AirR callback\")", args.join(", "));
            let body = if captures.is_empty() { invoke } else {
                format!("{{ let result; (result, {}) = {invoke}; result }}", captures.join(", "))
            };
            let mut actuals: Vec<_> = ids[..n].iter().map(|&id| value(steps, id)).collect();
            actuals[cb.slot] = format!("|{}| {body}", params.join(", "));
            let call = format!("{}({})", function.path, actuals.join(", "));
            let result = if captures.is_empty() { call } else { format!("({call}, {})", captures.join(", ")) };
            write!(code, "{result} }}").ok()?;
            return Some(code);
        }
        let [receiver, closure] = *ids else {
            return None;
        };
        let path = &function.path;
        let receiver = value(steps, receiver);
        let closure = value(steps, closure);
        let mapped =
            format!("{path}({receiver}, |item| worker{worker}(_exit_code, {closure}, item))");
        return Some(match function.mapping? {
            crate::rust_crates::RustMap::Option => format!("{mapped}.transpose()?"),
            crate::rust_crates::RustMap::Result => {
                format!("match {mapped} {{ Ok(value) => Ok(value?), Err(e) => Err(e) }}")
            }
            crate::rust_crates::RustMap::Error => {
                format!("match {mapped} {{ Ok(v) => Ok(v), Err(error) => Err(error?) }}")
            }
        });
    }
    if function.constant {
        if str_view && sig.output.is_str_view() {
            return Some(function.path.clone());
        }
        return Some(rust_result(&sig.output, &function.path, vector));
    }
    if function.constructor {
        if native_records[id] {
            let record = function.record_constructor()?;
            let field = &record.0.fields[0].name;
            return Some(format!(
                "{} {{ r#{field}: _value{}.as_ref() }}",
                record.rust_path()?,
                ids[0]
            ));
        }
        return Some(format!("(_value{}.as_ref(),)", ids[0]));
    }
    let mut bindings = String::new();
    let mut shared_records = BTreeSet::new();
    let mut writebacks = Vec::new();
    let mut char_receivers = Vec::new();
    let mut params = Vec::with_capacity(ids.len());
    let site = id;
    for ((_, ty), &id) in sig.inputs.iter().zip(ids) {
        let param = match ty {
            RustType::OsView(view) => {
                let path = view.path();
                if steps[id].ty == Ty::String {
                    format!("{path}::new(&_value{id})")
                } else {
                    format!("{path}::new(&*_value{id}.get())")
                }
            }
            RustType::Shared(t)
                if matches!(
                    **t,
                    RustType::Collection(crate::rust_crates::Container::Vec, _)
                ) =>
            {
                if views.contains_key(&id) {
                    format!("_value{id}")
                } else if vector == VectorStorage::SharedView || !scalar_vector(&steps[id].ty) {
                    format!("&*_value{id}.native_vec()")
                } else {
                    format!("&_value{id}")
                }
            }
            RustType::Collection(crate::rust_crates::Container::Vec, _) => {
                vec_argument(&format!("_value{id}"), scalar_vector(&steps[id].ty), vector)
            }
            RustType::Shared(t)
                if matches!(**t, RustType::Object(crate::value::RustObject::Chars)) =>
            {
                format!("&_value{id}.get().as_chars()")
            }
            RustType::Shared(t) if t.is_marker() => format!("&_value{id}"),
            RustType::Shared(t) if matches!(**t, RustType::Object(_) | RustType::Opaque(_) | RustType::Generic(..)) => {
                if matches!(**t, RustType::Generic(crate::value::NativeGeneric::Mutex, _)) { format!("&**_value{id}.get()") }
                else { format!("&*_value{id}.get()") }
            }
            RustType::Object(_)
            | RustType::Opaque(_)
            | RustType::Generic(..)
            | RustType::Tuple(_)
            | RustType::Result(..)
            | RustType::Option(_) => owned_argument(ty, &value(steps, id), vector),
            RustType::Mutable(t) if !t.is_marker() && matches!(**t, RustType::Object(_) | RustType::Opaque(_) | RustType::Generic(..)) => {
                let local = format!("changed{}", writebacks.len());
                if matches!(**t, RustType::Object(crate::value::RustObject::Chars)) {
                    writebacks.push(format!("_value{id}.clone()"));
                    char_receivers.push((id, local.clone()));
                    params.push(local);
                    continue;
                }
                let copy = matches!(**t, RustType::Object(o) if o.copyable());
                if !copy {
                    writebacks.push(format!("_value{id}.clone()"));
                    if matches!(**t, RustType::Generic(crate::value::NativeGeneric::Mutex, _)) {
                        params.push(format!("::std::sync::Arc::get_mut(&mut *_value{id}.get_mut()).expect(\"live mutex loan\")"));
                    } else {
                        params.push(format!("&mut *_value{id}.get_mut()"));
                    }
                    continue;
                }
                let init = format!("airr_std::native_value::NativeValue::new(*_value{id}.get())");
                write!(bindings, "let {local} = {init}; ").unwrap();
                writebacks.push(local.clone());
                format!("&mut *{local}.get_mut()")
            }
            RustType::MutDynTrait(_) | RustType::Mutable(_) => {
                let local = format!("changed{}", writebacks.len());
                let moved = values.take(site, id);
                let (input, output) = match &steps[id].ty {
                    Ty::String => (
                        moved.unwrap_or_else(|| format!("airr_std::native_value::copy_string(&_value{id})")),
                        local.clone(),
                    ),
                    Ty::Vector(_) => {
                        let output = if !scalar_vector(&steps[id].ty) {
                            format!("airr_std::SharedVector::from_vec({local})")
                        } else {
                            match vector {
                                VectorStorage::SharedView => {
                                    format!("airr_std::ScalarVector::from_vec({local})")
                                }
                                VectorStorage::Snapshot | VectorStorage::Owned => local.clone(),
                                VectorStorage::FixedView => {
                                    unreachable!("a writable Rust vector can grow")
                                }
                            }
                        };
                        let input = if let Some(value) = moved {
                            if !scalar_vector(&steps[id].ty) || matches!(vector, VectorStorage::SharedView) {
                                format!("{value}.into_vec()")
                            } else {
                                value
                            }
                        } else if matches!(ty,RustType::Mutable(inner) if matches!(**inner,RustType::Collection(crate::rust_crates::Container::Vec,_)))
                        {
                            vec_argument(
                                &format!("_value{id}"),
                                scalar_vector(&steps[id].ty),
                                vector,
                            )
                        } else {
                            format!("_value{id}.as_slice().to_vec()")
                        };
                        (input, output)
                    }
                    Ty::Hash(_) => (moved.unwrap_or_else(||format!("_value{id}.clone()")), local.clone()),
                    _ => (format!("_value{id}"), local.clone()),
                };
                write!(bindings, "let mut {local} = {input}; ").unwrap();
                writebacks.push(output);
                format!("&mut {local}")
            }
            ty if let Some(record) = ty.record() => {
                let path = record.rust_path().expect("native record path");
                let field = &record.0.fields[0].name;
                if native_records[id] && matches!(ty, RustType::Shared(_)) {
                    params.push(format!("&_value{id}"));
                    continue;
                }
                let text = if native_records[id] {
                    format!("_value{id}.r#{field}")
                } else {
                    format!("_value{id}.0")
                };
                let native = format!("{path} {{ r#{field}: {text} }}");
                if matches!(ty, RustType::Shared(_)) {
                    if shared_records.insert(id) {
                        write!(bindings, "let view{id} = {native}; ").unwrap();
                    }
                    format!("&view{id}")
                } else {
                    native
                }
            }
            RustType::Scalar(Ty::Usize) if steps[id].ty == Ty::I64 => {
                format!("(_value{id} as usize)")
            }
            RustType::Scalar(Ty::RustNumber(n)) if matches!(steps[id].ty, Ty::I64 | Ty::F64) => {
                format!("(_value{id} as {})", n.name())
            }
            RustType::StaticStr => format!("_static{id}"),
            RustType::Str if function.retain_str_inputs => value(steps, id),
            RustType::Str if sig.is_async => format!("&_value{id}"),
            RustType::Str => format!("_value{id}.as_ref()"),
            RustType::TextArgument(_) => {
                format!("::std::convert::AsRef::<str>::as_ref(&_value{id})")
            }
            RustType::String if views.contains_key(&id) => format!("_value{id}.to_owned()"),
            RustType::String => values.take(site, id).unwrap_or_else(|| format!("airr_std::native_value::copy_string(&_value{id})")),
            RustType::Array(..) if steps[id].ty.array_parts().is_some() => value(steps, id),
            RustType::Array(item, n) => {
                let n = n.fixed().expect("checked Rust array length");
                let access = if steps[id].ty == Ty::ByteView {
                    "as_bytes"
                } else {
                    "as_slice"
                };
                let error =
                    step.runtime_error("ShapeError", format!("native array requires {n} elements"));
                let el = rust_api_type(item).expect("checked array element");
                format!(
                    "<[{el}; {n}]>::try_from(_value{id}.{access}()).map_err(|_|{error:?}.to_owned())?"
                )
            }
            RustType::Slice(_) if steps[id].ty == Ty::ByteView => format!("_value{id}.as_bytes()"),
            RustType::StringSlice | RustType::Slice(_) => format!("_value{id}.as_slice()"),
            RustType::Shared(_) | RustType::DynTrait(_) => format!("&_value{id}"),
            _ => value(steps, id),
        };
        params.push(param);
    }
    if !writebacks.is_empty() {
        let mut call = format!("{}({})", function.path, params.join(", "));
        for (id, local) in char_receivers.into_iter().rev() {
            call = format!("_value{id}.get_mut().with_chars(|{local}| {call})");
        }
        let (binding, output) = if sig.returns_receiver {
            ("_", "()".to_owned())
        } else {
            ("result", rust_result(&sig.output, "result", vector))
        };
        let mut fields = vec![output];
        fields.extend(writebacks);
        return Some(format!(
            "{{ {bindings}let {binding} = {call}; {} }}",
            tuple(fields)
        ));
    }
    if sig.is_async {
        let Ty::Future(future) = &step.ty else {
            return None;
        };
        return Some(format!("{}({})", future.0.producer, params.join(", ")));
    }
    if sig.output.record().is_some() || sig.inputs.iter().any(|(_, t)| t.record().is_some()) {
        let path = &function.path;
        let call = format!("{path}({})", params.join(", "));
        if native_records[id] {
            return Some(call);
        }
        let result = if let RustType::StrRecord(record, _) = &sig.output {
            let field = &record.0.fields[0].name;
            format!("(result.r#{field},)")
        } else if str_view {
            "result".into()
        } else {
            rust_result(&sig.output, "result", vector)
        };
        return Some(format!("{{ {bindings}let result = {call}; {result} }}"));
    }
    if sig.output.copies_view() {
        let call = format!("{}({})", function.path, params.join(", "));
        let owned = rust_result(&sig.output, "result", vector);
        // Keep temporary argument guards alive while copying returned views.
        return Some(format!(
            "{{ {bindings}match {call} {{ result => {owned} }} }}"
        ));
    }
    let mut inputs = sig
        .inputs
        .iter()
        .map(|(_, ty)| rust_api_type(ty))
        .collect::<Option<Vec<_>>>()?;
    let signature = if let RustType::BorrowedStr(origins) = &sig.output {
        for &index in origins {
            inputs[index] = inputs[index].replacen('&', "&'a ", 1);
        }
        format!("for<'a> fn({}) -> &'a str", inputs.join(", "))
    } else {
        format!(
            "fn({}) -> {}",
            inputs.join(", "),
            rust_api_type(&sig.output)?
        )
    };
    let path = &function.path;
    // Explicit outlives bounds give the Rust item early-bound lifetimes.
    // A closure reborrows the arguments when checking the function pointer type.
    let signature_check = if sig.receivers.is_some()
        || sig.lifetime_bounds
        || sig.inputs.iter().any(|(_, t)| {
            matches!(
                t,
                RustType::TextArgument(_)
                    | RustType::Shared(_)
                    | RustType::Slice(_)
                    | RustType::StringSlice
                    | RustType::OsView(_)
            )
        }) {
        let args = (0..ids.len())
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("|{args}| {path}({args})")
    } else {
        path.to_string()
    };
    let call = format!("{path}({})", params.join(", "));
    // A tuple may contain owned Rust strings. Evaluate the call once before moving fields.
    let result = if str_view {
        "result".into()
    } else {
        rust_result(&sig.output, "result", vector)
    };
    Some(format!(
        "{{ {bindings}let _: {signature} = {signature_check}; let result = {call}; {result} }}"
    ))
}
