//! Resolve named calls and iterator adapters through their checked library items.
use super::*;
use crate::value::{IoOp, Stream, ThreadOp};

// A single item never splits. Run scalar callbacks on the caller only when
// the checked worker cannot observe its thread. Native calls also need
// guarantees covering panic hooks and allocation through the global allocator.
fn inline_worker(job: &Checked) -> bool {
    use Operator::*;
    job.steps
        .iter()
        .filter(|s| !s.analysis_only)
        .all(|s| match &s.instruction {
            #[cfg(feature = "ts")]
            Instruction::TsCall(..) => false,
            Instruction::BlockArgument(_) | Instruction::Alias(_) | Instruction::Literal(_) => true,
            Instruction::Apply(op, _) => matches!(
                op,
                Add | Sub
                    | Mul
                    | Div
                    | Rem
                    | Neg
                    | Pos
                    | BitAnd
                    | BitOr
                    | BitXor
                    | BitNot
                    | Not
                    | ShiftLeft
                    | ShiftRight
                    | Eq
                    | Ne
                    | Lt
                    | Le
                    | Gt
                    | Ge
                    | WrappingAdd
                    | WrappingSub
                    | WrappingMul
                    | AddOverflows
                    | SubOverflows
                    | MulOverflows
                    | CheckedI64
                    | CheckedF64
                    | AsF64
                    | Unwrap
                    | Closure(_)
                    | Construct(_)
                    | Capture(_)
                    | Field(_)
                    | Variant(..)
                    | Discriminant
                    | Payload(..)
                    | Index
                    | Length
                    | Vector
                    | ReserveHint
                    | Append
                    | Thread(ThreadOp::Cancelled)
            ),
            Instruction::RustCall(f, _) => {
                f.call_effects() == crate::rust_crates::Effects::PURE_NO_ALLOC_NO_PANIC
            }
        })
}

impl<'p, 'a> Emitter<'p, 'a> {
    pub(super) fn method(
        &self,
        name: &str,
        site: &SourceSite,
        frame: &'p Checked,
        receiver: Operand<'p, 'a>,
        args: Vec<Operand<'p, 'a>>,
        labels: &[Option<&str>],
        scope: &Scope,
        repeated: bool,
    ) -> Option<Operand<'p, 'a>> {
        let step = &frame.steps[site.value];
        if args.is_empty() && let Some(op) = self.math_operator(site) {
            return self.scalar_math(op, receiver.value()?, frame, site).map(Operand::Value);
        }
        if let Instruction::Apply(op, inputs) = &step.instruction
            && op.integer_method() == Some(name)
        {
            let a = receiver.value()?;
            let mut fallible = a.fallible;
            let mut arg = String::new();
            if let Some(b) = args.into_iter().next() {
                let b = b.value()?;
                fallible |= b.fallible;
                arg = if b.ty == a.ty {
                    b.code
                } else {
                    let Instruction::Literal(n) = &frame.steps[inputs[1]].instruction else {
                        return None;
                    };
                    crate::aot::host::scalar_constant(n)?
                };
            }
            return Some(Operand::Value(Value {
                code: format!("{}.{name}({arg})", a.receiver()),
                ty: step.ty.clone(),
                fallible,
                local: false,
            }));
        }
        if name == "le"
            && self.module_types.is_some()
            && let Some(Target::Item(item @ Item::TraitMethod(..))) = site.target
            && self
                .project
                .std_item(&["cmp", "TotalPreorder", "le"], step.pos)
                .ok()
                == Some(item)
            && let Instruction::Apply(Operator::Le, inputs) = &step.instruction
            && matches!(&inputs[..], [a, b] if frame.steps[*a].ty.parameter_name().is_some()
                && frame.steps[*a].ty == frame.steps[*b].ty)
            && args.len() == 1
        {
            let Operand::OrderElement(left) = receiver else {
                return None;
            };
            let Operand::OrderElement(right) = args.into_iter().next()? else {
                return None;
            };
            return Some(Operand::Value(Value {
                code: format!("TotalPreorder::le({}, {})", left.code, right.code),
                ty: Ty::Bool,
                fallible: left.fallible || right.fallible,
                local: false,
            }));
        }
        if site.target.is_none() && matches!(name, "binary_search" | "binary_search_by_key") {
            let xs = receiver.value()?;
            let mut args = args.into_iter();
            let target = args.next()?.value()?;
            if !args.all(|arg| matches!(arg, Operand::Function(..))) {
                return None;
            }
            return self.sorted_search(xs, target, &step.ty).map(Operand::Value);
        }
        // A length query can read the original str or slice directly. Only
        // lower the standard methods, never a user method with the same name.
        if name == "len"
            && args.is_empty()
            && match site.target {
                None => matches!(step.instruction, Instruction::Apply(Operator::StringLen, _)),
                Some(Target::Item(Item::Inherent(id))) => {
                    self.project
                        .inherent_method("len", &Ty::String, step.pos)
                        .ok()?
                        == Some(id)
                }
                Some(Target::Item(item @ Item::TraitMethod(..))) => {
                    self.project
                        .std_item(&["vec", "VecExt", "len"], step.pos)
                        .ok()
                        == Some(item)
                }
                _ => false,
            }
        {
            let value = receiver.length_input()?;
            let len = format!("{}.len()", value.receiver());
            return Some(Operand::Value(Value {
                code: if step.ty == Ty::I64 { format!("({len} as i64)") } else { len },
                ty: step.ty.clone(),
                fallible: value.fallible,
                local: false,
            }));
        }
        if matches!(
            step.instruction,
            Instruction::Apply(Operator::ArenaBorrow, _)
        ) {
            let owner = receiver.value()?;
            return Some(Operand::Value(Value {
                code: format!("(&{})", owner.code),
                ty: step.ty.clone(),
                fallible: owner.fallible,
                local: false,
            }));
        }
        if matches!(
            step.instruction,
            Instruction::Apply(Operator::ArenaAlloc, _)
        ) {
            let receiver = receiver.value()?;
            let item = args.into_iter().next()?.value()?;
            return Some(Operand::Value(Value {
                code: format!("(&*{}.alloc({}))", receiver.receiver(), item.code),
                ty: step.ty.clone(),
                fallible: receiver.fallible || item.fallible,
                local: false,
            }));
        }
        if self.project.record_dependency_sites
            && let Some(Target::Item(Item::Inherent(id))) = site.target
        {
            return self.imported_method(id, step, receiver, args, labels, repeated);
        }
        if site.target.is_none() {
            return self.storage_method(name, step, receiver, args, labels, repeated);
        }
        let Target::Item(item @ Item::TraitMethod(..)) = site.target.as_ref()? else {
            return None;
        };
        if labels.iter().any(Option::is_some) {
            return None;
        }
        if let Operand::PendingCursor(cursor) = &receiver
            && matches!(name, "is_ok" | "is_err" | "err")
            && self.project.std_item(&["result","ResultExt",name], step.pos).ok() == Some(*item)
        {
            return Some(Operand::Value(Value {
                code: format!("{}.{name}()", cursor.code),
                ty: step.ty.clone(),
                fallible: cursor.create_fallible,
                local: false,
            }));
        }
        if self.project.record_dependency_sites
            && matches!(name, "collect" | "next")
            && let Operand::Value(v) = &receiver
            && let Ty::Struct(record) = &v.ty
            && record.0.name == "RangeIter"
            && let Ok(Item::Struct(m, _)) = self
                .project
                .std_item(&["python", "builtins", "RangeIter"], step.pos)
            && record.0.module == self.project.modules[m].identity
            && self
                .project
                .std_item(&["iter", "Iterator", name], step.pos)
                .ok()
                == Some(*item)
        {
            let code = if name == "next" {
                format!(
                    "{{ let r = &mut {}; let n = r.current; if (r.step > 0 && n < r.stop) || (r.step < 0 && n > r.stop) {{ r.current = n.checked_add(r.step).unwrap_or(r.stop); Some(n) }} else {{ None }} }}",
                    v.code
                )
            } else {
                format!(
                    "{{ let r = &{}; std::iter::successors(Some(r.current), |x| x.checked_add(r.step)).take_while(|&x| (r.step > 0 && x < r.stop) || (r.step < 0 && x > r.stop)).collect::<Vec<_>>() }}",
                    v.code
                )
            };
            return Some(Operand::Value(Value {
                code,
                ty: step.ty.clone(),
                fallible: v.fallible,
                local: false,
            }));
        }
        if let Operand::Value(stream) = &receiver
            && let Ty::Stream(kind @ (Stream::Stdout | Stream::Stderr)) = stream.ty
            && step.ty == Ty::Null
            && self
                .project
                .std_item(&["io", "Write", "write_text"], step.pos)
                .ok()
                == Some(*item)
        {
            let writer = if kind == Stream::Stdout {
                "stdout"
            } else {
                "stderr"
            };
            let text = args.into_iter().next()?.value()?;
            let prefix = self.diagnostic(step, "IoError", "");
            let evaluate = if stream.code == "()" {
                String::new()
            } else {
                format!("let () = {}; ", stream.code)
            };
            return Some(Operand::Value(Value {
                code: format!(
                    "{{ {evaluate}let text = {}; std::io::Write::write_all(&mut std::io::{writer}().lock(), text.as_bytes()).map_err(|e| format!(\"{{}}{{e}}\", {prefix}))? }}",
                    text.code
                ),
                ty: step.ty.clone(),
                fallible: true,
                local: false,
            }));
        }
        if let Item::TraitMethod(id, slot) = *item {
            let tr = self.project.trait_decl(id);
            let name = tr.methods[slot].function.name;
            if name == "iter" && args.is_empty()
                && self.project.std_item(&["slice", "SliceIter", name], step.pos).ok() == Some(*item)
            {
                let source = receiver.length_input()?;
                if !source.local {
                    return Some(Operand::Cursor(self.cursor(Operand::Value(source), repeated)?));
                }
                let item = source.ty.vector_element()?;
                let adapter = if rust_copy(&item) { "copied()" }
                    else if item == Ty::String { "map(String::as_str)" } else { return None };
                return Some(Operand::Cursor(Cursor {
                    lending: false, loans: Vec::new(),
                    code: format!("{}.iter().{adapter}", source.code),
                    borrowed_text: item == Ty::String,
                    whole_slice: Some(source.code),
                    item, create_fallible: source.fallible, item_fallible: false,
                }));
            }
            if matches!(name, "map" | "map_err")
                && self.project.std_item(&["result", "ResultExt", name], step.pos).ok() == Some(*item)
            {
                let value = receiver.value()?;
                let (ok, err) = result_items(&value.ty)?;
                let input = if name == "map" { ok } else { err };
                let (params, body) = self.callback(args.into_iter().next()?, std::slice::from_ref(input), scope)?;
                if body.fallible || !self.can_consume(&value, repeated) {
                    return None;
                }
                return Some(Operand::Value(Value {
                    code: format!("{}.{name}(|{params}| {})", value.receiver(), body.code),
                    ty: step.ty.clone(),
                    fallible: value.fallible,
                    local: false,
                }));
            }
            // Dot dispatch dereferences Ref<String> before calling String's
            // Clone. The explicitly qualified Ref<T> implementation below
            // only copies the view.
            if name == "clone"
                && let Operand::Value(v) = &receiver
                && matches!(&v.ty, Ty::Struct(s) if s.is_borrow() && s.0.arguments[0] == Ty::String)
                && step.ty == Ty::String
                && self.project.std_item(&["clone", "Clone", "clone"], step.pos).ok() == Some(*item)
            {
                return Some(Operand::Value(Value {
                    code: format!("{}.to_owned()", v.receiver()),
                    ty: Ty::String,
                    local: false,
                    fallible: v.fallible,
                }));
            }
            if matches!(&receiver, Operand::ObjectSelf(_, tr) if *tr == id) {
                return Some(Operand::Value(Value::new(format!("self.{}()", ident(name)?), step.ty.clone())));
            }
            if let Operand::Object(object) = receiver {
                return Some(Operand::Value(Value {
                    code: format!("{}.{}()", object.receiver(), ident(name)?),
                    ty: step.ty.clone(),
                    fallible: object.fallible,
                    local: false,
                }));
            }
            if name == "to_owned" && self.project.std_item(&["string", "StringExt", name], step.pos).ok() == Some(*item) {
                let (text, _) = receiver.str_argument()?;
                return Some(Operand::Value(Value {
                    code: format!("{}.to_owned()", text.receiver()),
                    ty: step.ty.clone(),
                    fallible: text.fallible,
                    local: false,
                }));
            }
            if name == "as_bytes" && args.is_empty()
                && self.project.std_item(&["string", "StringExt", name], step.pos).ok() == Some(*item)
            {
                let (text, _) = receiver.str_argument()?;
                return Some(Operand::Value(Value {
                    code: format!("airr_host_std::ByteView::from({}.as_bytes())", text.receiver()),
                    ty: Ty::ByteView, fallible: text.fallible, local: false,
                }));
            }
            if matches!(name, "to_vec" | "len") && args.is_empty()
                && self.project.std_item(&["slice", "ByteViewExt", name], step.pos).ok() == Some(*item)
            {
                let bytes = receiver.value()?;
                let op = if name == "to_vec" { "as_bytes().to_vec()" } else { "len() as i64" };
                return Some(Operand::Value(Value {
                    code: format!("{}.{op}", bytes.receiver()),
                    ty: step.ty.clone(), fallible: bytes.fallible, local: false,
                }));
            }
            if name == "to_vec"
                && args.is_empty()
                && self
                    .project
                    .std_item(&["slice", "ToVec", "to_vec"], step.pos)
                    .ok()
                    == Some(*item)
            {
                return match receiver {
                    Operand::Slice { .. } | Operand::BorrowedSlice(_) => {
                        Some(Operand::Value(receiver.value()?))
                    }
                    Operand::Value(mut value) if native_vector(&value.ty) => {
                        value.code = format!("{}.to_vec()", value.receiver());
                        value.local = false;
                        Some(Operand::Value(value))
                    }
                    _ => None,
                };
            }
            if matches!(name, "is_some" | "is_none") && args.is_empty()
                && let Operand::SliceLoan { value, .. } = &receiver
                && self.project.std_item(&["option", "OptionExt", name], step.pos).ok() == Some(*item)
            {
                return Some(Operand::Value(Value { code: format!("{}.{name}()", value.receiver()), ty: Ty::Bool, local: false, fallible: value.fallible }));
            }
            if name == "push" && self.module_types.is_some() && self.project.std_item(&["vec", "VecExt", "push"], step.pos).ok() == Some(*item) {
                let vector = receiver.place_or_value()?;
                let item = args.into_iter().next()?.value()?;
                return Some(Operand::Value(Value { code: format!("{}.push({})", vector.receiver(), item.code), ty: Ty::Null, local: false, fallible: vector.fallible || item.fallible }));
            }
            if name == "name" && args.is_empty() && self.project.std_item(&["thread", "ThreadExt", "name"], step.pos).ok() == Some(*item) {
                let thread = receiver.value()?;
                return Some(Operand::Value(Value {
                    code: format!("{}.name()", thread.receiver()),
                    ty: step.ty.clone(),
                    local: false,
                    fallible: thread.fallible,
                }));
            }
            if matches!(name, "chars" | "starts_with" | "as_str" | "get_range")
                && self
                    .project
                    .std_item(&["string", "StringExt", name], step.pos)
                    .ok()
                    == Some(*item)
            {
                if name == "get_range" && matches!(step.instruction, Instruction::Apply(Operator::StringRange(_), _)) {
                    let mut args = args.into_iter();
                    return self.string_range(receiver, args.next()?, args.next()?, step);
                }
                if name == "as_str" {
                    if !matches!(
                        &step.instruction,
                        Instruction::Apply(Operator::BorrowStr, _)
                    ) {
                        return None;
                    }
                    return self.string_view(receiver, step);
                }
                if name == "starts_with" {
                    if !matches!(
                        &step.instruction,
                        Instruction::Apply(Operator::StartsWith, _)
                    ) {
                        return None;
                    }
                    let prefix = args.into_iter().next()?;
                    // Keep the receiver's value if evaluating the prefix could mutate its owner.
                    if self.shared_text(&receiver, scope).is_none()
                        && self.shared_text(&prefix, scope).is_none()
                        && !matches!(&prefix, Operand::Value(v) if v.local)
                    {
                        return None;
                    }
                    let (text, _) = receiver.str_argument()?;
                    let (prefix, _) = prefix.str_argument()?;
                    return Some(Operand::Value(Value {
                        code: format!("{}.starts_with({})", text.receiver(), prefix.code),
                        ty: Ty::Bool,
                        local: false,
                        fallible: text.fallible || prefix.fallible,
                    }));
                }
                let text = self.shared_text(&receiver, scope)?;
                return Some(Operand::Cursor(Cursor {
                    lending: false, loans: Vec::new(),
                    whole_slice: None,
                    borrowed_text: false,
                    code: format!("{text}.chars()"),
                    item: Ty::Char,
                    create_fallible: false,
                    item_fallible: false,
                }));
            }
            if let Operand::Value(v) = &receiver
                && let Ty::Hash(map) = &v.ty
            {
                let path = if map.value().is_some() {
                    ["collections", "hash_map", "MapOps", name]
                } else {
                    ["collections", "hash_set", "SetOps", name]
                };
                if self.project.std_item(&path, step.pos).ok() == Some(*item) {
                    let mut args = args.into_iter();
                    let mut fallible = v.fallible;
                    let code = if name == "len" {
                        format!("({}.len() as i64)", v.code)
                    } else {
                        let key = args.next()?.value()?;
                        if &key.ty != map.key() {
                            return None;
                        }
                        fallible |= key.fallible;
                        if name == "insert" && map.value().is_none() {
                            let key = if self.can_consume(&key, repeated) {
                                key.code
                            } else {
                                format!("{}.clone()", key.receiver())
                            };
                            format!("{}.insert({key})", v.code)
                        } else if matches!(name, "contains" | "contains_key" | "remove") {
                            format!("{}.{name}(&{})", v.code, key.code)
                        } else {
                            return None;
                        }
                    };
                    return Some(Operand::Value(Value {
                        code,
                        ty: step.ty.clone(),
                        local: false,
                        fallible,
                    }));
                }
            }
            // Reading a Copy field through a local trait implementation needs
            // only the projection once static dispatch has selected the body.
            if id.owner == self.module && args.is_empty() && tr.parameters.is_empty()
                && let Operand::Value(v) = &receiver && let Ty::Struct(record) = &v.ty
                && self.module_types.is_some() && self.rust_type(&v.ty).is_some()
                && let [index] = self.project.matching(id, &v.ty, &[], step.pos).ok()?.as_slice()
            {
                let (_, f) = self.project.function(self.project.instance(*index).methods[slot]);
                if let [s]=f.body.as_slice()
                    && s.binding.is_none() && s.pattern.is_none() && s.destination.is_empty()
                    && let [(Expr::Name(owner), _), (Expr::Field(field), at), tail @ ..] = s.expression.as_slice()
                    && owner=="self" && rust_copy(&step.ty)
                    && record.0.fields.iter().any(|f| f.name==*field && f.ty==step.ty)
                {
                    let field = if field.bytes().all(|b| b.is_ascii_digit()) { field.to_string() } else { format!("r#{field}") };
                    let conversion = match tail {
                        [] => "",
                        [(Expr::ArgumentValue(_), _), (Expr::Method { name: "into", arguments, .. }, pos)] if arguments.is_empty() => {
                            // Include an identity conversion only if the checked call
                            // returned the field itself, through pure aliases.
                            let (frame, site)=self.site_in_frame(*pos)?;
                            let field_site=frame.sites.get(&(self.module,at.line,at.column))?.as_ref()?;
                            let origin=|mut id:usize| {while let Instruction::Alias(input)=frame.steps[id].instruction {id=input;} id};
                            if origin(site.value)!=origin(field_site.value) || step.ty!=Ty::I64 {return None;}
                            ".into()"
                        }
                        _=>return None,
                    };
                    let [associated]=tr.associated.as_slice() else{return None;};
                    let [decl]=tr.methods.as_slice() else{return None;};
                    let expected=format!("Self::{}",associated.name);
                    if !matches!(&decl.function.returns, Some(crate::parser::TypeName::Named(n)) if n==&expected)
                        || f.parameters.len()!=1 || !f.parameters[0].reference || f.parameters[0].mutable {return None;}
                    let (tr_name,assoc,method)=(ident(tr.name)?,ident(associated.name)?,ident(name)?);
                    let receiver_ty=self.rust_type(&v.ty)?;
                    let output=self.rust_type(&step.ty)?;
                    let decl=format!("{}\ntrait {tr_name} {{\n    type {assoc};\n    fn {method}(&self) -> Self::{assoc};\n}}\n",self.project.source_comment(self.module,tr.pos));
                    let method_loc=self.project.source_comment(self.module,f.pos);
                    let body=format!("{method_loc}\nimpl {tr_name} for {receiver_ty} {{\n    type {assoc} = {output};\n    fn {method}(&self) -> {output} {{\n        {}\n        self.{field}{conversion}\n    }}\n}}\n",self.project.source_comment(self.module,*at));
                    let mut items=self.definitions.items.borrow_mut();
                    items.insert(format!("#trait {tr_name}"),Some((decl,false)));
                    items.insert(format!("#impl {tr_name} for {receiver_ty}"),Some((body,false)));
                    return Some(Operand::Value(Value {code:format!("{}.{method}()",v.receiver()),ty:step.ty.clone(),fallible:v.fallible,local:false}));
                }
            }
            let module = match (tr.name, &receiver) {
                ("Clone", Operand::Value(v))
                    if self.derived_record(&v.ty).is_some_and(|s| s.derive_clone)
                        || self.copy_view_enum(&v.ty)
                        || (matches!(v.ty, Ty::Enum(_)) && shared_view(&v.ty) && v.ty == step.ty) =>
                {
                    Some("clone")
                }
                ("Copied", Operand::Value(v)) if option_item(&v.ty).is_some_and(|t| matches!(t,Ty::Struct(s) if s.is_borrow() && rust_copy(&s.0.arguments[0]))) => Some("borrow"),
                ("I64Arithmetic", Operand::Value(v)) if v.ty == Ty::I64 => Some("num"),
                ("CharExt", Operand::Value(v)) if v.ty == Ty::Char && matches!(name, "is_alphabetic" | "is_alphanumeric" | "is_ascii_alphabetic" | "is_ascii_alphanumeric") => Some("char"),
                ("Clone", Operand::Value(v))
                    if matches!(v.ty, Ty::String) || native_vector(&v.ty) || matches!(&v.ty,Ty::Hash(m) if m.value().is_none_or(|t| rust_copy(t) || *t == Ty::String)) =>
                {
                    Some("clone")
                }
                ("OptionExt", Operand::Value(v))
                    if option_item(&v.ty).is_some()
                        && matches!(name, "ok_or" | "unwrap_or" | "is_some" | "is_none") =>
                {
                    Some("option")
                }
                ("ResultExt", Operand::Value(v))
                    if result_items(&v.ty).is_some()
                        && matches!(name, "unwrap_or" | "is_ok" | "is_err" | "ok" | "err") =>
                {
                    Some("result")
                }
                _ => None,
            };
            if let Some(module) = module
                && self
                    .project
                    .std_item(&[module, tr.name, name], step.pos)
                    .ok()
                    == Some(*item)
            {
                let recv = receiver.value()?;
                let borrows = matches!(name, "clone" | "is_ok" | "is_err" | "is_some" | "is_none");
                let values = args
                    .into_iter()
                    .map(Operand::value)
                    .collect::<Option<Vec<_>>>()?;
                if (!borrows && !self.can_consume(&recv, repeated))
                    || values.iter().any(|v| !self.can_consume(v, repeated))
                {
                    return None;
                }
                let fallible = recv.fallible || values.iter().any(|v| v.fallible);
                let args = values
                    .into_iter()
                    .map(|v| v.code)
                    .collect::<Vec<_>>()
                    .join(", ");
                return Some(Operand::Value(Value {
                    code: format!("{}.{name}({args})", recv.receiver()),
                    ty: step.ty.clone(),
                    local: false,
                    fallible,
                }));
            }
        }
        if self
            .project
            .std_item(&["iter", "IntoIterator", "into_iter"], step.pos)
            .ok()
            == Some(*item)
        {
            return Some(Operand::Cursor(self.cursor(receiver, repeated)?));
        }
        match receiver {
            Operand::Cursor(cursor) => {
                return self.cursor_method(*item, step, cursor, args, scope, false);
            }
            Operand::CursorPlace(cursor) => {
                return self.cursor_method(*item, step, cursor, args, scope, true);
            }
            _ => {}
        }
        let is = |tr, method| {
            self.project.std_item(&["rayon", tr, method], step.pos).ok() == Some(*item)
        };
        if is("IntoParallelIterator", "par_iter") {
            let input = receiver.value()?;
            let Ty::Vector(el) = &input.ty else {
                return None;
            };
            if !scalar_vector(&input.ty) {
                return None;
            }
            return Some(Operand::Parallel {
                item: el.ty(),
                input,
                adapters: vec![],
                fallible: false,
            });
        }
        let Operand::Parallel {
            input,
            item: ty,
            mut adapters,
            fallible,
        } = receiver
        else {
            return None;
        };
        let mut args = args.into_iter();
        if is("ParallelIterator", "map") {
            let (adapter, item, fallible) =
                self.map_adapter(args.next()?, &ty, fallible, scope, "", false)?;
            adapters.push(adapter);
            return Some(Operand::Parallel {
                input,
                item,
                adapters,
                fallible,
            });
        }
        let (terminal, serial, returns_result) = if is("ParallelIterator", "reduce") {
            let (_, init) = self.callback(args.next()?, &[], scope)?;
            if init.fallible || init.ty != ty {
                return None;
            }
            let (params, body) = self.callback(args.next()?, &[ty.clone(), ty.clone()], scope)?;
            if fallible || body.fallible {
                if !fallible {
                    adapters.push(format!(".map(Ok::<_, {RUNTIME_ERROR}>)"));
                }
                let (_, item) = params.split_once(", ")?;
                let fold =
                    checked_callback(&params, &body.code, &format!("let {item} = {item}?;\n"));
                (
                    format!(
                        ".try_reduce(|| {}, |{params}| Ok({}))",
                        init.code, body.code
                    ),
                    format!(".try_fold({}, {fold})", init.code),
                    true,
                )
            } else {
                (
                    format!(".reduce(|| {}, |{params}| {})", init.code, body.code),
                    format!(".fold({}, |{params}| {})", init.code, body.code),
                    false,
                )
            }
        } else if is("ParallelIterator", "collect") {
            let collect = if fallible {
                format!(".collect::<Result<Vec<_>, {RUNTIME_ERROR}>>()")
            } else {
                ".collect::<Vec<_>>()".into()
            };
            (collect.clone(), collect, fallible)
        } else {
            return None;
        };
        let suffix = if returns_result { "?" } else { "" };
        let Instruction::Apply(Operator::Thread(op), _) = &step.instruction else {
            return None;
        };
        let inline = match op {
            ThreadOp::Collect(job, ..) => inline_worker(&frame.workers[*job]),
            ThreadOp::Reduce(job, combine, ..) => {
                inline_worker(&frame.workers[*job]) && inline_worker(&frame.workers[*combine])
            }
            _ => return None,
        };
        let prefix = self.diagnostic(step, "ThreadError", "");
        let mut pool = String::from("__airr_pool");
        while scope.contains_key(&pool) || self.definitions.items.borrow().contains_key(&pool) {
            pool.push('_');
        }
        let adapters: String = adapters.iter().map(|s| format!("{s}\n")).collect();
        let pipeline = |iter, terminal| format!("input.{iter}().copied()\n{adapters}{terminal}");
        let parallel = format!(
            "{pool}.install(|| {{\n{}}})",
            indent(&pipeline("par_iter", terminal))
        );
        let run = if inline {
            format!(
                "if input.len() <= 1 {{\n{}}} else {{\n{}}}",
                indent(&pipeline("iter", serial)),
                indent(&parallel)
            )
        } else {
            parallel
        };
        let code = format!(
            "{{\n    use airr_host_std::parallel::prelude::*;\n    let input = &{};\n    let {pool} = airr_host_std::parallel::pool().map_err(|e| format!(\"{{}}{{e}}\", {prefix}))?;\n{}}}",
            input.code,
            indent(&format!("{run}{suffix}"))
        );
        // Keep bindings introduced here hygienic with respect to the callbacks.
        if scope.contains_key("input") || scope.contains_key("item") {
            return None;
        }
        Some(Operand::Value(Value {
            code,
            ty: step.ty.clone(),
            fallible: true,
            local: false,
        }))
    }

    pub(super) fn callback(
        &self,
        f: Operand<'p, 'a>,
        inputs: &[Ty],
        scope: &Scope,
    ) -> Option<(String, Value)> {
        self.callback_with_item(f, inputs, scope, false)
    }

    pub(super) fn callback_with_item(
        &self,
        f: Operand<'p, 'a>,
        inputs: &[Ty],
        scope: &Scope,
        borrowed_text: bool,
    ) -> Option<(String, Value)> {
        match f {
            Operand::Function(m, i) => {
                let (name, ty, fallible) = self.helper(m, i, inputs, None)?;
                let suffix = if fallible { "?" } else { "" };
                let args = (0..inputs.len())
                    .map(|i| format!("arg{i}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                Some((
                    args.clone(),
                    Value {
                        code: format!("self::{name}({args}){suffix}"),
                        ty,
                        fallible,
                        local: false,
                    },
                ))
            }
            Operand::Closure(f) => {
                let (pattern, body) = match f.body.as_slice() {
                    [body] => (None, body),
                    [unpack, body] if matches!(unpack.expression.as_slice(), [(Expr::Name(n), _)] if f.parameters.len() == 1 && n == f.parameters[0].name && n.starts_with('(')) =>
                        (Some(unpack.pattern.as_ref()?), body),
                    _ => return None,
                };
                if f.parameters.len() != inputs.len() || body.binding.is_some() {
                    return None;
                }
                let mut writes = HashMap::new();
                inventory(&f.body, &mut HashMap::new(), &mut writes);
                if writes.keys().any(|name| scope.contains_key(name)) {
                    return None;
                }
                let mut inner = scope.clone();
                let mut params = Vec::new();
                for (index, (p, ty)) in f.parameters.iter().zip(inputs).enumerate() {
                    if p.mutable || p.reference {
                        return None;
                    }
                    if let Some(pattern) = pattern {
                        let fields = ty.tuple_fields()?;
                        if fields.len() != pattern.fields.len() { return None; }
                        let mut names = Vec::new();
                        for (&(name, _, reference), ty) in pattern.fields.iter().zip(fields) {
                            if reference { return None; }
                            if name != "_" { inner.insert(ident(name)?.into(), Binding::Value(ty.clone())); }
                            names.push(name);
                        }
                        params.push(format!("({},)", names.join(", ")));
                    } else {
                        let n = ident(p.name)?;
                        let binding = if borrowed_text && index + 1 == inputs.len() {
                            Binding::BorrowedStr
                        } else {
                            Binding::Value(ty.clone())
                        };
                        inner.insert(n.into(), binding);
                        params.push(n.to_owned());
                    }
                }
                let prior = self.propagated.borrow().len();
                let returns = self.returns.get();
                let body = self
                    .expression(&body.expression, &inner, true, true)?
                    .value()?;
                if self.propagated.borrow().len() != prior || self.returns.get() != returns {
                    return None;
                }
                if !self.can_consume(&body, true) {
                    return None;
                }
                Some((params.join(", "), body))
            }
            _ => None,
        }
    }

    pub(super) fn call(
        &self,
        at: Position,
        site: &SourceSite,
        frame: &'p Checked,
        args: Vec<Operand<'p, 'a>>,
        labels: &[Option<&str>],
        scope: &Scope,
        repeated: bool,
        needed: bool,
    ) -> Option<Operand<'p, 'a>> {
        let mut args = args.into_iter();
        let step = &frame.steps[site.value];
        if args.len() == 1 && let Some(op) = self.math_operator(site) {
            return self.scalar_math(op, args.next()?.value()?, frame, site).map(Operand::Value);
        }
        let value = match site.target.as_ref()? {
            Target::Item(item @ Item::TraitMethod(..))
                if matches!(&step.ty, Ty::Struct(s) if s.is_borrow())
                    && self.project.std_item(&["clone", "Clone", "clone"], step.pos).ok() == Some(*item) =>
            {
                let view = args.next()?.value()?;
                if view.ty != step.ty { return None; }
                view
            }
            Target::Item(Item::Type(_))
                if matches!(
                    step.instruction,
                    Instruction::Apply(Operator::Hash(crate::value::HashOp::New(_)), _)
                ) =>
            {
                self.rust_type(&step.ty)?;
                let Ty::Hash(map) = &step.ty else { return None };
                Value::new(
                    format!("std::collections::{}::new()", map.name()),
                    step.ty.clone(),
                )
            }
            Target::Builtin(Operator::BoxNew(_)) => {
                let item = args.next()?.value()?;
                if !self.can_consume(&item, repeated) {
                    return None;
                }
                Value {
                    code: format!("Box::new({})", item.code),
                    ty: step.ty.clone(),
                    local: false,
                    fallible: item.fallible,
                }
            }
            Target::Item(Item::RustFunction(id)) => {
                let function = self.project.rust.function(*id);
                if matches!(step.instruction, Instruction::Apply(Operator::MutexLock(_), _)) && function.path == "::std::sync::Mutex::lock" {
                    let receiver = args.next()?.value()?;
                    return Some(Operand::Value(Value { code: format!("{}.lock()", receiver.receiver()), ty: step.ty.clone(), local: false, fallible: receiver.fallible }));
                }
                let callback = function.signature.as_ref().ok().and_then(|s| s.callable.as_ref());
                if function.mapping.is_some() || callback.is_some() {
                    let (slot, arity) = callback.map_or((1, 1), |cb| (cb.slot, cb.inputs.len()));
                    let mut fallible = false;
                    let mut params = Vec::new();
                    for (i, arg) in args.enumerate() {
                        if labels[i].is_some() { return None }
                        let code = if i == slot {
                            let Operand::Callback { name, captures } = arg else { return None };
                            callback_argument(&name, &captures, arity, scope)
                        } else {
                            let value = arg.value()?;
                            if !self.can_consume(&value, repeated) { return None }
                            fallible |= value.fallible;
                            value.code
                        };
                        params.push(code);
                    }
                    return Some(Operand::Value(Value { code: format!("{}({})", function.path, params.join(", ")), ty: step.ty.clone(), fallible, local: false }));
                }
                let Instruction::RustCall(f, _) = &step.instruction else {
                    return None;
                };
                let sig = f.signature.as_ref().ok()?;
                if args.len() == 1 && labels == [None] && matches!(f.path.as_str(),
                    "::std::sync::Mutex::new" | "::std::sync::Arc::new" | "::std::sync::Arc::clone" | "::std::mem::drop")
                {
                    let v = args.next()?.value()?;
                    let code = match f.path.as_str() {
                        "::std::sync::Arc::clone" => format!("::std::sync::Arc::clone(&{})", v.code),
                        path if self.rust_type(&v.ty).is_some() && self.can_consume(&v, repeated) =>
                            format!("{path}({})", v.code),
                        _ => return None,
                    };
                    return Some(Operand::Value(Value { code, ty: step.ty.clone(), local: false, fallible: v.fallible }));
                }
                if matches!(&sig.output, crate::rust_crates::RustType::BorrowedStr(origins)
                    if origins.iter().any(|&i| matches!(sig.inputs[i].1, crate::rust_crates::RustType::Shared(_)))) {
                    return None;
                }
                // Native slice results need storage at AirR value boundaries.
                // The CFG emitter handles conversions inside Option, Result and tuples too.
                if f.thread.is_some() || f.callback.is_some() || sig.receivers.is_some() || sig.output.needs_storage() || sig.inputs.iter().any(|(_,t)| t.needs_storage() || matches!(t, crate::rust_crates::RustType::Shared(inner) if inner.needs_storage())) || sig.has_writebacks() {
                    return None;
                }
                let mut values = Vec::new();
                let mut fallible = false;
                let mut stable = true;
                for ((name, ty), (arg, label)) in sig.inputs.iter().zip(args.by_ref().zip(labels)) {
                    if label.is_some_and(|n| n != name) {
                        return None;
                    }
                    if matches!(ty, crate::rust_crates::RustType::Str | crate::rust_crates::RustType::StaticStr | crate::rust_crates::RustType::TextArgument(_)) {
                        let (v, lives) = if matches!(ty, crate::rust_crates::RustType::StaticStr) {
                            (arg.static_str()?, true)
                        } else {
                            arg.str_argument()?
                        };
                        if matches!(&sig.output, crate::rust_crates::RustType::BorrowedStr(origins) if origins.contains(&values.len()))
                        {
                            stable &= lives;
                        }
                        fallible |= v.fallible;
                        values.push(v.code);
                        continue;
                    }
                    if let crate::rust_crates::RustType::DynTrait(tr) = ty
                        && tr.accepts(&Ty::String)
                        && let Operand::BorrowedStr { value, .. } = arg
                    {
                        fallible |= value.fallible;
                        values.push(format!("&({})", value.code));
                        continue;
                    }
                    let v = arg.value()?;
                    fallible |= v.fallible;
                    values.push(match ty {
                        crate::rust_crates::RustType::Scalar(Ty::Usize) if v.ty == Ty::I64 => format!("({} as usize)", v.code),
                        crate::rust_crates::RustType::Scalar(Ty::RustNumber(n)) if matches!(v.ty,Ty::I64 | Ty::F64) =>
                            format!("({} as {})", v.code, n.name()),
                        crate::rust_crates::RustType::Shared(_)
                        | crate::rust_crates::RustType::DynTrait(_) => format!("&({})", v.code),
                        crate::rust_crates::RustType::Slice(_) if v.ty == Ty::ByteView =>
                            format!("{}.as_bytes()", v.receiver()),
                        crate::rust_crates::RustType::StringSlice | crate::rust_crates::RustType::Slice(_) => {
                            format!("{}.as_slice()", v.receiver())
                        }
                        _ if self.can_consume(&v, repeated) => v.code,
                        _ => return None,
                    });
                }
                let (dependency, path) = f.path.trim_start_matches("::").split_once("::")?;
                let prefix = if dependency == "crate" {
                    "crate".into()
                } else {
                    let alias = self.project.modules[self.module]
                        .libraries
                        .iter()
                        .filter_map(|(name, item)| match item {
                            Item::RustCrate(id)
                                if self.project.rust.dependency_alias(*id) == Some(dependency)
                                    && name != dependency =>
                            {
                                ident(name)
                            }
                            _ => None,
                        })
                        .min();
                    if let Some(alias) = alias {
                        self.definitions.items.borrow_mut().insert(
                            format!("#import {alias}"),
                            Some((format!("use ::{dependency} as {alias};\n"), false)),
                        );
                        alias.to_owned()
                    } else {
                        format!("::{dependency}")
                    }
                };
                let path = path
                    .split("::")
                    .map(|segment| {
                        segment
                            .strip_prefix("r#")
                            .and_then(ident)
                            .unwrap_or(segment)
                    })
                    .collect::<Vec<_>>()
                    .join("::");
                let value = Value {
                    code: format!("{prefix}::{path}({})", values.join(", ")),
                    ty: step.ty.clone(),
                    local: false,
                    fallible,
                };
                if sig.output.is_str_view() {
                    return Some(Operand::BorrowedStr { value, stable });
                }
                value
            }
            Target::Item(Item::ArenaNew(_)) => Value::new(
                format!("<{}>::new()", self.rust_type(&step.ty)?),
                step.ty.clone(),
            ),
            Target::Item(Item::RefinementCheck(..)) => {
                self.try_refinement(args.next()?.value()?, &step.ty)?
            }
            Target::Item(Item::Struct(..)) if self.project.refinement(&step.ty).is_some() => {
                self.refinement_conversion(args.next()?.value()?, &step.ty)?
            }
            Target::Item(Item::Struct(m, index)) if self.module_types.is_some() => {
                let decl = &self.project.modules[*m].file.structs[*index];
                let rust = self.rust_type(&step.ty)?;
                let constructor = if self.definitions.imported_records.borrow().contains_key(&rust) {
                    &rust
                } else {
                    if *m != self.module || rust != decl.name && self.module_types?.name(decl.name).is_none() { return None; }
                    decl.name
                };
                let Ty::Struct(record) = &step.ty else { return None };
                let fields = args.enumerate().map(|(i, value)| {
                    let field = match labels[i] {
                        Some(name) => record.0.fields.iter().find(|f| f.name == name)?,
                        None => record.0.fields.get(i)?,
                    };
                    if matches!(&field.ty, Ty::Struct(s) if s.is_borrow() && s.0.arguments[0] == Ty::String)
                        && matches!(value, Operand::Text(_) | Operand::BorrowedStr { .. })
                    {
                        value.static_str()
                    } else {
                        value.value()
                    }
                }).collect::<Option<Vec<_>>>()?;
                let fallible = fields.iter().any(|v| v.fallible);
                let mut values = Vec::new();
                for (i, v) in fields.into_iter().enumerate() {
                    let code = if self.can_consume(&v, repeated) {
                        v.code
                    } else {
                        format!("{}.clone()", v.receiver())
                    };
                    values.push(if decl.positional {
                        code
                    } else {
                        let field = labels[i].unwrap_or(&decl.fields[i].0);
                        format!("r#{field}: {code}")
                    });
                }
                Value {
                    code: if decl.positional {
                        format!("{}({})", decl.name, values.join(", "))
                    } else {
                        format!("{} {{ {} }}", constructor, values.join(", "))
                    },
                    ty: step.ty.clone(),
                    local: false,
                    fallible,
                }
            }
            Target::Item(item @ Item::Variant(..)) if labels.iter().all(Option::is_none) => {
                let ty = self.rust_type(&step.ty)?;
                let Item::Variant(m, e, tag) = *item else {
                    unreachable!()
                };
                let layout = &self.project.modules[m].file.enums[e];
                let name = variant_name(layout.variants[tag].0)?;
                if step.ty == Ty::Nat && self.project.is_std_enum(m, e, "Nat") {
                    let value = match name {
                        "zero" => Value::new("airr_host_std::Nat::default()", Ty::Nat),
                        "succ" => {
                            let arg = args.next()?.value()?;
                            Value {
                                code: format!("({}).succ()", arg.code),
                                ty: Ty::Nat,
                                local: false,
                                fallible: arg.fallible,
                            }
                        }
                        _ => return None,
                    };
                    return Some(Operand::Value(value));
                }
                if !matches!(&step.ty, Ty::Enum(t) if t.0.name == layout.name && t.0.module == self.project.modules[m].identity)
                {
                    return None;
                }
                let mut values = args
                    .by_ref()
                    .map(Operand::value)
                    .collect::<Option<Vec<_>>>()?;
                if !values.iter().all(|v| self.can_consume(v, repeated)) {
                    return None;
                }
                let fallible = values.iter().any(|v| v.fallible);
                let mut code =
                    if self.project.is_std_enum(m, e, "List") {
                        let variant = match values.as_mut_slice() {
                            [] => "Nil",
                            [_, tail] => {
                                tail.code = format!("Box::new({})", tail.code);
                                "Cons"
                            }
                            _ => return None,
                        };
                        format!("<{ty}>::{variant}")
                    } else if option_item(&step.ty).is_some() || result_items(&step.ty).is_some() {
                        format!("<{ty}>::{name}")
                    } else {
                        format!("{}::{name}", ident(layout.name)?)
                    };
                if !values.is_empty() {
                    write!(
                        code,
                        "({})",
                        values
                            .into_iter()
                            .map(|v| v.code)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                    .ok()?;
                }
                Value {
                    code,
                    ty: step.ty.clone(),
                    local: false,
                    fallible,
                }
            }
            Target::Builtin(Operator::FormatFixed) => {
                self.fixed(step, args.next()?.value()?, args.next()?.value()?, labels)?
            }
            Target::Builtin(op) if labels.iter().all(Option::is_none) => match op {
                Operator::IsNan | Operator::IsFinite => {
                    let input = args.next()?.value()?;
                    let code = match input.ty {
                        ref ty if ty.is_float() => {
                            let method = if *op == Operator::IsNan { "is_nan" } else { "is_finite" };
                            format!("{}.{method}()", input.receiver())
                        }
                        // The answer is constant, but the argument may have effects.
                        Ty::I64 if input.integer_literal().is_some() => (*op == Operator::IsFinite).to_string(),
                        Ty::I64 => format!("{{ let _ = {}; {} }}", input.code, *op == Operator::IsFinite),
                        _ => return None,
                    };
                    Value { code, ty: Ty::Bool, fallible: input.fallible, local: false }
                }
                Operator::Io(IoOp::Stdout | IoOp::Stderr, _) => Value::new("()", step.ty.clone()),
                Operator::StringRange(_) => return self.string_range(args.next()?, args.next()?, args.next()?, step),
                Operator::CopyBorrowed => {
                    let v=args.next()?.value()?;
                    if !matches!(&v.ty,Ty::Struct(s) if s.is_borrow() && s.0.arguments[0]==step.ty && rust_copy(&step.ty)){return None;}
                    Value {code:format!("*{}",v.receiver()),ty:step.ty.clone(),fallible:v.fallible,local:false}
                }
                Operator::SliceFirst(_) => {
                    let v = match args.next()? {
                        Operand::BorrowedSlice(v) => v,
                        Operand::Value(v) if v.local => v,
                        _ => return None,
                    };
                    let method = if v.ty.vector_element()? == Ty::String {
                        ".first().map(String::as_str)"
                    } else { ".first()" };
                    return Some(Operand::Value(Value {
                        code: format!("{}{method}", v.receiver()), ty: step.ty.clone(),
                        local: false, fallible: v.fallible,
                    }));
                }
                Operator::BorrowStr => return self.string_view(args.next()?, step),
                Operator::FromUtf8 => {
                    let v = args.next()?.length_input()?;
                    let bytes = match v.ty {
                        Ty::ByteView => format!("{}.as_bytes()", v.receiver()),
                        Ty::Vector(Element::U8) => format!("&({})", v.code),
                        _ => return None,
                    };
                    let prefix = self.diagnostic(step, "Utf8Error", "");
                    Value {
                        code: format!("std::str::from_utf8({bytes}).map_err(|e| format!(\"{{}}{{e}}\", {prefix}))?.to_owned()"),
                        ty: Ty::String, fallible: true, local: false,
                    }
                }
                Operator::AsF64 => {
                    let input = args.next()?.value()?;
                    if !matches!(input.ty, Ty::I64 | Ty::U8 | Ty::F64) {
                        return None;
                    }
                    Value {
                        code: format!("({} as f64)", input.code),
                        ty: Ty::F64,
                        local: false,
                        fallible: input.fallible,
                    }
                }
                Operator::Append if native_vector(&step.ty) => {
                    let vector = args.next()?.value()?;
                    let item = args.next()?.value()?;
                    if vector.ty != step.ty || vector.ty.vector_element()? != item.ty {
                        return None;
                    }
                    // Inside a loop the CFG emitter can move the accumulator or
                    // reuse a consumed input prefix. Cloning here is quadratic.
                    if repeated && vector.local {
                        return None;
                    }
                    // append returns a new row. Keep existing session inputs
                    // available, including strings reused in later records.
                    let owned = |v: &Value| {
                        if v.local && !rust_copy(&v.ty) {
                            format!("{}.clone()", v.receiver())
                        } else {
                            v.code.clone()
                        }
                    };
                    Value {
                        code: format!("{{ let (mut xs, item) = ({}, {}); xs.push(item); xs }}",
                            owned(&vector), owned(&item)),
                        ty: step.ty.clone(), local: false, fallible: vector.fallible || item.fallible,
                    }
                }
                Operator::Vector if native_vector(&step.ty) => {
                    let values = args.map(Operand::value).collect::<Option<Vec<_>>>()?;
                    let item = step.ty.vector_element()?;
                    if values.iter().any(|v| v.ty != item) {
                        return None;
                    }
                    if values.is_empty() {
                        return Some(Operand::Value(Value::new(
                            format!("Vec::<{}>::new()", self.rust_type(&item)?),
                            step.ty.clone(),
                        )));
                    }
                    let fallible = values.iter().any(|v| v.fallible);
                    let code = values
                        .into_iter()
                        .map(|v| {
                            if self.can_consume(&v, repeated) {
                                v.code
                            } else {
                                format!("{}.clone()", v.receiver())
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Some(Operand::Value(Value {
                        code: format!("vec![{code}]"),
                        ty: step.ty.clone(),
                        fallible,
                        local: false,
                    }));
                }
                Operator::Filled(Element::I64) => {
                    return Some(Operand::Filled {
                        count: args.next()?.value()?,
                        location: self.diagnostic(step, "LengthError", ""),
                    });
                }
                Operator::Indices => match args.next()? {
                    Operand::Filled { count, location } => vector("indices(", count, &location),
                    operand => {
                        let v = operand.value()?;
                        Value {
                            code: format!("(0..{}.len() as i64).collect::<Vec<_>>()", v.code),
                            ty: step.ty.clone(),
                            local: false,
                            fallible: v.fallible,
                        }
                    }
                },
                Operator::CheckedI64 => {
                    let value = args.next()?.value()?;
                    if !matches!(value.ty, Ty::Char | Ty::U8) {
                        return None;
                    }
                    Value {
                        code: format!("({} as i64)", value.code),
                        ty: Ty::I64,
                        local: false,
                        fallible: value.fallible,
                    }
                }
                Operator::Assert => {
                    let condition = args.next()?.value()?;
                    let message = self.diagnostic(step, "AssertionError", "expected true, actual false");
                    Value {
                        code: format!("{{ if !({}) {{ return Err({message}.into()); }} }}", condition.code),
                        ty: Ty::Null,
                        fallible: true,
                        local: false,
                    }
                }
                Operator::AssertEq | Operator::AssertNe => {
                    self.comparison_assertion(op, step, args.next()?, args.next()?)?
                }
                Operator::AssertAbsDiffEq | Operator::AssertRelativeEq | Operator::AssertUlpsEq => {
                    if !matches!(&step.instruction, Instruction::Apply(checked, _) if checked == op) {
                        return None;
                    }
                    let values = args.map(|arg| Some(arg.value()?.code)).collect::<Option<Vec<_>>>()?;
                    let (file, pos) = self.diagnostics.location(&step.artifact_source, step.pos);
                    let site = format!("{file}:{}:{}", pos.line, pos.column);
                    Value {
                        code: crate::aot::numeric::tolerance(op, &values, "airr_host_std", &site)?,
                        ty: Ty::Null,
                        local: false,
                        fallible: true,
                    }
                }
                Operator::Print => {
                    let input = args.next()?;
                    let v = if needed { input.value()? } else { input.display_input()? };
                    if needed && v.local && (v.ty == Ty::String || matches!(v.ty, Ty::Vector(_))) {
                        return None;
                    }
                    // A statement borrows its operand directly through format_args!.
                    // A print used as an expression must also return that same value.
                    let value = if needed { "value" } else { &v.code };
                    let prefix = self.diagnostics.at(
                        Diagnostic::new("IoError", step.pos, ""), &step.artifact_source,
                    );
                    let line = |template: &str, arg: &str| format!(
                        "airr_host_std::write_line(format_args!({template:?}, {arg}), {prefix:?})?"
                    );
                    let write = match &v.ty {
                        Ty::I64 | Ty::Usize | Ty::U8 | Ty::RustNumber(_) | Ty::Bool | Ty::Nat => line("{}", value),
                        ty if scalars::native_debug(ty) => line("{:?}", value),
                        Ty::Vector(Element::Struct(_)) if native_vector(&v.ty) => line("{:?}", value),
                        ty if option_item(ty).is_some_and(native_vector) => line("{:?}", value),
                        ty if result_items(ty).is_some_and(|(ok, err)|
                            *ok == Ty::I64 && self.project.is_overflow_error(err)) => {
                            // Only a printed result needs the AirR field name.
                            let ok = line("Ok({})", "n");
                            let err = line("Err(OverflowError(message = {:?}))", "e.0");
                            format!("match &({value}) {{ Ok(n) => {ok}, Err(e) => {err} }}")
                        }
                        Ty::Struct(s) if s.is_borrow() && matches!(s.0.arguments[0], Ty::String | Ty::Char | Ty::I64 | Ty::Usize | Ty::U8 | Ty::Bool) =>
                            line("ref {:?}", value),
                        _ => return None,
                    };
                    let (code, ty) = if needed {
                        (format!("{{ let value = {}; {write}; value }}", v.code), v.ty)
                    } else {
                        (write, Ty::Null)
                    };
                    Value { code, ty, fallible: true, local: false }
                }
                Operator::Nchar if args.len() == 1 => {
                    let text = args.next()?.length_input()?;
                    Value {
                        code: format!("({}.chars().count() as i64)", text.receiver()),
                        ty: Ty::I64,
                        local: false,
                        fallible: text.fallible,
                    }
                }
                Operator::Length => {
                    let v = args.next()?.length_input()?;
                    let code = match v.ty {
                        Ty::Vector(_) | Ty::Hash(_) => format!("({}.len() as i64)", v.receiver()),
                        // A scalar is one element. Evaluate the argument once
                        // for effects and errors without moving the owner.
                        Ty::String | Ty::U8 | Ty::Char | Ty::I64 | Ty::Bool | Ty::F64 =>
                            format!("{{ let _ = &({}); 1_i64 }}", v.code),
                        _ => return None,
                    };
                    Value {
                        code,
                        ty: Ty::I64,
                        local: false,
                        fallible: v.fallible,
                    }
                }
                Operator::BitAnd | Operator::BitOr | Operator::BitXor => {
                    self.binary(step, op, args.next()?.value()?, args.next()?.value()?)?
                }
                _ => return None,
            },
            Target::Item(item @ Item::Function(m, i)) => {
                if self.project.record_dependency_sites {
                    let f = &self.project.modules[*m].file.functions[*i];
                    if self.project.is_standard(*m) && self.project.modules[*m].name == "std.python.timeit" && matches!(f.name,"timeit"|"repeat") {
                        return self.python_timeit(f.name, step, args, scope);
                    }
                    if self.project.is_standard(*m) && self.project.modules[*m].name == "std.python.itertools" {
                        return self.python_itertools(f.name, args, scope);
                    }
                    if matches!(f.name, "len" | "sorted" | "enumerate" | "zip")
                        && self.project.std_item(&["python", "builtins", f.name], step.pos).ok() == Some(*item)
                        && labels.iter().zip(&f.parameters).all(|(label,p)| label.is_none_or(|n| n == p.name))
                    {
                        return self.python_builtin(f.name, step, args);
                    }
                }
                if self.project.std_item(&["thread", "current"], step.pos).ok() == Some(*item) {
                    return Some(Operand::Value(Value::new("std::thread::current()", step.ty.clone())));
                }
                if self.project.std_item(&["i64", "from_str"], step.pos).ok() == Some(*item) {
                    if labels.first()?.is_some_and(|name| name != "text") {
                        return None;
                    }
                    let text = args.next()?.value()?;
                    return Some(Operand::Value(Value {
                        code: format!("{}.parse::<i64>()", text.receiver()),
                        ty: step.ty.clone(),
                        local: false,
                        fallible: text.fallible,
                    }));
                }
                if self.project.std_item(&["slice", "iter"], step.pos).ok() == Some(*item) {
                    if labels.first()?.is_some_and(|label| label != "values") {
                        return None;
                    }
                    return Some(Operand::Cursor(self.cursor(args.next()?, repeated)?));
                }
                if self.project.std_item(&["vec", "from_elem"], step.pos).ok() == Some(*item) {
                    let value = args.next()?.value()?;
                    let count = args.next()?.value()?;
                    if !labels
                        .iter()
                        .zip(["value", "count"])
                        .all(|(label, name)| label.is_none_or(|n| n == name))
                        || !scalar_vector(&step.ty)
                        || step.ty.vector_element()? != value.ty
                    {
                        return None;
                    }
                    let loc = self.diagnostic(step, "LengthError", "");
                    return Some(Operand::Value(Value {
                        code: format!(
                            "airr_host_std::vector_storage::filled({}, {}).map_err(|e| format!(\"{{}}{{e}}\", {loc}))?",
                            value.code, count.code
                        ),
                        ty: step.ty.clone(),
                        local: false,
                        fallible: true,
                    }));
                }
                let Some(name) = ["map", "filter", "reduce"].into_iter().find(|name| {
                    self.project.std_item(&["iter", name], step.pos).ok() == Some(*item)
                }) else {
                    let Item::Function(m, i) = *item else {
                        unreachable!()
                    };
                    let f = &self.project.modules[m].file.functions[i];
                    if !labels
                        .iter()
                        .zip(&f.parameters)
                        .all(|(label, param)| label.is_none_or(|n| n == param.name))
                    {
                        // Already-bound shared inputs and copyable locals can
                        // change order without moving an effect across a read.
                        if f.parameters.iter().any(|p| p.mutable)
                            || !args.as_slice().iter().all(|arg| match arg {
                                Operand::BorrowedStr { value, .. } => ident(&value.code).is_some(),
                                Operand::Value(v) => v.local && rust_copy(&v.ty) && ident(&v.code).is_some(),
                                _ => false,
                            })
                        {
                            return None;
                        }
                        let params = f.parameters.iter().map(|p| p.name).collect::<Vec<_>>();
                        let arguments = labels.iter().map(|&label| crate::parser::Argument {
                            label, access: Access::Read,
                        }).collect::<Vec<_>>();
                        let order = crate::check::bind_arguments(
                            f.name, &params, &arguments, &(0..args.len()).collect::<Vec<_>>(), step.pos,
                        ).ok()?;
                        let mut values = args.map(Some).collect::<Vec<_>>();
                        args = order.into_iter().map(|i| values[i].take()).collect::<Option<Vec<_>>>()?.into_iter();
                    }
                    let (args, setup) =
                        places::call_inputs(f, args, scope, |operand, param| {
                            if let Operand::Function(m, i) = operand
                                && !param.mutable && !param.reference
                            {
                                return self.borrowed_callback(m, i);
                            }
                            if param.reference && !param.mutable {
                                match operand {
                                    Operand::Text(_) => return operand.static_str(),
                                    Operand::BorrowedStr { value, .. }
                                    | Operand::BorrowedSlice(value) => return Some(value),
                                    Operand::Slice { base, range, location } => {
                                        return Some(Value {
                                            code: format!("airr_host_std::vector_storage::slice(&{}, {range}, {location})?", base.code),
                                            ty: base.ty,
                                            local: false,
                                            fallible: true,
                                        });
                                    }
                                    other => {
                                        let mut value = other.place_or_value()?;
                                        value.code = format!("&{}", value.code);
                                        return Some(value);
                                    }
                                }
                            }
                            let mut value = if param.mutable {
                                operand.place_or_value()?
                            } else {
                                operand.value()?
                            };
                            if !param.mutable && !param.reference
                                && matches!(value.ty, Ty::F64 | Ty::I64 | Ty::Struct(_))
                                && let Some(hint @ crate::parser::TypeName::Named(_)) = &param.ty
                                && let Ok(ty) = self.project.resolve_type(m, hint, f.pos, None)
                            {
                                value = self.refinement_conversion(value, &ty)?;
                            }
                            if param.mutable {
                                if !value.local {
                                    return None;
                                }
                                value.code = format!("&mut {}", value.code);
                            } else if value.local && self.project.record_dependency_sites && value.ty == Ty::String {
                                value.code = format!("{}.clone()", value.receiver());
                            } else if value.ty == Ty::Nat && !self.can_consume(&value, repeated) {
                                value.code = format!("{}.clone()", value.receiver());
                            } else if !self.can_consume(&value, repeated) {
                                return None;
                            }
                            Some(value)
                        })?;
                    // A REPL prefix can contain multiple specializations of
                    // one generic function. Let Rust specialize these thin
                    // adapters at each call instead of caching one signature.
                    if self.project.record_dependency_sites && self.project.is_standard(m) {
                        let adapter = |call: Operand<'p, 'a>| {
                            Some(Operand::Value(call.value()?.with_setup(&setup)))
                        };
                        match self.project.modules[m].name.as_str() {
                            "std.compat.queues" => return adapter(compat_queues::construct(f.name, step, args)?),
                            "std.python.bisect" | "std.python.heapq" => {
                                return adapter(python::adapter("containers", f.name, step, args)?);
                            }
                            "std.python.collections" if matches!(f.name, "Counter" | "deque") => {
                                let v = args.into_iter().next()?;
                                let method = if f.name == "Counter" { "counter" } else { "deque" };
                                let record = self.rust_type(&step.ty)?;
                                return adapter(Operand::Value(Value {
                                    code: format!("{record} {{ r#state: airr_host_std::containers::Storage::{method}({}) }}",v.code),
                                    ty: step.ty.clone(), local:false, fallible:v.fallible,
                                }));
                            }
                            "std.python.math" => return adapter(python::adapter("numbers", f.name, step, args)?),
                            "std.python.statistics" => return adapter(python::adapter("statistics", f.name, step, args)?),
                            "std.python.json" if f.name == "dump" => return adapter(self.python_dump(step, args)?),
                            module @ ("std.python.tomllib" | "std.python.json") if f.name=="load" || (module=="std.python.tomllib" && f.name=="loads") => {
                                return adapter(self.python_load(module, f.name, step, args.into_iter().next()?)?);
                            }
                            _ => {}
                        }
                    }
                    let types = args.iter().map(|v| v.ty.clone()).collect::<Vec<_>>();
                    let (name, ty, may_fail) = self.helper(m, i, &types, Some((at, step)))?;
                    let ty = if f.is_async { step.ty.clone() } else { ty };
                    let name = qualified(&name, scope);
                    let suffix = if may_fail { "?" } else { "" };
                    let fallible = may_fail || args.iter().any(|arg| arg.fallible);
                    let arguments = if let Some(plan) = &self.prefix
                        && !self.private_contract && m == 0 && f.pos == plan.definition
                        && f.name == plan.helper
                    {
                        format!("&mut *{}", ident(&plan.counter)?)
                    } else {
                        args.into_iter().map(|v| v.code).collect::<Vec<_>>().join(", ")
                    };
                    let value = Value {
                        code: format!("{name}({arguments}){suffix}"),
                        ty,
                        fallible,
                        local: false,
                    }
                    .with_setup(&setup);
                    return Some(if !f.is_async && f.return_origins.is_static() {
                        Operand::BorrowedStr { value, stable: true }
                    } else {
                        Operand::Value(value)
                    });
                };
                if labels
                    .iter()
                    .enumerate()
                    .any(|(i, l)| l.is_some_and(|n| Some(&n) != ["x", "f", "init"].get(i)))
                {
                    return None;
                }
                let iter = self.cursor(args.next()?, repeated)?;
                let f = args.next()?;
                let (method, params) = if name == "reduce" {
                    ("fold", vec![args.next()?, f])
                } else {
                    (name, vec![f])
                };
                let method = self
                    .project
                    .std_item(&["iter", "Iterator", method], step.pos)
                    .ok()?;
                return self.cursor_method(method, step, iter, params, scope, false);
            }
            _ => return None,
        };
        Some(Operand::Value(value))
    }
}
