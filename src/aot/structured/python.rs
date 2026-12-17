//! REPL lowering for checked std::python adapters. Keep lazy iterators as
//! cursors so consumers use the same path as std::iter.
use super::*;

/// All arguments here have already been checked and put in parameter order.
pub(super) fn adapter<'p, 'a>(
    module: &str,
    name: &str,
    step: &Step,
    args: Vec<Value>,
) -> Option<Operand<'p, 'a>> {
    let fallible = args.iter().any(|arg| arg.fallible);
    let params = args
        .into_iter()
        .map(|arg| arg.code)
        .collect::<Vec<_>>()
        .join(", ");
    Some(Operand::Value(Value {
        code: format!("airr_host_std::{module}::{}({params})", ident(name)?),
        ty: step.ty.clone(),
        fallible,
        local: false,
    }))
}

impl<'p, 'a> Emitter<'p, 'a> {
    // One session can use both json.loads and tomllib.loads, and load can
    // have a different Source in each cell. Keep the concrete input at
    // the call site and wrap the parser's result in the checked AirR type.
    pub(super) fn python_load(
        &self,
        format: &str,
        name: &str,
        step: &Step,
        arg: Value,
    ) -> Option<Operand<'p, 'a>> {
        let (output, _) = result_items(&step.ty)?;
        let record = self.rust_type(output)?;
        let (parse, field) = match format {
            "std.python.json" => ("json::parse", "text"),
            "std.python.tomllib" => ("tomllib::loads", "node"),
            _ => return None,
        };
        let input = arg.code;
        let parsed = if name == "loads" {
            format!("airr_host_std::tomllib::loads(&({input}))")
        } else {
            let text = if arg.ty == Ty::String && format == "std.python.tomllib" {
                format!("airr_host_std::tomllib::read_path({input})")
            } else {
                let Item::Struct(m, i) = self.project.nominal_item(&arg.ty)? else {
                    return None;
                };
                if !self.project.is_standard(m) {
                    return None;
                }
                let module = &self.project.modules[m];
                match (module.name.as_str(), module.file.structs[i].name) {
                    ("std.python.tempfile", "TempFile") => format!("({input}).r#owner.read()"),
                    ("std.python.io", "TextStream") => format!("({input}).r#state.text(-1, false)"),
                    ("std.python.sys", "Input") => {
                        format!("{{ let _ = {input}; airr_host_std::script_io::stdin_read() }}")
                    }
                    _ => return None,
                }
            };
            format!("({text}).and_then(|s| airr_host_std::{parse}(&s))")
        };
        Some(Operand::Value(Value {
            code: format!("({parsed}).map(|node| {record} {{ r#{field}: node }})"),
            ty: step.ty.clone(),
            fallible: arg.fallible,
            local: false,
        }))
    }

    pub(super) fn python_dump(&self, step: &Step, args: Vec<Value>) -> Option<Operand<'p, 'a>> {
        let [value, fp, indent, sort, ascii] = args.as_slice() else {
            return None;
        };
        let Item::Struct(m, i) = self.project.nominal_item(&fp.ty)? else {
            return None;
        };
        if !self.project.is_standard(m) {
            return None;
        }
        let module = &self.project.modules[m];
        let write = match (module.name.as_str(), module.file.structs[i].name) {
            ("std.python.tempfile", "TempFile") => "fp.r#owner.write(&s)",
            ("std.python.io", "TextStream") => "fp.r#state.write_text(&s)",
            ("std.python.sys", "Output") => {
                "airr_host_std::streams::output(fp.r#descriptor, &s, false)"
            }
            _ => return None,
        };
        let code=format!("{{let (doc,fp,i,sort,ascii)=({}, {}, {}, {}, {});
            airr_host_std::json::render(&doc.r#text,i,sort,ascii).and_then(|s|{write}).map(|_|())}}",
            value.code,fp.code,indent.code,sort.code,ascii.code);
        Some(Operand::Value(Value {
            code,
            ty: step.ty.clone(),
            fallible: args.iter().any(|a| a.fallible),
            local: false,
        }))
    }

    pub(super) fn python_random_method(
        &self,
        f: &Function<'_>,
        step: &Step,
        receiver: Operand<'p, 'a>,
        args: Vec<Operand<'p, 'a>>,
        labels: &[Option<&str>],
    ) -> Option<Operand<'p, 'a>> {
        let mut recv = receiver.value()?;
        recv.code = format!("&mut ({}).r#state", recv.code);
        let mut values = vec![recv];
        let params = f.parameters.get(1..)?;
        if params.len() != args.len() {
            return None;
        }
        for ((operand, param), label) in args.into_iter().zip(params).zip(labels) {
            if label.is_some_and(|s| s != param.name) {
                return None;
            }
            let mut value = operand.length_input()?;
            if param.mutable {
                if !value.local {
                    return None;
                }
                value.code = format!("&mut {}", value.code);
            } else if param.reference {
                value.code = format!("&({})", value.code);
            }
            values.push(value);
        }
        adapter("random", f.name, step, values)
    }

    /// Only owned, cloneable pipelines can be retained across cells.
    pub(super) fn python_cursor_type(&self, stmt: &Statement<'_>, item: &Ty) -> Option<String> {
        let mut nodes = stmt.expression.iter().rev();
        let mut last = nodes.next()?;
        if matches!(last.0, Expr::Propagate) {
            last = nodes.next()?;
        }
        let (Expr::Call { .. }, pos) = last else {
            return None;
        };
        let (site, _) = self.site(*pos)?;
        let Target::Item(target @ Item::Function(m, _)) = site.target.as_ref()? else {
            return None;
        };
        if self.project.is_standard(*m) && self.project.modules[*m].name == "std.python.itertools" {
            return Some(format!(
                "airr_host_std::repl::Iter<{}>",
                self.rust_type(item)?
            ));
        }
        let [left, right] = item.tuple_fields()? else {
            return None;
        };
        let is = |name| {
            self.project
                .std_item(&["python", "builtins", name], *pos)
                .ok()
                == Some(*target)
        };
        let first = if is("enumerate") {
            "airr_host_std::repl::Indices".to_owned()
        } else if is("zip") {
            format!("std::vec::IntoIter<{}>", self.rust_type(left)?)
        } else {
            return None;
        };
        Some(format!(
            "std::iter::Zip<{first}, std::vec::IntoIter<{}>>",
            self.rust_type(right)?
        ))
    }

    pub(super) fn python_builtin(
        &self,
        name: &str,
        step: &Step,
        mut args: std::vec::IntoIter<Operand<'p, 'a>>,
    ) -> Option<Operand<'p, 'a>> {
        let first = args.next()?.length_input()?;
        let mut fallible = first.fallible;
        let code = match name {
            "len" => {
                let op = if first.ty == Ty::String {
                    "chars().count()"
                } else if matches!(first.ty, Ty::Vector(_)) {
                    "len()"
                } else {
                    return None;
                };
                format!("({}.{op} as i64)", first.receiver())
            }
            "sorted" if native_vector(&first.ty) => {
                let reverse = args.next()?.value()?;
                fallible |= reverse.fallible;
                format!(
                    "{{ let (mut xs, reverse) = ({}.to_vec(), {}); if reverse {{ xs.sort_by(|a, b| b.cmp(a)); }} else {{ xs.sort(); }} xs }}",
                    first.receiver(),
                    reverse.code
                )
            }
            "enumerate" | "zip" if native_vector(&first.ty) => {
                let right = args.next()?.value()?;
                let left = format!("{}.to_vec().into_iter()", first.receiver());
                let (code, fields) = if name == "enumerate" {
                    (
                        format!(
                            "{{ let (xs, start) = ({left}, {}); airr_host_std::repl::Indices(start).zip(xs) }}",
                            right.code
                        ),
                        vec![Ty::I64, first.ty.vector_element()?],
                    )
                } else {
                    (
                        format!("{left}.zip({}.to_vec())", right.receiver()),
                        vec![first.ty.vector_element()?, right.ty.vector_element()?],
                    )
                };
                return Some(Operand::Cursor(Cursor {
                    code,
                    item: Ty::Struct(crate::value::RecordType::tuple(fields)),
                    create_fallible: fallible || right.fallible,
                    item_fallible: false,
                    borrowed_text: false,
                    lending: false,
                    loans: Vec::new(),
                    whole_slice: None,
                }));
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
}

impl<'p, 'a> Emitter<'p, 'a> {
    pub(super) fn python_collection_method(
        &self,
        f: &Function<'_>,
        step: &Step,
        receiver: Operand<'p, 'a>,
        args: Vec<Operand<'p, 'a>>,
    ) -> Option<Operand<'p, 'a>> {
        let v = receiver.value()?;
        let Ty::Struct(s) = &v.ty else { return None };
        let ty = self.rust_type(s.0.arguments.first()?)?;
        let state = format!("({}).r#state", v.code);
        let mut fallible = v.fallible;
        let mut args = args.into_iter();
        let mut arg = || {
            let value = args.next()?.value()?;
            fallible |= value.fallible;
            Some(value.code)
        };
        let code = match f.name {
            "total" => format!("{state}.total()"),
            "most_common" => format!("{state}.most_common::<{ty}>({})", arg()?),
            "update" => format!("{state}.update(&({}))", arg()?),
            "pop" | "popleft" => format!("{state}.pop::<{ty}>({})", f.name == "popleft"),
            "append" | "appendleft" => format!(
                "{state}.push(({}).clone(),{})",
                arg()?,
                f.name == "appendleft"
            ),
            _ => return None,
        };
        Some(Operand::Value(Value {
            code,
            ty: step.ty.clone(),
            fallible,
            local: false,
        }))
    }

    pub(super) fn python_itertools(
        &self,
        name: &str,
        mut args: std::vec::IntoIter<Operand<'p, 'a>>,
        scope: &Scope,
    ) -> Option<Operand<'p, 'a>> {
        let source = |operand: Operand<'p, 'a>| match operand {
            Operand::Cursor(c) | Operand::CursorPlace(c)
                if !c.item_fallible && c.loans.is_empty() =>
            {
                let code = if scope.contains_key(&c.code) {
                    format!("{}.clone()", c.code)
                } else {
                    c.code
                };
                Some((code, c.item, c.create_fallible))
            }
            Operand::Value(v)
                if self.project.nominal_item(&v.ty).is_some_and(|item| {
                    matches!(item, Item::Struct(m,i) if self.project.is_standard(m)
                        && self.project.modules[m].name=="std.python.builtins"
                        && self.project.modules[m].file.structs[i].name=="RangeIter")
                }) =>
            {
                Some((
                    format!(
                        "{{let r=&({}); airr_host_std::repl::range(r.current,r.stop,r.step)}}",
                        v.code
                    ),
                    Ty::I64,
                    v.fallible,
                ))
            }
            v => {
                let v = v.length_input()?;
                Some((
                    format!("({}).to_vec().into_iter()", v.code),
                    v.ty.vector_element()?,
                    v.fallible,
                ))
            }
        };
        let first = args.next()?;
        let iter = "airr_host_std::repl::Iter";
        let (code, item, create_fallible) = match name {
            "count" | "repeat" => {
                let x = first.value()?;
                let n = args.next()?.value()?;
                let code = if name == "count" {
                    format!(
                        "{{ let (a,d)=({},{}); std::iter::successors(Some(a),move |x|Some(x.wrapping_add(d))) }}",
                        x.code, n.code
                    )
                } else {
                    format!(
                        "{{let (x,n)=(({}).clone(),{}); std::iter::repeat(x).take(if n == -1 {{usize::MAX}} else {{n.max(0) as usize}}) }}",
                        x.code, n.code
                    )
                };
                (
                    format!("{iter}::new({code})"),
                    x.ty,
                    x.fallible || n.fallible,
                )
            }
            "takewhile" | "dropwhile" => {
                let (it, t, fail) = source(args.next()?)?;
                let (param, body) =
                    self.callback_with_item(first, std::slice::from_ref(&t), scope, false)?;
                if body.fallible {
                    return None;
                }
                let op = if name == "takewhile" {
                    "take_while"
                } else {
                    "skip_while"
                };
                (
                    format!(
                        "{iter}::new(({it}).{op}(move |__x| {{ let {param}=(*__x).clone(); {} }}))",
                        body.code
                    ),
                    t,
                    fail,
                )
            }
            _ => {
                let (it, t, mut fail) = source(first)?;
                let input = format!("{iter}::new({it})");
                match name {
                    "chain" => {
                        let (right, _, other) = source(args.next()?)?;
                        (
                            format!("{iter}::new({input}.chain({right}))"),
                            t,
                            fail || other,
                        )
                    }
                    "pairwise" => (
                        format!("{input}.pairwise()"),
                        Ty::Struct(crate::value::RecordType::tuple(vec![t.clone(), t])),
                        fail,
                    ),
                    "batched" | "islice" => {
                        let out = if name == "batched" {
                            Ty::vector_of(&t)?
                        } else {
                            t
                        };
                        let mut params = Vec::new();
                        for a in args {
                            let v = a.value()?;
                            fail |= v.fallible;
                            params.push(v.code);
                        }
                        (format!("{input}.{name}({})", params.join(", ")), out, fail)
                    }
                    _ => return None,
                }
            }
        };
        let it = Cursor {
            code,
            item,
            create_fallible,
            item_fallible: false,
            whole_slice: None,
            borrowed_text: false,
            lending: false,
            loans: Vec::new(),
        };
        Some(if matches!(name, "islice" | "batched") {
            Operand::PendingCursor(it)
        } else {
            Operand::Cursor(it)
        })
    }
}

impl<'p, 'a> Emitter<'p, 'a> {
    pub(super) fn python_timeit(
        &self,
        name: &str,
        step: &Step,
        mut args: std::vec::IntoIter<Operand<'p, 'a>>,
        scope: &Scope,
    ) -> Option<Operand<'p, 'a>> {
        let (_, body) = self.callback(args.next()?, &[], scope)?;
        let repeat = if name == "repeat" {
            args.next()?.value()?
        } else {
            Value::new("1_i64", Ty::I64)
        };
        let number = args.next()?.value()?;
        let expr = if name == "repeat" {
            "__times"
        } else {
            "__times[0]"
        };
        let code = format!(
            "{{let (__r,__n)=({},{}); let mut __times=Vec::new();
            for _ in 0..__r {{
                let __start=std::time::Instant::now();
                for _ in 0..__n {{ let _=std::hint::black_box({}); }}
                __times.push(__start.elapsed().as_secs_f64());
            }} {expr} }}",
            repeat.code, number.code, body.code
        );
        Some(Operand::Value(Value {
            code,
            ty: step.ty.clone(),
            fallible: repeat.fallible || number.fallible || body.fallible,
            local: false,
        }))
    }
}
