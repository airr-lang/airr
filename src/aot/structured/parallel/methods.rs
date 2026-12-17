use super::*;
use crate::parser::TypeName;

fn values(args: Vec<Operand<'_, '_>>) -> Option<Vec<Value>> {
    args.into_iter().map(Operand::value).collect()
}

impl<'p, 'a> Program<'p, 'a> {
    fn ordinary_closure(
        &mut self,
        f: &'p Closure<'a>,
        items: Vec<Storage>,
        result: bool,
        outer: &Scope,
    ) -> Option<String> {
        if f.writable_captures != 0 || f.parameters.len() != items.len() {
            return None;
        }
        if crate::check::captures(f, &|name| outer.contains_key(name))
            .keys()
            .any(|(path, dotted)| {
                outer.contains_key(if *dotted {
                    path.split("::").next().unwrap()
                } else {
                    path
                })
            })
        {
            return None;
        }
        let mut inner = Scope::new();
        let mut body = f.body.as_slice();
        let mut params = vec![];
        for (p, item) in f.parameters.iter().zip(items) {
            if p.mutable || p.reference {
                return None;
            }
            let (name, rest) = self.pattern(p.name, body, &mut inner, item)?;
            // Destructured bindings and reference iterators can have ownership
            // rules that differ from value parameters. Keep those on the CFG path.
            let mut writes = HashMap::new();
            inventory(rest, &mut HashMap::new(), &mut writes);
            if writes.contains_key(p.name) {
                return None;
            }
            params.push(name);
            body = rest;
        }
        let mut fails = false;
        let body = self.block(body, &mut inner, &mut fails, true)?;
        if fails && !result {
            return None;
        }
        let body = if result { wrap_tail(body) } else { body.text };
        Some(format!("|{}| {{\n{}}}", params.join(", "), indent(&body)))
    }

    pub(super) fn call(
        &mut self,
        name: &str,
        pos: Position,
        args: Vec<Operand<'p, 'a>>,
        access: &[Argument<'_>],
        scope: &mut Scope,
        fail: &mut bool,
    ) -> Option<Value> {
        if let Some(callback) = scope.get(name) {
            if callback.storage != Storage::Callback {
                return None;
            }
            *fail |= self.fallible_callbacks;
            let suffix = if self.fallible_callbacks { "?" } else { "" };
            let args = values(args)?
                .into_iter()
                .map(|v| v.code)
                .collect::<Vec<_>>()
                .join(", ");
            return Some(Value::new(format!("{name}({args}){suffix}")));
        }
        match self.target(pos)? {
            Target::Item(Item::Function(0, i)) => {
                let f = &self.project.modules[0].file.functions[i];
                let may_fail = self.function(f, None)?;
                let (params, _, _) = self.signature(f)?;
                let output = Self::storage(self.calls(f.pos).next()?.1);
                let mut actuals = vec![];
                for ((arg, (_, storage)), a) in args.into_iter().zip(params).zip(access) {
                    if let Operand::Closure(cl) = arg {
                        if storage != Storage::Callback {
                            return None;
                        }
                        actuals.push(self.ordinary_closure(
                            cl,
                            vec![Storage::Value; cl.parameters.len()],
                            self.fallible_callbacks,
                            scope,
                        )?);
                        continue;
                    }
                    let v = arg.value()?;
                    if a.access == Access::Mut && storage != Storage::SliceMut {
                        return None;
                    }
                    if output == Storage::OptionalHandle && storage == Storage::SliceMut {
                        scope.remove(&v.code)?;
                    }
                    actuals.push(match (storage, &v.storage) {
                        (Storage::SliceMut, Storage::Vector) => format!("&mut {}", v.code),
                        (Storage::Slice, Storage::Vector) => format!("&{}", v.code),
                        (Storage::Slice, Storage::Slice | Storage::SliceMut)
                        | (Storage::SliceMut, Storage::SliceMut)
                        | (Storage::Callback, Storage::Callback)
                        | (Storage::Scope, Storage::Scope)
                        | (Storage::Value, Storage::Value) => v.code,
                        _ => return None,
                    });
                }
                *fail |= may_fail;
                Some(Value::with(
                    format!(
                        "{}({}){}",
                        ident(f.name)?,
                        actuals.join(", "),
                        if may_fail { "?" } else { "" }
                    ),
                    output,
                ))
            }
            Target::Item(Item::Struct(0, i)) => {
                self.record(i)?;
                let args = values(args)?
                    .into_iter()
                    .map(|v| v.code)
                    .collect::<Vec<_>>()
                    .join(", ");
                Some(Value::new(format!(
                    "{}({args})",
                    ident(self.project.modules[0].file.structs[i].name)?
                )))
            }
            Target::Item(item)
                if self
                    .project
                    .std_item(&["option", "Option", "Some"], pos)
                    .ok()
                    == Some(item) =>
            {
                let [v]: [Value; 1] = values(args)?.try_into().ok()?;
                if v.storage != Storage::Handle {
                    return None;
                }
                Some(Value::with(
                    format!("Some({})", v.code),
                    Storage::OptionalHandle,
                ))
            }
            Target::Item(item)
                if self.project.std_item(&["env", "args_os"], pos).ok() == Some(item)
                    && args.is_empty() =>
            {
                // This emitter produces standalone Rust. Keep the script's
                // argv[0] convention from std/entry_args.rs without linking a host crate.
                let args = if cfg!(windows) {
                    r#"{ let mut args = std::env::args_os();
                        let first = args.next();
                        std::env::var_os("AIRR_SCRIPT_ARG0").or(first).into_iter().chain(args) }"#
                } else {
                    "std::env::args_os()"
                };
                Some(Value::with(args, Storage::Iterator(Box::new(Storage::Value))))
            }
            Target::Item(item)
                if self.project.std_item(&["iter", "repeat"], pos).ok() == Some(item) =>
            {
                let [v]: [Value; 1] = values(args)?.try_into().ok()?;
                if self
                    .result(pos)?
                    .fields()?
                    .iter()
                    .any(|f| self.plain_type(&f.ty).is_none())
                {
                    return None;
                }
                Some(Value::with(
                    format!("std::iter::repeat({})", v.code),
                    Storage::Iterator(Box::new(Storage::Value)),
                ))
            }
            Target::Builtin(Operator::Thread(ThreadOp::Scope(_))) => {
                self.region(None, pos, args, access, scope, fail)
            }
            Target::Builtin(op) => {
                let [v]: [Value; 1] = values(args)?.try_into().ok()?;
                let code=match op{
                    Operator::Length if matches!(v.storage,Storage::SliceMut|Storage::Vector|Storage::Slice)=>format!("({}.len() as i64)",v.code),
                    Operator::AsF64=>format!("({} as f64)",v.code),
                    Operator::CheckedI64 if self.sites(pos).all(|(f,s)| matches!(&f.steps[s.value].instruction, Instruction::Apply(Operator::CheckedI64,ids) if f.steps[ids[0]].ty==Ty::Usize))=>{
                        *fail=true;
                        let error=self.checks.error(Check::PrecisionLoss, pos);
                        format!("i64::try_from({}).map_err(|_| {error})?",v.code)
                    }
                    _=>return None,
                };
                Some(Value::new(code))
            }
            _ => None,
        }
    }

    fn region(
        &mut self,
        receiver: Option<&str>,
        pos: Position,
        args: Vec<Operand<'p, 'a>>,
        access: &[Argument<'_>],
        scope: &Scope,
        fail: &mut bool,
    ) -> Option<Value> {
        let mut args = args.into_iter();
        let Operand::Closure(f) = args.next()? else {
            return None;
        };
        let spawn = receiver.is_some();
        let mut params = f.parameters.iter();
        let region = if spawn {
            receiver?
        } else {
            ident(params.next()?.name)?
        };
        let mut inner = Scope::new();
        let mut names = vec![];
        let mut inputs = vec![];
        let free = crate::check::captures(f, &|name| scope.contains_key(name));
        let mut writes = HashMap::new();
        inventory(&f.body, &mut HashMap::new(), &mut writes);
        if !spawn {
            inner.insert(region.into(), Value::with(region, Storage::Scope));
        }
        for ((path, dotted), _) in free {
            let name = if dotted {
                path.split("::").next()?
            } else {
                &path
            };
            if let Some(value) = scope.get(name) {
                if spawn
                    || writes.contains_key(name)
                    || !matches!(value.storage, Storage::Callback | Storage::Value)
                {
                    return None;
                }
                inner.insert(name.to_owned(), value.clone());
            }
        }
        if params.len() != args.len() {
            return None;
        }
        for ((p, arg), a) in params.zip(args).zip(&access[1..]) {
            let v = arg.value()?;
            if (!spawn && v.code == region)
                || !scope.contains_key(&v.code)
                || p.mutable != (a.access == Access::Mut)
            {
                return None;
            }
            let n = ident(p.name)?;
            let (storage, rhs) = match (p.mutable, v.storage) {
                (true, Storage::SliceMut) => (Storage::SliceMut, format!("&mut *{}", v.code)),
                (true, Storage::Vector) => (Storage::SliceMut, format!("&mut {}", v.code)),
                (false, Storage::Slice) => (Storage::Slice, v.code),
                (false, s @ (Storage::Value | Storage::Callback)) => (s, v.code),
                _ => return None,
            };
            names.push(n);
            inputs.push(rhs);
            inner.insert(n.into(), Value::with(n, storage));
        }
        let bindings = match names.as_slice() {
            [] => String::new(),
            [n] => format!("let {n} = {};\n", inputs[0]),
            _ => format!("let ({}) = ({});\n", names.join(", "), inputs.join(", ")),
        };
        let mut may_fail = false;
        let body = self.block(&f.body, &mut inner, &mut may_fail, true)?;
        if matches!(body.storage, Storage::Handle | Storage::OptionalHandle)
            || inner
                .values()
                .any(|v| matches!(v.storage, Storage::Handle | Storage::OptionalHandle))
        {
            return None;
        }
        *fail = true;
        let body = wrap_tail(body);
        let code = if spawn {
            let error = self.checks.spawn_error(pos);
            format!(
                "{{\n{}    std::thread::Builder::new().spawn_scoped({region}, move || -> Result<_, airr_checks::Error> {{\n{}    }}).map_err({error})?\n}}",
                indent(&bindings),
                indent(&indent(&body))
            )
        } else {
            format!(
                "std::thread::scope(|{region}| -> Result<_, airr_checks::Error> {{\n{}{}}})?",
                indent(&bindings),
                indent(&body)
            )
        };
        Some(Value::with(
            code,
            if spawn {
                Storage::Handle
            } else {
                Storage::Value
            },
        ))
    }

    pub(super) fn method(
        &mut self,
        name: &str,
        pos: Position,
        recv: Value,
        args: Vec<Operand<'p, 'a>>,
        access: &[Argument<'_>],
        types: &[TypeName],
        scope: &mut Scope,
        fail: &mut bool,
    ) -> Option<Value> {
        let code = &recv.code;
        match (name, &recv.storage) {
            ("spawn", Storage::Scope) => {
                return self.region(Some(code), pos, args, access, scope, fail);
            }
            ("join", Storage::Handle) if args.is_empty() => {
                let error = self.checks.error(Check::WorkerPanicked, pos);
                *fail = true;
                return Some(Value::new(format!("{code}.join().map_err(|_| {error})??")));
            }
            ("iter_mut", Storage::SliceMut) if args.is_empty() => {
                return Some(Value::with(
                    format!("{code}.iter_mut()"),
                    Storage::Iterator(Box::new(Storage::ElementMut)),
                ));
            }
            ("split_at_mut", Storage::SliceMut) => {
                let [at]: [Value; 1] = values(args)?.try_into().ok()?;
                let error = self.checks.error(Check::Slice, pos);
                // End the parent's native borrow at the split. Using the parent
                // again would need a separate borrow-liveness proof.
                scope.remove(code)?;
                *fail = true;
                return Some(Value::with(
                    format!(
                        "{code}.split_at_mut_checked({} as usize).ok_or({error})?",
                        at.code
                    ),
                    Storage::Split,
                ));
            }
            _ => {}
        }
        let target = self.target(pos);
        if name == "parse"
            && matches!(types,[TypeName::Named(t)] if t=="usize")
            && args.is_empty()
            && target
                == self
                    .project
                    .std_item(&["usize", "from_str"], pos)
                    .ok()
                    .map(Target::Item)
        {
            return Some(Value::new(format!("{code}.parse::<usize>()")));
        }
        if name == "sqrt"
            && args.is_empty()
            && self.sites(pos).next().is_some()
            && self.sites(pos).all(|(f, s)| {
                matches!(
                    f.steps[s.value].instruction,
                    Instruction::Apply(Operator::Sqrt, _)
                )
            })
        {
            return Some(Value::new(format!("{code}.sqrt()")));
        }
        let Target::Item(item @ Item::TraitMethod(id, slot)) = target? else {
            return None;
        };
        let tr = self.project.trait_decl(id);
        if tr.methods[slot].function.name != name {
            return None;
        }
        let module = match name {
            "iter" | "chunks" => "slice",
            "map" | "zip" | "fold" | "nth" | "enumerate" | "take" | "collect" => "iter",
            "and_then" | "unwrap_or" => "option",
            "ok" => "result",
            "wrapping_add" | "wrapping_mul" => "num",
            "into_string" => "ffi::os_str",
            "clone" => "clone",
            "into" => "convert",
            _ => return None,
        };
        let mut path = module.split("::").collect::<Vec<_>>();
        path.extend([tr.name, name]);
        if self.project.std_item(&path, pos).ok() != Some(item) {
            return None;
        }
        let mut args = args.into_iter();
        let mut arg = || args.next()?.value().map(|v| v.code);
        let mut storage = Storage::Value;
        let suffix = match name {
            "into" => {
                let out = self.result(pos)?;
                let Item::TraitMethod(tr, slot) = self
                    .project
                    .std_item(&["convert", "From", "from"], pos)
                    .ok()?
                else {
                    return None;
                };
                let mut found = self.project.modules[0]
                    .file
                    .implementations
                    .iter()
                    .filter(|imp| {
                        self.project.trait_id(0, &imp.trait_name, imp.pos).ok() == Some(tr)
                            && self
                                .project
                                .resolve_type(0, &imp.receiver, imp.pos, None)
                                .ok()
                                == Some(out.clone())
                    });
                let imp = found.next()?;
                if found.next().is_some() {
                    return None;
                }
                let source = self
                    .project
                    .resolve_type(0, imp.trait_name.arguments.first()?, imp.pos, None)
                    .ok()?;
                let [index] = self
                    .project
                    .matching(tr, &out, &[Some(source.clone())], pos)
                    .ok()?[..]
                else {
                    return None;
                };
                let (owner, f) = self
                    .project
                    .function(self.project.instance(index).methods[slot]);
                if owner != 0 {
                    return None;
                }
                let name = self.plain_type(&out)?;
                if self.function(
                    f,
                    Some((&format!("From<{}>", self.plain_type(&source)?), &name)),
                )? {
                    return None;
                }
                "into()".into()
            }
            "wrapping_add" | "wrapping_mul" => {
                let op = if name == "wrapping_add" {
                    Operator::WrappingAdd
                } else {
                    Operator::WrappingMul
                };
                if !self.sites(pos).all(|(frame,site)| {
                    let mut id=site.value;
                    while let Instruction::Alias(input)=frame.steps[id].instruction {id=input;}
                    matches!(&frame.steps[id].instruction, Instruction::Apply(actual,_) if *actual==op)
                }) {return None;}
                format!("{name}({})", arg()?)
            }
            "unwrap_or" => format!("unwrap_or({})", arg()?),
            "ok" | "into_string" => format!("{name}()"),
            "clone" if recv.storage == Storage::Vector => {
                storage = Storage::Vector;
                "clone()".into()
            }
            "iter" if matches!(recv.storage, Storage::Slice | Storage::SliceMut) => {
                storage = Storage::Iterator(Box::new(Storage::Value));
                "iter().copied()".into()
            }
            "chunks" if matches!(recv.storage, Storage::Slice | Storage::SliceMut) => {
                let n = arg()?.strip_suffix("i64")?.parse::<usize>().ok()?;
                if n == 0 {
                    return None;
                }
                storage = Storage::Chunks {
                    slice: code.clone(),
                    width: n,
                };
                format!("chunks({n})")
            }
            "enumerate" => {
                let Storage::Iterator(item) = recv.storage else {
                    return None;
                };
                // A slice length fits in i64. Ignore the index or give it the
                // signed type of the AirR enumerate item.
                if *item != Storage::ElementMut {
                    return None;
                }
                storage = Storage::EnumeratedMut;
                "enumerate()".into()
            }
            "nth" => {
                let n = arg()?.strip_suffix("i64")?.parse::<usize>().ok()?;
                format!("nth({n})")
            }
            "take" => {
                let Storage::Iterator(item) = recv.storage else {
                    return None;
                };
                storage = Storage::Iterator(item);
                let n = arg()?;
                // checked_length in Iterator::take rejects negative counts.
                // A checked usize -> i64 conversion has already proved its sign.
                if !n.starts_with("i64::try_from(")
                    && !n
                        .strip_suffix("i64")
                        .is_some_and(|s| s.parse::<usize>().is_ok())
                {
                    return None;
                }
                format!("take({n} as usize)")
            }
            "collect"
                if matches!(recv.storage, Storage::Iterator(_))
                    && matches!(self.result(pos)?, Ty::Vector(_)) =>
            {
                storage = Storage::Vector;
                "collect::<Vec<_>>()".into()
            }
            "zip" => {
                let Storage::Iterator(a) = recv.storage else {
                    return None;
                };
                let b = args.next()?.value()?;
                let Storage::Iterator(b_item) = b.storage else {
                    return None;
                };
                storage = Storage::Iterator(Box::new(Storage::Pair(a, b_item)));
                format!("zip({})", b.code)
            }
            "map" | "and_then" | "fold" => {
                let init = if name == "fold" { Some(arg()?) } else { None };
                let item = match recv.storage {
                    Storage::Iterator(i) => *i,
                    _ if name == "and_then" => Storage::Value,
                    _ => return None,
                };
                let Operand::Closure(f) = args.next()? else {
                    return None;
                };
                let params = if init.is_some() {
                    vec![Storage::Value, item]
                } else {
                    vec![item]
                };
                let closure = self.ordinary_closure(f, params, false, scope)?;
                if name == "map" {
                    storage = Storage::Iterator(Box::new(Storage::Value));
                }
                format!(
                    "{name}({}{closure})",
                    init.map_or(String::new(), |i| format!("{i}, "))
                )
            }
            _ => return None,
        };
        if args.next().is_some() {
            return None;
        }
        Some(Value::with(format!("{code}.{suffix}"), storage))
    }
}
