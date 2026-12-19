//! Native projections keep the checked AirR location and the lifetime of the owner.
use super::*;

// Drop glue for Box<dyn Trait> keeps the borrow live until the box is
// destroyed. Release a local after its last shared call, never after a move.
pub(super) fn object_end(name: &str, rest: &[Statement<'_>]) -> Option<usize> {
    let mut reads = HashMap::new();
    let mut writes = HashMap::new();
    for (i, statement) in rest.iter().enumerate().rev() {
        inventory(std::slice::from_ref(statement), &mut reads, &mut writes);
        if writes.contains_key(name) {
            return None;
        }
        if let Some(&count) = reads.get(name) {
            let shared = statement
                .expression
                .iter()
                .filter(|(node, _)| {
                    matches!(node, Expr::Callee { name: path, dotted: true }
                    if path.strip_suffix("::as_ref") == Some(name))
                })
                .count();
            return (count == shared).then_some(i + 1);
        }
    }
    Some(0)
}

// Holding a Rust loan across statements is valid only if the owner and any
// earlier aliases are unused through the last access to the new reference.
pub(super) fn can_hold_reference(
    name: &str,
    owner: &str,
    scope: &Scope,
    rest: &[Statement<'_>],
) -> bool {
    let mut live = false;
    for s in rest.iter().rev() {
        let mut reads = HashMap::new();
        let mut writes = HashMap::new();
        inventory(std::slice::from_ref(s), &mut reads, &mut writes);
        live |= reads.contains_key(name) || writes.contains_key(name);
        if live && reads.keys().chain(writes.keys()).any(|n| {
            n == owner || matches!(scope.get(owner), Some(Binding::Cursor {cursor, ..}) if cursor.loans.contains(n)) || matches!(scope.get(n),
                Some(Binding::Place {owner: base, ..} | Binding::SlicePlace {owner: base, ..}) if base == owner)
        }) {
            return false;
        }
    }
    true
}

impl<'p, 'a> Emitter<'p, 'a> {
    // The checker has already validated each path against the return contract.
    // Emit the place itself, without loading or cloning the referent.
    pub(super) fn reference_body(
        &self,
        body: &'p [Statement<'a>],
        scope: &mut Scope,
        writable: bool,
        is_static: bool,
    ) -> Option<String> {
        let (last, prefix) = body.split_last()?;
        if last.binding.is_some() {
            return None;
        }
        let (mut text, _, fallible) = self.block(prefix, scope, false, false, false)?;
        if fallible {
            return None;
        }
        let mut nodes = &last.expression[..];
        if matches!(nodes.last(), Some((Expr::Return, _))) {
            nodes = &nodes[..nodes.len() - 1];
        }
        if let Some(((Expr::If { yes, no: Some(no) }, _), condition)) = nodes.split_last() {
            let test = self.expression(condition, scope, true, false)?.value()?;
            if test.fallible {
                return None;
            }
            let yes = self.reference_body(yes, &mut scope.clone(), writable, is_static)?;
            let no = self.reference_body(no, &mut scope.clone(), writable, is_static)?;
            writeln!(
                text,
                "if {} {{\n{}}} else {{\n{}}}",
                test.code,
                indent(&yes),
                indent(&no)
            )
            .ok()?;
            return Some(text);
        }
        if is_static || matches!(nodes.last()?.0, Expr::Await) {
            let value = self.expression(nodes, scope, true, false)?.static_str()?;
            if value.fallible {
                return None;
            }
            writeln!(text, "{}", value.code).ok()?;
            return Some(text);
        }
        if matches!(nodes.last()?.0, Expr::Call { .. } | Expr::Method { .. }) {
            writeln!(text, "{}", self.reference_call(nodes, scope)?).ok()?;
            return Some(text);
        }
        let [(Expr::Name(base), _), fields @ ..] = nodes else {
            return None;
        };
        let base = base.as_str();
        let mut place = match scope.get(base)? {
            Binding::Indirect { .. } | Binding::BorrowedStr | Binding::SlicePlace { .. } => {
                parameter_name(base)?.to_owned()
            }
            Binding::Place { code, .. } => format!("({code})"),
            _ => return None,
        };
        let (fields, projection) =
            if let Some(((Expr::Index { range }, pos), before)) = fields.split_last() {
                let at = before
                    .iter()
                    .position(|(node, _)| matches!(node, Expr::IndexBase(_)))?;
                let indices = &before[at + 1..];
                let index = |nodes| {
                    let value = self.expression(nodes, scope, true, false)?.value()?;
                    if value.fallible {
                        return None;
                    }
                    match value.ty {
                        Ty::I64 => Some(format!("({}) as usize", value.code)),
                        Ty::Usize => Some(value.code),
                        _ => None,
                    }
                };
                let subscript = if *range {
                    // Both endpoints must be single expressions with no effects.
                    if indices.len() != 2 {
                        return None;
                    }
                    format!("{}..{}", index(&indices[..1])?, index(&indices[1..])?)
                } else {
                    index(indices)?
                };
                (&before[..at], Some((subscript, *pos)))
            } else {
                (fields, None)
            };
        for (field, _) in fields {
            let Expr::Field(field) = field else {
                return None;
            };
            write!(place, ".{}", ident(field)?).ok()?;
        }
        if let Some((subscript, pos)) = projection {
            let method = if writable { "get_mut" } else { "get" };
            let location = self.diagnostics.at(
                Diagnostic::new("IndexError", pos, "subscript outside vector"),
                &self.project.modules[self.module].artifact_source,
            );
            write!(place, ".{method}({subscript}).expect({location:?})").ok()?;
        } else if !fields.is_empty() || matches!(scope.get(base), Some(Binding::Place { .. })) {
            let borrow = if writable { "&mut " } else { "&" };
            place = format!("{borrow}{place}");
        }
        writeln!(text, "{place}").ok()?;
        Some(text)
    }

    pub(super) fn borrowing_closure(
        &self,
        name: &str,
        closure: &'p Closure<'a>,
        scope: &mut Scope,
        rest: &[Statement<'_>],
        text: &mut String,
    ) -> Option<()> {
        let (params, captures) = closure
            .parameters
            .split_at(closure.parameters.len() - closure.writable_captures);
        let mut inner = Scope::new();
        let free = crate::check::captures(closure, &|n| scope.contains_key(n));
        let mut written = HashMap::new();
        inventory(&closure.body, &mut HashMap::new(), &mut written);
        for ((path, dotted), _) in free {
            let n = if dotted {
                path.split("::").next()?
            } else {
                &path
            };
            if let Some(binding) = scope.get(n) {
                let Binding::Value(ty) = binding else {
                    return None;
                };
                if !rust_copy(ty) || written.contains_key(n) {
                    return None;
                }
                inner.insert(n.to_owned(), binding.clone());
            }
        }
        // A move closure freezes ordinary captures at definition. Explicit
        // per-call reborrows also allow intervening accesses to the same owner.
        let per_call = !inner.is_empty()
            || captures
                .iter()
                .any(|p| !can_hold_reference(name, p.name, scope, rest));
        let mut args = Vec::new();
        for p in params {
            if p.mutable || p.reference {
                return None;
            }
            let ty = self
                .project
                .resolve_type(self.module, p.ty.as_ref()?, closure.pos, None)
                .ok()?;
            let mutable = if written.contains_key(p.name) {
                "mut "
            } else {
                ""
            };
            args.push(format!(
                "{mutable}{}: {}",
                ident(p.name)?,
                self.rust_type(&ty)?
            ));
            inner.insert(p.name.to_owned(), Binding::Value(ty));
        }
        let mut borrowed_args = Vec::new();
        for p in captures {
            let Binding::Value(ty) = scope.get(p.name)? else {
                return None;
            };
            if per_call {
                args.push(format!("{}: &mut {}", ident(p.name)?, self.rust_type(ty)?));
                borrowed_args.push(ident(p.name)?.to_owned());
                inner.insert(
                    p.name.to_owned(),
                    Binding::Indirect {
                        ty: ty.clone(),
                        mutable: true,
                    },
                );
            } else {
                inner.insert(p.name.to_owned(), Binding::Value(ty.clone()));
            }
        }
        // Keep closure return and propagation state separate from its caller.
        let mut emit = Emitter::new(
            self.project,
            self.checked,
            self.module,
            self.definitions,
            self.diagnostics,
            &closure.body,
        );
        emit.module_types = self.module_types;
        let output = self
            .project
            .resolve_type(self.module, closure.returns.as_ref()?, closure.pos, None)
            .ok()?;
        *emit.error_type.borrow_mut() = result_items(&output).map(|(_, e)| e.clone());
        let (body, ty, fallible) = emit.block(&closure.body, &mut inner, true, true, true)?;
        if fallible
            || ty != output
            || emit
                .propagated
                .borrow()
                .iter()
                .any(|e| result_items(&output).is_none_or(|(_, target)| e != target))
        {
            return None;
        }
        let (mutable, mov) = if per_call {
            ("", "move ")
        } else {
            ("mut ", "")
        };
        writeln!(
            text,
            "let {mutable}{name} = {mov}|{}| -> {} {{\n{}}};",
            args.join(", "),
            self.rust_type(&output)?,
            indent(&body)
        )
        .ok()?;
        scope.insert(
            name.into(),
            Binding::BorrowingClosure {
                arguments: borrowed_args,
                owners: captures.iter().map(|p| p.name.to_owned()).collect(),
                output,
            },
        );
        Some(())
    }

    pub(super) fn storage_method(
        &self,
        name: &str,
        step: &Step,
        receiver: Operand<'p, 'a>,
        args: Vec<Operand<'p, 'a>>,
        labels: &[Option<&str>],
        repeated: bool,
    ) -> Option<Operand<'p, 'a>> {
        if name == "swap" && step.verified_swap() && args.len() == 2 {
            let v = receiver.length_input()?;
            if !matches!(v.ty, Ty::Vector(_)) {
                return None;
            }
            let mut args = args.into_iter();
            let i = args.next()?.value()?;
            let j = args.next()?.value()?;
            return Some(Operand::Value(Value {
                code: format!(
                    "{}.swap(({}) as usize, ({}) as usize)",
                    v.receiver(),
                    i.code,
                    j.code
                ),
                ty: Ty::Null,
                local: false,
                fallible: v.fallible || i.fallible || j.fallible,
            }));
        }
        if name == "windows_mut"
            && matches!(&step.instruction, Instruction::Apply(Operator::Construct(s), _) if s.is_cursor_loan() && s.0.name == "WindowsMut")
        {
            let v = match receiver {
                Operand::Value(v) | Operand::BorrowedSlice(v) => v,
                _ => return None,
            };
            let owner = ident(
                v.code
                    .strip_prefix("(*")
                    .and_then(|n| n.strip_suffix(')'))
                    .unwrap_or(&v.code),
            )?;
            let width = args.into_iter().next()?.value()?;
            return Some(Operand::Cursor(Cursor {
                lending: true,
                borrowed_text: false,
                loans: vec![owner.into()],
                whole_slice: None,
                code: format!(
                    "airr_host_std::vector_storage::WindowsMut::new(&mut {}, {})",
                    v.code, width.code
                ),
                item: v.ty,
                create_fallible: v.fallible || width.fallible,
                item_fallible: false,
            }));
        }
        if matches!(step.instruction, Instruction::Apply(Operator::SliceSlot(_), _)) {
            let v = match receiver {
                Operand::BorrowedSlice(v) | Operand::Value(v) => v,
                _ => return None,
            };
            let owner = ident(v.code.strip_prefix("(*").and_then(|s| s.strip_suffix(')')).unwrap_or(&v.code))?.to_owned();
            let writable = matches!(name, "get_mut" | "first_mut");
            let (code, fallible) = match name {
                "first" | "first_mut" if args.is_empty() => (format!("{owner}.{name}()"), false),
                "get" | "get_mut" if labels == [None] || labels == [Some("index")] => {
                    let i = args.into_iter().next()?.value()?;
                    let at = if i.ty == Ty::Usize { i.code } else { format!("({}) as usize", i.code) };
                    (format!("{owner}.{name}({at})"), i.fallible)
                }
                _ => return None,
            };
            return Some(Operand::SliceLoan { value: Value { code, ty: step.ty.clone(), local: false, fallible: v.fallible || fallible }, owner, writable });
        }
        if matches!(
            step.instruction,
            Instruction::Apply(Operator::MutexLock(_), _)
        ) {
            let v = receiver.value()?;
            return Some(Operand::Value(Value {
                code: format!("{}.lock()", v.receiver()),
                ty: step.ty.clone(),
                fallible: v.fallible,
                local: false,
            }));
        }
        if name == "sqrt" && args.is_empty() && matches!(step.instruction, Instruction::Apply(Operator::Sqrt, _)) {
            let v = receiver.value()?;
            return Some(Operand::Value(Value {
                code: format!("{}.sqrt()", v.receiver()),
                ty: Ty::F64,
                fallible: v.fallible,
                local: false,
            }));
        }
        if name == "unwrap"
            && args.is_empty()
            && let Operand::SliceLoan { value, owner, .. } = receiver
        {
            let item = value.ty.clone();
            let marker = option_item(&item)?;
            let Ty::Struct(marker) = marker else {
                return None;
            };
            let item = marker.0.arguments.first()?;
            if item != &step.ty
                && !(marker.0.name == "MutWindow"
                    && step.ty.vector_element().as_ref() == Some(item))
            {
                return None;
            }
            let error = self.diagnostic(step, "Panic", "called Option::unwrap on None");
            return Some(Operand::Reference {
                owner,
                address: format!("{}.ok_or({error})?", value.receiver()),
                ty: step.ty.clone(),
                fallible: true,
            });
        }
        if name == "unwrap"
            && args.is_empty()
            && matches!(step.instruction, Instruction::Apply(Operator::Unwrap, _))
        {
            let v = receiver.value()?;
            if !self.can_consume(&v, repeated) {
                return None;
            }
            let code = if option_item(&v.ty).is_some() {
                let error = self.diagnostic(step, "Panic", "called Option::unwrap on None");
                format!("{}.ok_or({error})?", v.receiver())
            } else {
                result_items(&v.ty)?;
                let error = self.diagnostic(step, "Panic", "called Result::unwrap on Err");
                format!("{}.map_err(|_| {error})?", v.receiver())
            };
            return Some(Operand::Value(Value {
                code,
                ty: step.ty.clone(),
                fallible: true,
                local: false,
            }));
        }
        let expected = match name {
            "entry" | "remove" | "get" => &["key"][..],
            "insert" => &["key", "value"],
            "or_insert" => &["default"],
            "as_ref" | "as_mut" | "into_inner" => &[],
            _ => return None,
        };
        if labels.len() != expected.len()
            || labels
                .iter()
                .zip(expected)
                .any(|(label, &param)| label.is_some_and(|n| n != param))
        {
            return None;
        }
        let mut args = args.into_iter();
        if let Operand::Entry {
            owner,
            key,
            ty,
            fallible,
        } = receiver
        {
            let item = args.next()?.value()?;
            let mentions = |name: &str| {
                item.code
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|word| word == name)
            };
            if name != "or_insert"
                || item.ty != ty
                || !self.can_consume(&item, repeated)
                || mentions(&owner)
            {
                return None;
            }
            let address = if self.can_consume(&key, repeated) {
                format!("{owner}.entry({}).or_insert({})", key.code, item.code)
            } else if key.ty == Ty::String && key.local && !mentions(&key.code) {
                format!(
                    "airr_host_std::string_entry_or_insert(&mut {owner}, {}.as_str(), {})",
                    key.code, item.code
                )
            } else {
                format!(
                    "{owner}.entry({}.clone()).or_insert({})",
                    key.receiver(),
                    item.code
                )
            };
            return Some(Operand::Reference {
                owner,
                address,
                ty,
                fallible: fallible || item.fallible,
            });
        }
        let v = receiver.value()?;
        if let Ty::Struct(s) = &v.ty
            && (s.is_box() || s.is_mutex_guard())
        {
            if s.object_trait().is_some() && name == "as_ref" {
                return Some(Operand::Object(Value {
                    code: format!("{}.as_ref()", v.receiver()),
                    ty: step.ty.clone(),
                    local: false,
                    fallible: v.fallible,
                }));
            }
            let ty = self
                .project
                .expand_box_key(&s.0.arguments[0], step.pos)
                .ok()?;
            if ty != step.ty {
                return None;
            }
            if name == "into_inner" && self.can_consume(&v, repeated) {
                return Some(Operand::Value(Value {
                    code: format!("(*{})", v.receiver()),
                    ty,
                    fallible: v.fallible,
                    local: false,
                }));
            }
            if !matches!(name, "as_mut" | "as_ref") {
                return None;
            }
            return Some(Operand::Reference {
                address: if s.is_mutex_guard() {
                    format!("(&{}*{})", if name == "as_mut" { "mut " } else { "" }, v.receiver())
                } else {
                    format!("{}.{name}()", v.receiver())
                },
                owner: v.code,
                ty,
                fallible: v.fallible,
            });
        }
        let Ty::Hash(map) = &v.ty else { return None };
        let key = args.next()?.value()?;
        if !v.local || &key.ty != map.key() {
            return None;
        }
        let mut fallible = v.fallible || key.fallible;
        if name == "entry" {
            return Some(Operand::Entry {
                owner: v.code,
                key,
                ty: map.value()?.clone(),
                fallible,
            });
        }
        let key = if matches!(name, "remove" | "get") {
            format!("&{}", key.code)
        } else if self.can_consume(&key, repeated) {
            key.code
        } else {
            format!("{}.clone()", key.receiver())
        };
        let code = match name {
            "insert" => {
                let item = args.next()?.value()?;
                if !self.can_consume(&item, repeated) || map.value()? != &item.ty {
                    return None;
                }
                fallible |= item.fallible;
                format!("{}.insert({key}, {})", v.code, item.code)
            }
            "get" if map.value() == Some(&Ty::String) => {
                format!("{}.get({key}).map(String::as_str)", v.code)
            }
            "get" | "remove" => format!("{}.{name}({key})", v.code),
            _ => return None,
        };
        Some(Operand::Value(Value {
            code,
            ty: step.ty.clone(),
            local: false,
            fallible,
        }))
    }

    pub(super) fn bind_place(
        &self,
        statement: &Statement<'_>,
        operand: Operand<'p, 'a>,
        scope: &mut Scope,
        rest: &[Statement<'_>],
        text: &mut String,
    ) -> Option<bool> {
        let (name, pos) = statement.binding?;
        let name = ident(name)?;
        if scope.contains_key(name) {
            return None;
        }
        let writable = self.mutable.contains(&pos);
        // Keep the AirR root separate from its Rust spelling (e.g. (*xs)).
        // An alias of an alias still competes with the same original owner.
        let root = match statement.expression.first() {
            Some((Expr::Name(base), _)) => match scope.get(base) {
                Some(Binding::Place { owner, .. }) => Some(owner.clone()),
                _ => Some(base.clone()),
            },
            _ => None,
        };
        let (owner, code, ty, fallible) = match operand {
            Operand::Value(value)
                if value.local
                    && rust_copy(&value.ty)
                    && !value.fallible
                    && matches!(&statement.expression[..], [(Expr::Name(_), _), fields @ ..]
                        if fields.iter().all(|(node, _)| matches!(node, Expr::Field(_)))) =>
            {
                let owner = root?;
                let exclusive = can_hold_reference(name, &owner, scope, rest);
                // Only two writes are recorded for a single writable alias:
                // the declaration and the alias's propagated write. Redirect
                // remaining reads through that loan if no other alias exists.
                let sole_writer = writable && !exclusive && value.code == owner
                    && self.writes.get(&owner) == Some(&2)
                    && !rest.iter().any(|s| s.reference)
                    && !scope.values().any(|b| matches!(b, Binding::Place {owner: base, ..} if base == &owner));
                let code = if value.code == owner && (exclusive || sole_writer) {
                    let access = if writable { "&mut " } else { "&" };
                    writeln!(text, "let {name} = {access}{owner};").ok()?;
                    if sole_writer {
                        scope.insert(owner.clone(), Binding::Place {
                            owner: owner.clone(), code: format!("*{name}"), ty: value.ty.clone(),
                        });
                    }
                    format!("*{name}")
                } else {
                    // A fixed field or local has no evaluation to repeat.
                    // Only the eventual call needs an actual Rust borrow.
                    value.code
                };
                (owner, code, value.ty, false)
            }
            Operand::BorrowedStr {
                value,
                stable: true,
            } => {
                writeln!(text, "let {name}: &str = {};", value.code).ok()?;
                scope.insert(name.into(), Binding::BorrowedStr);
                return Some(value.fallible);
            }
            Operand::Element { base, at, location } => {
                let ty = base.ty.vector_element()?;
                let owner = root.unwrap_or_else(|| base.code.clone());
                let code = if writable && can_hold_reference(name, &owner, scope, rest) {
                    writeln!(text, "let {name} = {};\nlet {name} = airr_host_std::vector_storage::at_mut(&mut {}, {name}, {location})?;", at.code, base.code).ok()?;
                    format!("*{name}")
                } else {
                    // Sequential aliases can still use the same checked index.
                    writeln!(
                        text,
                        "let {name} = {};\nlet {name} = airr_host_std::vector_storage::index(&{}, {name}, {location})?;",
                        at.code, base.code
                    )
                    .ok()?;
                    format!("{}[{name}]", base.code)
                };
                (owner, code, ty, true)
            }
            Operand::Slice {
                base,
                range,
                location,
            } => {
                if !can_hold_reference(name, &base.code, scope, rest) {
                    return None;
                }
                let (method, access) = if writable {
                    ("slice_mut", "&mut ")
                } else {
                    ("slice", "&")
                };
                writeln!(text, "let {name} = {range};\nlet {name} = airr_host_std::vector_storage::{method}({access}{}, {name}, {location})?;", base.code).ok()?;
                scope.insert(
                    name.into(),
                    Binding::SlicePlace {
                        owner: base.code,
                        ty: base.ty,
                    },
                );
                return Some(true);
            }
            Operand::Reference {
                owner,
                address,
                ty,
                fallible,
            } => {
                if !scope.contains_key(&owner) || !can_hold_reference(name, &owner, scope, rest) {
                    return None;
                }
                writeln!(text, "let {name} = {address};").ok()?;
                if matches!(ty, Ty::Vector(_)) && matches!(scope.get(&owner), Some(Binding::Cursor { .. })) {
                    scope.insert(name.into(), Binding::SlicePlace { owner, ty });
                    return Some(fallible);
                }
                (owner, format!("*{name}"), ty, fallible)
            }
            _ => return None,
        };
        scope.insert(name.into(), Binding::Place { owner, code, ty });
        Some(fallible)
    }

    /// Keep a scalar read from a snapshot when its index is already available.
    /// The slice check runs here. A failed index or arithmetic check is delivered
    /// at the original read, after any intervening writes or diagnostics.
    pub(super) fn bind_slice(
        &self,
        name: &str,
        base: Value,
        range: String,
        location: String,
        scope: &mut Scope,
        rest: &'p [Statement<'a>],
        text: &mut String,
        repeated: bool,
    ) -> Option<()> {
        if scope.contains_key(name) || self.reads.get(name) != Some(&1) {
            return None;
        }
        let (nodes, site) = rest.iter().find_map(|s| {
            let i = s
                .expression
                .iter()
                .position(|(e, _)| matches!(e, Expr::Name(n) if n == name))?;
            let [(Expr::IndexBase(1), _), tail @ ..] = &s.expression[i + 1..] else {
                return None;
            };
            let end = tail
                .iter()
                .position(|(e, _)| matches!(e, Expr::Index { range: false }))?;
            Some((&tail[..end], tail[end].1))
        })?;
        for (expr, _) in nodes {
            match expr {
                Expr::Number { .. } | Expr::Unary(_) | Expr::Binary(_) => {}
                Expr::Name(n)
                    if matches!(scope.get(n), Some(Binding::Value(Ty::I64)))
                        && self.writes.get(n).copied().unwrap_or(0)
                            <= usize::from(
                                self.iteration_locals.borrow().contains(n)
                                    || !self.parameters.borrow().contains(n),
                            ) => {}
                _ => return None,
            }
        }
        let at = self.expression(nodes, scope, true, repeated)?.value()?;
        if at.ty != Ty::I64 {
            return None;
        }
        let (_, step) = self.site(site)?;
        let at_loc = self.bounds_location(step);
        let mut saved = format!("__airr_{name}_item");
        while self.reads.contains_key(&saved)
            || self.writes.contains_key(&saved)
            || scope.contains_key(&saved)
        {
            saved.push('_');
        }
        writeln!(
            text,
            "let {name} = airr_host_std::vector_storage::slice(&{}, {range}, {location})?;",
            base.code
        )
        .ok()?;
        writeln!(text, "let {saved} = (|| -> Result<_, {RUNTIME_ERROR}> {{ airr_host_std::vector_storage::at({name}, {}, {at_loc}) }})();", at.code).ok()?;
        scope.insert(name.into(), Binding::Snapshot { read: site, saved });
        Some(())
    }
}
