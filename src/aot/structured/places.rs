//! Native projections keep the checked AirR location and the lifetime of the owner.
use super::*;

struct ElementArgument {
    position: usize,
    index: String,
    fields: String,
}

fn local_name(code: &str) -> Option<&str> {
    let indirect = code.strip_prefix("(*").and_then(|s| s.strip_suffix(')'));
    ident(indirect.unwrap_or(code))
}

// Restrict direct borrows to locals and plain fields, with no calls or
// subscripts hidden in the receiver. Generated local names are ASCII.
fn place_owner(code: &str) -> Option<&str> {
    let mut path = code.split('.');
    let owner = local_name(path.next()?)?;
    path.all(|field| {
        field.strip_prefix("r#").unwrap_or(field).bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    }).then_some(owner)
}

fn mentions(code: &str, name: &str) -> bool {
    code.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|word| word == name)
}

// Plain locals can be borrowed together. A computed second operand can
// change the first one, e.g. assert_eq(xs, replace(mut xs)).
pub(super) fn needs_snapshot(first: &Value, second: &Value) -> bool {
    first.local && place_owner(&second.code).is_none()
        && place_owner(&first.code).is_none_or(|name| mentions(&second.code, name))
}

// A Rust &mut argument starts a loan immediately. AirR finishes evaluating
// the arguments before the call accesses their places. Save the values and
// subscripts in source order before borrowing from the same storage.
pub(super) fn call_inputs<'p, 'a>(
    f: &Function<'a>,
    inputs: std::vec::IntoIter<Operand<'p, 'a>>,
    scope: &Scope,
    mut lower: impl FnMut(Operand<'p, 'a>, &crate::parser::Parameter<'a>) -> Option<Value>,
) -> Option<(Vec<Value>, String)> {
    let params = &f.parameters;
    let prepare = inputs.as_slice().iter().zip(params).any(|(arg, param)| {
        param.mutable || (param.reference && matches!(arg, Operand::Element { .. }))
    });
    if !prepare {
        let args = inputs
            .zip(params)
            .map(|(input, p)| lower(input, p))
            .collect::<Option<_>>()?;
        return Some((args, String::new()));
    }
    let mut setup = String::new();
    let mut elements = BTreeMap::<String, Vec<ElementArgument>>::new();
    let mut values = Vec::with_capacity(inputs.len());
    let temp = |prefix: &str, i| {
        let mut name = format!("__airr_{prefix}{i}");
        while scope.contains_key(&name) || name == f.name {
            name.push('_');
        }
        name
    };

    // Keep named slices at the call site so Rust reborrows a mutable slice.
    let saved_place = |input: &Operand| match input {
        Operand::Alias(..) => true,
        Operand::Value(v) => v.local && !v.fallible,
        Operand::BorrowedSlice(v) | Operand::BorrowedStr { value: v, .. } => {
            scope.contains_key(&v.code)
        }
        _ => false,
    };
    // Rust evaluates arguments left to right. A plain borrow can stay inline
    // unless a later expression uses that local. One mutable subscript can
    // use at_mut directly if its index also leaves the owner alone.
    let single = params.iter().filter(|p| p.mutable || p.reference).count() == 1;
    let mut borrowed = Vec::new();
    let stage = inputs.as_slice().iter().zip(params).any(|(input, param)| {
        if param.mutable || param.reference {
            let owner = match input {
                Operand::Value(v) | Operand::BorrowedSlice(v) | Operand::BorrowedStr { value: v, .. }
                    if saved_place(input) => place_owner(&v.code),
                Operand::Element { base, at, .. } if single && param.mutable => {
                    place_owner(&base.code).filter(|name| !mentions(&at.code, name))
                }
                _ => None,
            };
            let Some(name) = owner else { return true };
            borrowed.push(name);
            return false;
        }
        match input {
            Operand::Text(_) => false,
            Operand::Value(v) => borrowed.iter().any(|name| mentions(&v.code, name)),
            _ => true,
        }
    });
    for (i, (input, param)) in inputs.zip(params).enumerate() {
        let borrowed = param.mutable || param.reference;
        let (input, checked_index) =
            if borrowed && let Operand::Element { base, at, location } = input {
                if !stage {
                    values.push(Value {
                        code: format!(
                            "airr_host_std::vector_storage::at_mut(&mut {}, {}, {location})?",
                            base.code, at.code
                        ),
                        ty: base.ty.vector_element()?,
                        local: false,
                        fallible: true,
                    });
                    continue;
                }
                let name = temp("index", i);
                let place = element_place(&mut setup, &name, &base, &at, &location)?;
                (Operand::Alias(place, base.ty.vector_element()?), true)
            } else {
                (input, false)
            };
        if borrowed
            && let Operand::Alias(
                Place::Element {
                    base,
                    index,
                    fields,
                },
                _,
            ) = &input
        {
            elements
                .entry(base.clone())
                .or_default()
                .push(ElementArgument {
                    position: i,
                    index: index.clone(),
                    fields: fields.clone(),
                });
        }
        let defer_borrow = borrowed && saved_place(&input);
        let mut value = lower(input, param)?;
        value.fallible |= checked_index;
        if stage && !defer_borrow {
            let name = temp("arg", i);
            writeln!(setup, "let {name} = {};", value.code).ok()?;
            value.code = name;
        }
        values.push(value);
    }

    for (base, group) in elements {
        let writes = group
            .iter()
            .filter(|arg| params[arg.position].mutable)
            .count();
        if group.len() < 2 || writes == 0 {
            continue;
        }
        // Distinct fields may share an element, and two shared inputs may
        // coincide. In either case the checker only proved disjoint places,
        // so leave the call to the checked emitter.
        if group.len() - writes > 1 || group.iter().any(|arg| arg.fields != group[0].fields) {
            return None;
        }
        let indices = group
            .iter()
            .map(|arg| arg.index.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let names = group
            .iter()
            .map(|arg| temp("arg", arg.position))
            .collect::<Vec<_>>();
        writeln!(
            setup,
            "let [{}] = {base}.get_disjoint_mut([{indices}]).expect(\"checked disjoint indices\");",
            names.join(", ")
        )
        .ok()?;
        for (arg, name) in group.into_iter().zip(names) {
            values[arg.position].code = if arg.fields.is_empty() {
                name
            } else {
                let borrow = if params[arg.position].mutable {
                    "&mut "
                } else {
                    "&"
                };
                format!("{borrow}{name}{}", arg.fields)
            };
        }
    }
    Some((values, setup))
}

fn element_place(
    text: &mut String,
    name: &str,
    base: &Value,
    at: &Value,
    location: &str,
) -> Option<Place> {
    // Evaluate the index before borrowing the vector. The bounds error
    // belongs to the binding even if nobody reads it.
    writeln!(text, "let {name} = {};", at.code).ok()?;
    writeln!(
        text,
        "let {name} = airr_host_std::vector_storage::index(&{}, {name}, {location})?;",
        base.code
    )
    .ok()?;
    Some(Place::Element {
        base: base.receiver(),
        index: name.into(),
        fields: String::new(),
    })
}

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
            Binding::Place { place: Place::Text(code), .. } => code.clone(),
            Binding::Place { place, .. } => format!("({})", place.code()),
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
        } else if !fields.is_empty() || matches!(scope.get(base), Some(Binding::Place {
            place: Place::Fixed(_) | Place::Element { .. }, ..
        })) {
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
            let owner = local_name(&v.code)?;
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
            let owner = local_name(&v.code)?.to_owned();
            let writable = matches!(name, "get_mut" | "first_mut" | "last_mut");
            let (code, fallible) = match name {
                "first" | "first_mut" | "last" | "last_mut" if args.is_empty() => (format!("{owner}.{name}()"), false),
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
        // Keep the original owner across aliases, including dotted fields.
        // The Rust place can have a different spelling, e.g. (*xs)[slot].
        let (first, tail) = statement.expression.split_first()?;
        let root = place_root(&first.0).map(|base| match scope.get(base) {
            Some(Binding::Place { owner, .. }) => owner.clone(),
            _ => base.to_owned(),
        });
        let fields = tail.iter().all(|(node, _)| matches!(node, Expr::Field(_)));
        let (owner, place, ty, fallible) = match operand {
            // A fixed place has no evaluation to repeat. Resolve it at each
            // access and only borrow it when passing a reference to a call.
            Operand::Alias(place, ty) if fields => (root?, place, ty, false),
            Operand::Value(value) if value.local && !value.fallible && fields => {
                (root?, Place::Fixed(value.code), value.ty, false)
            }
            // A local optimized to &str can still be rebound. Read it by
            // name so each use sees its current contents.
            Operand::BorrowedStr { value, stable: true }
                if tail.is_empty() && scope.contains_key(&value.code) =>
            {
                (root?, Place::Text(value.code), Ty::String, false)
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
                let place = element_place(text, name, &base, &at, &location)?;
                (owner, place, ty, true)
            }
            Operand::Slice {
                base,
                range,
                location,
            } => {
                if !can_hold_reference(name, &base.code, scope, rest) {
                    return None;
                }
                let (method, access) = if self.mutable.contains(&pos) {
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
                (owner, Place::Fixed(format!("*{name}")), ty, fallible)
            }
            _ => return None,
        };
        scope.insert(name.into(), Binding::Place { owner, place, ty });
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
