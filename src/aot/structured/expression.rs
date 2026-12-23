//! Lower the checked expression stack while retaining the source control flow.
use super::*;

/// Place omitted literals in the same slots as the checker. A named argument
/// may cross a literal, but expressions with effects must keep their order.
fn call_arguments<'p, 'a>(
    f: &'p Function<'a>,
    implicit_self: bool,
    nodes: &[(Expr<'a>, Position)],
    args: &mut Vec<Operand<'p, 'a>>,
    labels: &mut Vec<Option<&'a str>>,
) -> Option<()> {
    use crate::parser::{Argument, DefaultArgument};
    let parameters = f.parameters.get(usize::from(implicit_self)..)?;
    let defaults = f.omitted_defaults(labels.iter().copied(), implicit_self);
    for &(at, name, default) in &defaults {
        let arg = match default {
            DefaultArgument::VectorLength { .. } => return None,
            DefaultArgument::Integer(n) => Operand::Value(Value::new(format!("{n}_i64"), Ty::I64)),
            DefaultArgument::Float(n) => Operand::Value(Value::new(format!("{n:?}_f64"), Ty::F64)),
            DefaultArgument::Bool(b) => Operand::Value(Value::new(b.to_string(), Ty::Bool)),
            DefaultArgument::Text(s) => Operand::Text(s),
            DefaultArgument::EmptyVector(item) => Operand::Value(Value::new(
                format!("Vec::<{item:?}>::new()"), Ty::Vector(item.clone()),
            )),
        };
        labels.insert(at, Some(name));
        args.insert(at, arg);
    }
    if labels
        .iter()
        .zip(parameters)
        .all(|(label, p)| label.is_none_or(|n| n == p.name))
        || parameters.iter().any(|p| p.mutable)
    {
        return Some(());
    }
    let mut end = nodes.len();
    let mut literal = vec![false; labels.len() - defaults.len()];
    for flag in literal.iter_mut().rev() {
        let (Expr::ArgumentValue(len), _) = nodes.get(end.checked_sub(1)?)? else {
            return None;
        };
        let start = end.checked_sub(len + 1)?;
        *flag = match &nodes[start..end - 1] {
            [(Expr::Number { .. } | Expr::Text(_), _)] => true,
            [(Expr::Name(name), _)] => matches!(name.as_str(), "true" | "false"),
            _ => false,
        };
        end = start;
    }
    for (at, ..) in defaults {
        literal.insert(at, true);
    }
    let params = parameters.iter().map(|p| p.name).collect::<Vec<_>>();
    let arguments = labels
        .iter()
        .map(|&label| Argument {
            label,
            access: Access::Read,
        })
        .collect::<Vec<_>>();
    let order = crate::check::bind_arguments(
        f.name,
        &params,
        &arguments,
        &(0..args.len()).collect::<Vec<_>>(),
        f.pos,
    )
    .ok()?;
    if order.iter().copied().filter(|&i| !literal[i]).is_sorted() {
        let mut values = args.drain(..).map(Some).collect::<Vec<_>>();
        for i in order {
            args.push(values[i].take()?);
        }
        labels.fill(None);
    }
    Some(())
}

impl<'p, 'a> Emitter<'p, 'a> {
    // A verified, unit-stride traversal. The first read makes a negative
    // starting index impossible on entry to the body. Keep the final update
    // since both the body and the continuation may observe the counter.
    fn slice_walk(
        &self,
        at: Position,
        condition: &[(Expr<'_>, Position)],
        body: &[Statement<'_>],
        scope: &Scope,
    ) -> Option<(String, Position, String)> {
        if self.module_types.is_none()
            || !self.project.cfg.release()
            || self.project.cfg.rewrite_mode != crate::cfg::RewriteMode::Search
        {
            return None;
        }
        let [
            (Expr::Name(i), _),
            (Expr::Name(n), _),
            (Expr::Binary(Operator::Lt), _),
        ] = condition
        else {
            return None;
        };
        let caller = self.caller.get()?;
        let f = self.project.modules[self.module]
            .file
            .functions
            .iter()
            .find(|f| f.pos == caller)?;
        let Binding::Place { owner, .. } = scope.get(n)? else {
            return None;
        };
        let slice = parameter_name(owner)?;
        if !f.contract.loops.contains_key(&at)
            || f.contract.implicit != Some((n.as_str(), owner.as_str()))
            || !matches!(
                scope.get(owner)?,
                Binding::SlicePlace {
                    ty: Ty::Vector(Element::I64),
                    ..
                }
            )
            || !matches!(scope.get(i)?, Binding::Value(Ty::I64))
        {
            return None;
        }
        let [first, middle @ .., last] = body else {
            return None;
        };
        let [
            (Expr::Name(xs), _),
            (Expr::IndexBase(_), _),
            (Expr::Name(index), _),
            (Expr::Index { range: false }, read),
        ] = first.expression.as_slice()
        else {
            return None;
        };
        let [
            (Expr::Name(counter), _),
            (
                Expr::Number {
                    digits,
                    negative: false,
                },
                _,
            ),
            (Expr::Binary(Operator::Add), inc),
        ] = last.expression.as_slice()
        else {
            return None;
        };
        let step = self.site(*read)?.1;
        let plus = self.site(*inc)?.1;
        if xs != owner
            || index != i
            || counter != i
            || *digits != "1"
            || step.ty != Ty::I64
            || !step.refined_index()
            || plus.ty != Ty::I64
            || !plus.proven_safe
            || plus.overflow_guard.is_some()
            || last.binding_kind != BindingKind::Update
            || last.binding?.0 != i
            || last.reference
            || !last.destination.is_empty()
            || last.pattern.is_some()
        {
            return None;
        }
        // Only scalar updates and local bindings. No hidden effects, early
        // exits, writes to the slice, or other changes to the loop index.
        let item = format!("__airr_item_{}_{}", read.line, read.column);
        if scope.contains_key(&item) {
            return None;
        }
        for statement in &body[..body.len() - 1] {
            let name = statement.binding?.0;
            if name == i
                || name == n
                || name == xs
                || name == item
                || statement.reference
                || !statement.destination.is_empty()
                || statement.pattern.is_some()
            {
                return None;
            }
        }
        if !middle.iter().all(|s| {
            s.expression.iter().all(|(e, _)| match e {
                Expr::Name(name) => name != &item,
                Expr::Number { .. } | Expr::Binary(_) => true,
                _ => false,
            })
        }) {
            return None;
        }
        let i = ident(i)?;
        Some((
            format!("for &{item} in {slice}.iter().skip({i} as usize)"),
            *read,
            item,
        ))
    }

    // Both inline and named constants have already been rebuilt as checked
    // constructors. Preserve the native enum names and allocate each box here.
    fn owned_constant(&self, pos: Position) -> Option<Value> {
        use crate::value::HashOp;
        let (frame, site) = self.site_in_frame(pos)?;
        let mut pending = vec![(site.value, None)];
        let mut values = Vec::new();
        while let Some((id, count)) = pending.pop() {
            let step = &frame.steps[id];
            let (op, args) = match &step.instruction {
                Instruction::Literal(v) => {
                    values.push(crate::aot::host::scalar_constant(v)?);
                    continue;
                }
                Instruction::Apply(op, args) => (op, args),
                _ => return None,
            };
            let Some(count) = count else {
                if matches!(op, Operator::Hash(_)) {
                    // Flatten the checked inserts into a single array. Even a
                    // large map then needs only one Rust constructor call.
                    let mut head = id;
                    let mut entries = Vec::new();
                    while let Instruction::Apply(Operator::Hash(HashOp::Put), args) =
                        &frame.steps[head].instruction
                    {
                        let [previous, key, value] = args.as_slice() else {
                            return None;
                        };
                        entries.extend([(*value, None), (*key, None)]);
                        head = *previous;
                    }
                    if !matches!(
                        frame.steps[head].instruction,
                        Instruction::Apply(Operator::Hash(HashOp::New(_)), _)
                    ) {
                        return None;
                    }
                    pending.push((id, Some(entries.len())));
                    pending.extend(entries);
                } else {
                    pending.push((id, Some(args.len())));
                    pending.extend(args.iter().rev().map(|&i| (i, None)));
                }
                continue;
            };
            let fields = values.split_off(values.len().checked_sub(count)?);
            let code = match op {
                Operator::Hash(_) if fields.is_empty() => {
                    format!("<{}>::new()", self.rust_type(&step.ty)?)
                }
                Operator::Hash(_) => {
                    let ty = self.rust_type(&step.ty)?;
                    let entries = fields
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .map(|[k, v]| format!("({k}, {v})"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("<{ty}>::from([{entries}])")
                }
                Operator::BoxNew(_) => format!("Box::new({})", fields.first()?),
                Operator::Variant(e, tag) => {
                    let ty = self.rust_type(&step.ty)?;
                    let name = variant_name(&e.0.variants.get(*tag)?.name)?;
                    let path = if self.project.is_std_list(e) {
                        let variant = if fields.is_empty() { "Nil" } else { "Cons" };
                        format!("<{ty}>::{variant}")
                    } else if option_item(&step.ty).is_some() || result_items(&step.ty).is_some() {
                        format!("<{ty}>::{name}")
                    } else {
                        format!("{ty}::{name}")
                    };
                    if fields.is_empty() {
                        path
                    } else {
                        format!("{path}({})", fields.join(", "))
                    }
                }
                Operator::Construct(s) if s.is_array() => format!("[{}]", fields.join(", ")),
                Operator::Construct(s) if s.is_tuple() => format!("({},)", fields.join(", ")),
                Operator::Construct(s) => {
                    let Item::Struct(m, i) = self.project.nominal_item(&step.ty)? else {
                        return None;
                    };
                    let decl = &self.project.modules[m].file.structs[i];
                    self.rust_type(&step.ty)?;
                    let name = ident(decl.name)?;
                    if decl.positional {
                        format!("{name}({})", fields.join(", "))
                    } else {
                        let members =
                            s.0.fields
                                .iter()
                                .zip(fields)
                                .map(|(f, value)| format!("r#{}: {value}", f.name))
                                .collect::<Vec<_>>()
                                .join(", ");
                        format!("({name} {{ {members} }})")
                    }
                }
                _ => return None,
            };
            values.push(code);
        }
        Some(Value::new(
            values.pop()?,
            frame.steps[site.value].ty.clone(),
        ))
    }

    fn prepare_arguments(
        &self,
        site: &SourceSite,
        nodes: &[(Expr<'a>, Position)],
        arguments: &[crate::parser::Argument<'a>],
        args: &mut Vec<Operand<'p, 'a>>,
    ) -> Option<Vec<Option<&'a str>>> {
        let mut labels: Vec<_> = arguments.iter().map(|a| a.label).collect();
        let writes = arguments.iter().any(|a| a.access != Access::Read);
        match site.target {
            Some(Target::Item(Item::Function(m, i))) => {
                if writes && !(self.module_types.is_some() && (m == self.module
                    || self.project.is_standard(m) && matches!(self.project.modules[m].name.as_str(), "std.python.bisect" | "std.python.heapq"))) {
                    return None;
                }
                let f = &self.project.modules[m].file.functions[i];
                call_arguments(f, false, nodes, args, &mut labels)?;
            }
            Some(Target::Item(Item::Inherent(id))) if self.project.record_dependency_sites => {
                let (_, f) = self.project.function(id);
                call_arguments(f, true, nodes, args, &mut labels)?;
            }
            _ if writes => return None,
            _ => {}
        }
        Some(labels)
    }

    fn field_value(
        &self,
        owner: Value,
        field: &str,
        pos: Position,
        scope: &Scope,
    ) -> Option<Value> {
        let Ty::Struct(record) = &owner.ty else {
            return None;
        };
        let key = if record.is_tuple() || field.bytes().all(|c| c.is_ascii_digit()) {
            field.to_string()
        } else {
            format!("r#{field}")
        };
        let mut code = format!("{}.{key}", owner.receiver());
        let ty = if record.is_borrow() {
            let (_, checked) = self.site(pos)?;
            if !matches!(&checked.instruction, Instruction::Apply(Operator::Field(name), _) if name == field)
            {
                return None;
            }
            checked.ty.clone()
        } else {
            let (index, member) = record
                .0
                .fields
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == field)?;
            if matches!(scope.get(&owner.code), Some(Binding::SharedFields(_)))
                && shared_view(&member.ty)
            {
                code = format!("__airr_{}_{index}", owner.code);
            }
            member.ty.clone()
        };
        Some(Value {
            code,
            ty,
            local: true,
            fallible: owner.fallible,
        })
    }

    // A chain of literal comparisons on the same immutable &str can use
    // Rust's string patterns. Keep mixed operands and effectful calls in order.
    fn string_alternatives(
        &self,
        nodes: &[(Expr<'_>, Position)],
        scope: &Scope,
    ) -> Option<(usize, String)> {
        fn equality<'a>(nodes: &'a [(Expr<'_>, Position)]) -> Option<(&'a str, &'a str)> {
            let [
                (Expr::Name(name), _),
                (Expr::Text(text), _),
                (Expr::Binary(Operator::Eq), _),
            ] = nodes
            else {
                return None;
            };
            Some((name, text))
        }

        let (first, rest) = nodes.split_at_checked(3)?;
        if rest.is_empty() {
            return None;
        }
        let (name, literal) = equality(first)?;
        if !matches!(scope.get(name), Some(Binding::BorrowedStr)) {
            return None;
        }
        let mut consumed = first.len();
        let mut literals = std::collections::BTreeSet::from([literal]);
        for (expr, _) in rest {
            let Expr::Logical {
                op: crate::parser::LogicalOp::Or,
                rhs,
            } = expr
            else {
                break;
            };
            let Some((other, literal)) = equality(&rhs.expression) else {
                break;
            };
            if other != name {
                break;
            }
            literals.insert(literal);
            consumed += 1;
        }
        if consumed == first.len() {
            return None;
        }
        let patterns = literals
            .into_iter()
            .map(|s| format!("{s:?}"))
            .collect::<Vec<_>>()
            .join(" | ");
        Some((
            consumed,
            format!("::core::matches!({}, {patterns})", ident(name)?),
        ))
    }

    fn branch_body(
        &self,
        body: &'p [Statement<'a>],
        scope: &mut Scope,
        needed: bool,
        repeated: bool,
        static_text: bool,
    ) -> Option<(String, Ty, bool)> {
        if !static_text || exits(body) {
            return self.block(body, scope, needed, repeated, false);
        }
        let (last, prefix) = body.split_last()?;
        if last.binding.is_some() {
            return None;
        }
        let (mut text, _, fallible) = self.block(prefix, scope, false, repeated, false)?;
        let tail = self.expression(&last.expression, scope, true, repeated)?.static_str()?;
        writeln!(text, "{}", tail.code).ok()?;
        Some((text, Ty::String, fallible || tail.fallible))
    }

    fn proof_record(&self, ty: &Ty, code: String) -> Option<String> {
        let field = self.project.proof_record(ty)?.index;
        let name = self.rust_type(ty)?;
        Some(format!("({name} {{ r#{field}: {code} }})"))
    }

    // Both operations must already be total on this path. A checked_add
    // that can return Err is observable even if its value is discarded.
    #[cfg(feature = "compiler")]
    pub(super) fn cancels_increment(&self, add: Position, sub: Position) -> bool {
        if !self.project.cfg.release()
            || self.project.cfg.vc == crate::cfg::VcMode::Z3Only
            || self.project.contracts.borrow().uses_trusted_solver()
        {
            return false;
        }
        let (Some((frame, sum)), Some((other, difference))) =
            (self.site_in_frame(add), self.site_in_frame(sub))
        else {
            return false;
        };
        if !std::ptr::eq(frame, other) {
            return false;
        }
        let operand = |site: &SourceSite, expected: Operator| {
            let step = &frame.steps[site.value];
            if step.ty == Ty::I64 && step.proven_safe && step.overflow_guard.is_none()
                && let Instruction::Apply(op, args) = &step.instruction
                && *op == expected
                && let [lhs, rhs] = args[..]
                && matches!(frame.steps[rhs].instruction, Instruction::Literal(crate::value::Value::I64(1)))
            {
                Some(lhs)
            } else {
                None
            }
        };
        operand(sum, Operator::Add).is_some()
            && operand(difference, Operator::Sub) == Some(sum.value)
    }

    pub(super) fn expression(
        &self,
        nodes: &'p [(Expr<'a>, Position)],
        scope: &Scope,
        needed: bool,
        repeated: bool,
    ) -> Option<Operand<'p, 'a>> {
        let outer = self.site_before();
        let mut stack = Vec::<Operand>::new();
        let mut start = 0;
        if let Some((consumed, code)) = self.string_alternatives(nodes, scope) {
            stack.push(Operand::Value(Value::new(code, Ty::Bool)));
            start = consumed;
        }
        let mut consumed = start;
        for (i, (node, pos)) in nodes.iter().enumerate().skip(start) {
            if i < consumed {
                continue;
            }
            self.mark(*pos);
            let static_text = (needed || i + 1 < nodes.len())
                && matches!(node, Expr::If { .. } | Expr::Match(_))
                && self.site(*pos).is_some_and(|(_, step)| step.static_text);
            if i + 1 < nodes.len()
                && !static_text
                && matches!(node, Expr::If { .. } | Expr::For { .. } | Expr::While { .. })
            {
                return None;
            }
            let value = match node {
                // Specializations may choose different bodies at the same
                // source site. Emit their already selected instructions.
                Expr::ConstSelect { .. } | Expr::ConstFor { .. } | Expr::Array { .. } => {
                    return None;
                }
                Expr::Await => {
                    let future = stack.pop()?.value()?;
                    let Ty::Future(signature) = &future.ty else {
                        return None;
                    };
                    let code = if self.script_runtime {
                        format!("{{ let future = {}; __airr_runtime.block_on(async {{ Ok(future.await) }})? }}", future.code)
                    } else {
                        format!("{}.await", future.receiver())
                    };
                    let value = Value {
                        code,
                        ty: signature.0.output.clone(),
                        fallible: future.fallible || self.script_runtime,
                        local: false,
                    };
                    if self.site(*pos)?.0.borrowed {
                        stack.push(Operand::BorrowedStr { value, stable: true });
                        continue;
                    }
                    value
                }
                Expr::RustBlock { inputs, .. } => {
                    let (_, step) = self.site(*pos)?;
                    let Instruction::RustCall(f, _) = &step.instruction else {
                        return None;
                    };
                    let sig = f.signature.as_ref().ok()?;
                    let mut params = Vec::new();
                    let mut args = Vec::new();
                    for (n, t) in &sig.inputs {
                        use crate::rust_crates::RustType;
                        let binding = scope.get(n)?;
                        let ty = match (binding, t) {
                            (Binding::Value(ty), _) => ty,
                            (Binding::SlicePlace { ty, .. }, RustType::StringSlice | RustType::Slice(_))
                            | (Binding::Indirect { ty, mutable: false }, RustType::Shared(_)) => ty,
                            _ => return None,
                        };
                        if ty != &t.airr(self.project, *pos).ok()? {
                            return None;
                        }
                        params.push(format!("r#{n}: {}", super::super::host::rust_api_type(t)?));
                        args.push(match (binding, t) {
                            (Binding::Value(_), RustType::Str) => format!("{n}.as_str()"),
                            (Binding::Value(_), RustType::StringSlice | RustType::Slice(_)) => format!("{n}.as_slice()"),
                            (Binding::Value(_), RustType::Shared(_)) => format!("&{n}"),
                            _ => n.clone(),
                        });
                    }
                    // A Rust item cannot capture other locals or mutate a read-only
                    // operand. Keep the original text at its AirR expression site.
                    let name = &f.name;
                    if scope.contains_key(name) {
                        return None;
                    }
                    let mut code = format!(
                        "{{\n#[inline] fn {name}({}) -> {} {{\n\0{name}\0\n}}\n",
                        params.join(", "),
                        super::super::host::rust_api_type(&sig.output)?
                    );
                    let call = format!("{name}({})", args.join(", "));
                    let writes = inputs
                        .iter()
                        .flatten()
                        .filter(|(_, write)| *write)
                        .map(|(n, _)| *n)
                        .collect::<Vec<_>>();
                    let ty = if writes.is_empty() {
                        code.push_str(&call);
                        step.ty.clone()
                    } else {
                        let crate::rust_crates::RustType::Tuple(fields) = &sig.output else {
                            return None;
                        };
                        let mut temp = String::from("__airr_value");
                        while scope.contains_key(&temp) {
                            temp.push('_');
                        }
                        writeln!(
                            code,
                            "let {temp};\n({temp}, {}) = {call};",
                            writes.join(", ")
                        )
                        .ok()?;
                        code.push_str(&temp);
                        fields.first()?.airr(self.project, *pos).ok()?
                    };
                    code.push_str("\n}");
                    Value::new(code, ty)
                }
                Expr::Return if self.module_types.is_some() || self.returns_str.get() => {
                    let operand = stack.pop()?;
                    let value = if self.returns_str.get() {
                        operand.static_str()?
                    } else {
                        operand.value()?
                    };
                    // A return transfers the local and ends this path. Reads
                    // in the continuing branch cannot use it after the move.
                    if !self.returns_str.get() && !self.can_consume(&value, repeated)
                        && !matches!(scope.get(&value.code), Some(Binding::Value(_))) {
                        return None;
                    }
                    self.returns.set(self.returns.get() + 1);
                    Value {
                        code: format!(
                            "return {}",
                            self.tail_value(value.code, true, self.nested_result.get())
                        ),
                        ty: Ty::Null,
                        local: false,
                        fallible: value.fallible,
                    }
                }
                Expr::Raise => {
                    let error = stack.pop()?.value()?;
                    if !self.can_consume(&error, repeated) {
                        return None;
                    }
                    let payload = if self
                        .error_type
                        .borrow()
                        .as_ref()
                        .is_some_and(|ty| ty != &error.ty)
                    {
                        format!("{}.into()", error.receiver())
                    } else {
                        error.code
                    };
                    self.propagated.borrow_mut().push(error.ty);
                    Value {
                        code: if self.nested_result.get() {
                            format!("return Ok(Err({payload}))")
                        } else {
                            format!("return Err({payload})")
                        },
                        ty: Ty::Null,
                        local: false,
                        fallible: error.fallible,
                    }
                }
                Expr::Panic => {
                    if i + 1 != nodes.len() || stack.len() != 1 {
                        return None;
                    }
                    let message = stack.pop()?.value()?;
                    let code = if matches!(nodes.get(i - 1), Some((Expr::Text(_), _))) {
                        if let Expr::Text(text)=&nodes[i-1].0 { format!("panic!(\"{{}}\", {text:?})") } else { return None; }
                    } else {
                        format!("panic!{}", message.code.strip_prefix("format!")?)
                    };
                    Value {
                        code,
                        ty: Ty::Null,
                        local: false,
                        fallible: message.fallible,
                    }
                }
                Expr::Match(arms) => {
                    // A call or operator after the match consumes its value
                    // even if the outer statement discards the final result.
                    let needed = needed || i + 1 < nodes.len();
                    let (mut input, loan, borrowed) = match stack.pop()? {
                        Operand::SliceLoan { value, owner, writable } => (value, Some((owner, writable)), false),
                        Operand::Reference { address, ty, fallible, .. } => {
                            // A named Copy field must bind the value, not &T.
                            let tag_only = arms.iter().all(|arm| arm.bindings.iter().all(|&b| b == "_"));
                            let code = if tag_only { address } else { format!("(*({address}))") };
                            (Value { code, ty, local: false, fallible }, None, true)
                        }
                        other => (other.value()?, None, false),
                    };
                    // A borrowed REPL binding must survive the cell even when
                    // matching moves an owned payload out of an Option.
                    if self.project.record_dependency_sites && input.local
                        && let Some(inner) = option_item(&input.ty)
                        && (*inner == Ty::String || matches!(inner, Ty::Struct(s) if self.imported_record(s).is_some()))
                    {
                        input.code = format!("{}.clone()", input.receiver());
                        input.local = false;
                    }
                    let may_move = !borrowed && self.can_consume(&input, repeated);
                    let nat;
                    let layout = match &input.ty {
                        Ty::Enum(e) => e,
                        Ty::Nat => {
                            nat = self.project.nat_layout(*pos).ok()?;
                            &nat
                        }
                        _ => return None,
                    };
                    let list = self.project.is_std_list(layout);
                    let mut subject = "__airr_nat".to_owned();
                    while scope.contains_key(&subject) {
                        subject.push('_');
                    }
                    let output = &self.site(*pos)?.1.ty;
                    let enum_name =
                        if option_item(&input.ty).is_some() || result_items(&input.ty).is_some() {
                            String::new()
                        } else {
                            format!("{}::", ident(&layout.0.name)?)
                        };
                    let mut code = if input.ty == Ty::Nat {
                        format!("match &({}) {{\n", input.code)
                    } else {
                        format!("match {} {{\n", input.code)
                    };
                    let mut fallible = input.fallible;
                    for (index, arm) in arms.iter().enumerate() {
                        let mut inner = scope.clone();
                        let mut pattern = String::from("_");
                        let mut unpack = String::new();
                        if arm.variant != "_" {
                            let name = variant_name(arm.variant.rsplit("::").next()?)?;
                            let variant = layout.0.variants.iter().find(|v| v.name == name)?;
                            let mut bindings = Vec::new();
                            for (i, (&binding, ty)) in arm.bindings.iter().zip(&variant.fields).enumerate() {
                                if binding != "_" {
                                    if input.ty == Ty::Nat {
                                        inner.insert(
                                            ident(binding)?.into(),
                                            Binding::Value(Ty::Nat),
                                        );
                                        writeln!(unpack, "let {binding} = {subject}.pred();")
                                            .ok()?;
                                        continue;
                                    }
                                    if list && i == 1 {
                                        let name = ident(binding)?;
                                        if may_move {
                                            bindings.push(name.to_owned());
                                            writeln!(unpack, "let {name} = *{name};").ok()?;
                                            inner.insert(
                                                name.into(),
                                                Binding::Value(input.ty.clone()),
                                            );
                                        } else {
                                            bindings.push(format!("ref {name}"));
                                            writeln!(unpack, "let {name} = {name}.as_ref();")
                                                .ok()?;
                                            inner.insert(
                                                name.into(),
                                                Binding::Indirect {
                                                    ty: input.ty.clone(),
                                                    mutable: false,
                                                },
                                            );
                                        }
                                        continue;
                                    }
                                    // Reading a Copy head leaves an ignored owned tail in place.
                                    if !may_move && !rust_copy(ty) && !self.module_copy(ty) { return None; }
                                    if reborrowed_by_closure(scope, binding) {return None;}
                                    let bound = if let Some((owner, writable)) = &loan {
                                        let Ty::Struct(marker) = ty else { return None };
                                        let item = marker.0.arguments.first()?.clone();
                                        if !rust_copy(&item) { return None }
                                        if arm.references.contains(&i) {
                                            if !places::can_hold_reference(binding, owner, scope, &arm.body) { return None }
                                            if marker.0.name == "MutWindow" {
                                                Binding::SlicePlace { owner: owner.clone(), ty: Ty::vector_of(&item)? }
                                            } else {
                                                Binding::Indirect { ty: item, mutable: *writable }
                                            }
                                        } else {
                                            if marker.0.name == "MutWindow" { return None; }
                                            bindings.push(if *writable { format!("&mut {binding}") } else { format!("&{binding}") });
                                            inner.insert(ident(binding)?.into(), Binding::Value(item));
                                            continue;
                                        }
                                    } else if matches!(ty, Ty::Struct(s) if s.is_borrow() && s.0.arguments[0] == Ty::String) {
                                        Binding::BorrowedStr
                                    } else {
                                        Binding::Value(ty.clone())
                                    };
                                    inner.insert(ident(binding)?.into(), bound);
                                }
                                bindings.push(binding.to_owned());
                            }
                            pattern = if input.ty == Ty::Nat {
                                if index + 1 == arms.len() {
                                    subject.clone()
                                } else {
                                    let tag = usize::from(name == "succ");
                                    format!("{subject} if {subject}.tag() == {tag}")
                                }
                            } else if list {
                                let variant = if name == "nil" { "Nil" } else { "Cons" };
                                format!("airr_host_std::List::{variant}")
                            } else {
                                format!("{enum_name}{name}")
                            };
                            if input.ty != Ty::Nat && !bindings.is_empty() {
                                write!(pattern, "({})", bindings.join(", ")).ok()?;
                            }
                        }
                        // Falling through the final statement already advances the loop.
                        // Removing the extra back edge lets LLVM optimize the iterator.
                        if self.loop_tail.get() == Some(*pos)
                            && let [only] = arm.body.as_slice()
                            && matches!(only.expression.as_slice(), [(Expr::Next, _)])
                        {
                            writeln!(code, "    {pattern} => {{}},").ok()?;
                            continue;
                        }
                        // A pattern binding is freshly initialized on every iteration.
                        let outer = repeated.then(|| self.iteration_locals.borrow().clone());
                        if repeated {
                            self.iteration_locals.borrow_mut().extend(
                                arm.bindings
                                    .iter()
                                    .filter(|&&b| b != "_")
                                    .map(|&b| b.to_owned()),
                            );
                        }
                        let branch =
                            self.branch_body(&arm.body, &mut inner, needed, repeated, static_text);
                        if let Some(locals) = outer {
                            self.iteration_locals.replace(locals);
                        }
                        let (body, ty, failure) = branch?;
                        if needed && &ty != output && !exits(&arm.body)
                            && !matches!((output, &ty), (Ty::Struct(target), Ty::Struct(s)) if target.accepts_box(s)) {
                            return None;
                        }
                        fallible |= failure;
                        writeln!(
                            code,
                            "    {pattern} => {{\n{}    }}",
                            indent(&indent(&(unpack + &body)))
                        )
                        .ok()?;
                    }
                    code.push('}');
                    Value {
                        code,
                        ty: output.clone(),
                        local: false,
                        fallible,
                    }
                }
                Expr::Try {
                    body,
                    arms,
                    error_type,
                } => {
                    let returns = self.returns.get();
                    let prior = self.propagated.borrow().len();
                    let outer = self.error_type.take();
                    let nested = self.nested_result.replace(false);
                    let (code, ty, fallible) =
                        self.block(body, &mut scope.clone(), true, repeated, false)?;
                    self.error_type.replace(outer);
                    self.nested_result.set(nested);
                    if fallible || self.returns.get() != returns {
                        return None;
                    }
                    let errors = self.propagated.borrow_mut().split_off(prior);
                    let direct = result_items(&ty);
                    let err = direct
                        .map(|(_, e)| e.clone())
                        .or_else(|| errors.first().cloned())
                        .or_else(|| {
                            self.project
                                .resolve_type(self.module, error_type.as_ref()?, *pos, None)
                                .ok()
                        })?;
                    if errors.iter().any(|e| e != &err) {
                        return None;
                    }
                    let mut subject = code.as_str();
                    let mut origin = "";
                    if direct.is_some() && errors.is_empty() && body.len() == 1
                        && body[0].binding.is_none() && subject.starts_with("// airr ")
                        && let Some((comment, rest)) = subject.split_once('\n')
                    {
                        origin = comment;
                        subject = rest;
                    }
                    let expr = match (direct.is_some(), errors.is_empty(), body.len()) {
                        (true, true, 1) if body[0].binding.is_none() => subject.trim().to_owned(),
                        (true, true, _) => format!("{{\n{}}}", indent(&code)),
                        (true, false, _) => format!("(|| {{\n{}}})()", indent(&code)),
                        (false, _, _) => format!(
                            "(|| -> Result<_, {}> {{ Ok({{\n{}}}) }})()",
                            self.rust_type(&err)?,
                            indent(&code)
                        ),
                    };
                    let name = ident(arms[1].bindings[0])
                        .or_else(|| (arms[1].bindings[0] == "_").then_some("_"))?;
                    if reborrowed_by_closure(scope, name) {return None;}
                    let mut caught = scope.clone();
                    caught.insert(name.into(), Binding::Value(err));
                    let (handler, output, failure) =
                        self.block(&arms[1].body, &mut caught, true, repeated, false)?;
                    if self.site(*pos)?.1.ty != output {
                        return None;
                    }
                    Value {
                        code: format!(
                            "{origin}\nmatch {expr} {{\n    Ok(value) => value,\n    Err({name}) => {{\n{}    }}\n}}",
                            indent(&indent(&handler))
                        ),
                        ty: output,
                        local: false,
                        fallible: failure,
                    }
                }
                Expr::Propagate => {
                    let operand = stack.pop()?;
                    let (_, step) = self.site(*pos)?;
                    if let Operand::PendingCursor(mut cursor) = operand {
                        self.propagated.borrow_mut().push(Ty::String);
                        cursor.code.push('?');
                        stack.push(Operand::Cursor(cursor));
                        continue;
                    }
                    if self.module_types.is_some() && let Operand::SliceLoan { value, owner, .. } = operand {
                        self.returns.set(self.returns.get() + 1);
                        let address = if self.nested_result.get() {
                            format!("match {} {{ Some(v) => v, None => return Ok(None) }}", value.code)
                        } else { format!("{}?", value.receiver()) };
                        stack.push(Operand::Reference { owner, address, ty: step.ty.clone(), fallible: value.fallible });
                        continue;
                    }
                    let v = operand.value()?;
                    if self.module_types.is_some()
                        && let Some(item) = option_item(&v.ty)
                    {
                        self.returns.set(self.returns.get() + 1);
                        let code = if self.nested_result.get() {
                            format!(
                                "match {} {{ Some(v) => v, None => return Ok(None) }}",
                                v.code
                            )
                        } else {
                            format!("{}?", v.receiver())
                        };
                        stack.push(Operand::Value(Value {
                            code,
                            ty: item.clone(),
                            local: false,
                            fallible: v.fallible,
                        }));
                        continue;
                    }
                    let (ok, err) = result_items(&v.ty)?;
                    if ok != &step.ty
                        || !matches!(
                            &step.instruction,
                            Instruction::Apply(Operator::Payload(0, 0), _)
                        )
                        || !self.can_consume(&v, repeated)
                    {
                        return None;
                    }
                    self.propagated.borrow_mut().push(err.clone());
                    Value {
                        code: if self.nested_result.get() {
                            format!(
                                "match {} {{ Ok(v) => v, Err(e) => return Ok(Err(e.into())) }}",
                                v.code
                            )
                        } else {
                            format!("{}?", v.receiver())
                        },
                        ty: ok.clone(),
                        local: false,
                        fallible: v.fallible,
                    }
                }
                Expr::TypedNumber(n) => Value::new(crate::aot::host::scalar_constant(n)?, n.ty()),
                Expr::Const { .. } => {
                    let (_, step) = self.site(*pos)?;
                    if step.ty.owns_resources() {
                        stack.push(Operand::Value(self.owned_constant(*pos)?));
                        continue;
                    }
                    let Instruction::Literal(value) = &step.instruction else {
                        return None;
                    };
                    use crate::value::Value as Literal;
                    let code = match value {
                        Literal::Null => "()".into(),
                        Literal::Bool(b) => b.to_string(),
                        Literal::F64(bits) => format!("f64::from_bits({bits})"),
                        Literal::I64(n) => format!("{n}_i64"),
                        Literal::I32(n) => format!("{n}_i32"),
                        Literal::Usize(n) => format!("{n}_usize"),
                        Literal::String(s) => crate::aot::host::owned_text(s.as_str()),
                        _ if matches!(step.ty, Ty::RustNumber(_) | Ty::Char | Ty::U8) => {
                            crate::aot::host::scalar_constant(value)?
                        }
                        _ => return None,
                    };
                    Value::new(code, step.ty.clone())
                }
                Expr::Usize(digits) => Value::new(
                    format!("{}_usize", digits.parse::<usize>().ok()?),
                    Ty::Usize,
                ),
                Expr::Number { digits, negative } => {
                    if let Some((_, step)) = self.site(*pos)
                        && let Instruction::Literal(v) = &step.instruction
                        && matches!(step.ty, Ty::Nat | Ty::U8 | Ty::Usize | Ty::RustNumber(_))
                    {
                        stack.push(Operand::Value(Value::new(
                            crate::aot::host::scalar_constant(v)?,
                            step.ty.clone(),
                        )));
                        continue;
                    }
                    let sign = if *negative { "-" } else { "" };
                    let float = digits.contains(['e', 'E', '.']);
                    let ty = if float { Ty::F64 } else { Ty::I64 };
                    let signed = format!("{sign}{digits}");
                    // Print the parsed constant, including i64::MIN and leading zeros.
                    let code = if float {
                        let n = signed.parse::<f64>().ok()?;
                        if !n.is_finite() {
                            return None;
                        }
                        format!("{n:?}_f64")
                    } else {
                        format!("{}_i64", signed.parse::<i64>().ok()?)
                    };
                    Value::new(code, ty)
                }
                Expr::Text(s) => {
                    stack.push(Operand::Text(s));
                    continue;
                }
                Expr::OwnedText(s) => Value::new(crate::aot::host::owned_text(s), Ty::String),
                Expr::Field(field) => {
                    let owner = stack.pop()?;
                    if let Operand::Alias(place, ty) = owner {
                        let field = self.field_value(place.read(ty), field, *pos, scope)?;
                        let place = match place {
                            Place::Element { base, index, .. } => {
                                let fields = field.code
                                    .strip_prefix(&format!("{base}[{index}]"))?
                                    .to_owned();
                                Place::Element { base, index, fields }
                            }
                            _ => Place::Fixed(field.code),
                        };
                        stack.push(Operand::Alias(place, field.ty));
                        continue;
                    }
                    let value = owner.value()?;
                    if self.project.refinement(&value.ty).is_some() {
                        stack.push(Operand::Value(self.field_value(value, field, *pos, scope)?));
                        continue;
                    }
                    if self.project.proof_record(&value.ty).is_some() {
                        let move_field = self.can_consume(&value, repeated);
                        let mut field = self.field_value(value, field, *pos, scope)?;
                        if !move_field {
                            field.code = format!("{}.clone()", field.receiver());
                        }
                        field.local = false;
                        stack.push(Operand::Value(field));
                        continue;
                    }
                    if self.module_types.is_none() && !crate::check::owns_constant_data(&value.ty) {
                        return None;
                    }
                    self.field_value(value, field, *pos, scope)?
                }
                Expr::Tuple(count) => {
                    let fields = stack.split_off(stack.len().checked_sub(*count)?)
                        .into_iter().map(Operand::value).collect::<Option<Vec<_>>>()?;
                    if !fields.iter().all(|v| self.can_consume(v, repeated)) { return None; }
                    let ty = Ty::Struct(crate::value::RecordType::tuple(fields.iter().map(|v| v.ty.clone()).collect()));
                    let fallible = fields.iter().any(|v| v.fallible);
                    let comma = if *count == 1 { "," } else { "" };
                    let items = fields.into_iter().map(|v| v.code).collect::<Vec<_>>().join(", ");
                    Value { code: format!("({items}{comma})"), ty, local: false, fallible }
                }
                Expr::Move(name) => {
                    let Binding::Value(ty) = scope.get(*name)? else { return None };
                    // The ownership checker has already transferred this binding.
                    Value::new(ident(name)?, ty.clone())
                }
                Expr::DottedName { name, projection }
                    if name.split_once("::").is_some_and(|(root, _)| scope.contains_key(root)) =>
                {
                    stack.push(self.expression(projection, scope, true, repeated)?);
                    continue;
                }
                Expr::Name(s) | Expr::DottedName { name: s, .. } => match scope.get(s.as_str()) {
                    Some(binding) => {
                        stack.push(binding.read(s, repeated)?);
                        continue;
                    }
                    None if s == "NULL" => Value::new("()", Ty::Null),
                    None if s == "Inf" => Value::new("f64::INFINITY", Ty::F64),
                    None if s == "NaN" => Value::new("f64::NAN", Ty::F64),
                    None if let Some(value) = crate::check::named_constant(s)
                        && value.ty().primitive_number() =>
                    {
                        Value::new(s, value.ty())
                    }
                    None if matches!(s.as_str(), "true" | "false") => Value::new(s, Ty::Bool),
                    None => {
                        match self
                            .project
                            .resolve_item(self.module, s, *pos, None)
                            .ok()??
                        {
                            Item::Function(m, i) => {
                                stack.push(Operand::Function(m, i));
                                continue;
                            }
                            Item::Constant(m, i) => {
                                use crate::value::Value as Literal;
                                let value = self.project.constants.get(&(m, i))?;
                                if matches!(value, Literal::Nat(_)) {
                                    stack.push(Operand::Value(Value::new(
                                        crate::aot::host::scalar_constant(&value)?,
                                        Ty::Nat,
                                    )));
                                    continue;
                                }
                                if let Literal::Struct(_, items) = &value
                                    && self.project.refinement(&value.ty()).is_some()
                                {
                                    let [n] = items.0.as_slice() else { return None };
                                    let input =
                                        Value::new(crate::aot::host::scalar_constant(n)?, n.ty());
                                    stack.push(Operand::Value(
                                        self.refinement_conversion(input, &value.ty())?,
                                    ));
                                    continue;
                                }
                                if let Literal::Struct(_, items) = &value
                                    && self.project.proof_record(&value.ty()).is_some()
                                {
                                    let [n] = items.0.as_slice() else { return None };
                                    let code = crate::aot::host::scalar_constant(n)?;
                                    stack.push(Operand::Value(Value::new(
                                        self.proof_record(&value.ty(), code)?,
                                        value.ty(),
                                    )));
                                    continue;
                                }
                                if value.ty().owns_resources() {
                                    stack.push(Operand::Value(self.owned_constant(*pos)?));
                                    continue;
                                }
                                if let Literal::String(text) = value {
                                    stack.push(Operand::Value(Value::new(crate::aot::host::owned_text(&text), Ty::String)));
                                    continue;
                                }
                                let literal = match value {
                                    Literal::Bool(b) => b.to_string(),
                                    Literal::F64(bits) => format!("f64::from_bits({bits})"),
                                    Literal::I64(_) | Literal::Usize(_) | Literal::I32(_) => {
                                        value.to_string()
                                    }
                                    Literal::Null => "()".into(),
                                    _ if matches!(value.ty(), Ty::RustNumber(_) | Ty::Char | Ty::U8) => {
                                        crate::aot::host::scalar_constant(&value)?
                                    }
                                    _ => return None,
                                };
                                let name = ident(self.project.modules[m].file.constants[i].name)?;
                                let ty = self.rust_type(&value.ty())?;
                                Value::new(
                                    format!("{{ const {name}: {ty} = {literal}; {name} }}"),
                                    value.ty(),
                                )
                            }
                            Item::Variant(_, _, _) => {
                                let (frame, site) = self.site_in_frame(*pos)?;
                                stack.push(self.call(
                                    *pos,
                                    site,
                                    frame,
                                    vec![],
                                    &[],
                                    scope,
                                    repeated,
                                    needed,
                                )?);
                                continue;
                            }
                            _ => return None,
                        }
                    }
                },
                Expr::Closure(f) => {
                    stack.push(Operand::Closure(f));
                    continue;
                }
                Expr::Callee { name, .. } => {
                    use crate::parser::DirectCall;
                    use crate::value::NatOp;
                    let Some((site, step)) = self.site(*pos) else { continue };
                    if name.as_ref() == "debug_assert"
                        && !self.project.cfg.debug_assertions()
                        && matches!(site.target, Some(Target::Builtin(Operator::Assert)))
                    {
                        consumed = i + DirectCall::prefix(&nodes[i..])?.len;
                        stack.push(Operand::Value(Value::new("()", Ty::Null)));
                        continue;
                    }
                    // Visit only the checked Nat operand. A proof or proposition
                    // has no Rust expression, even inside a constructor.
                    let field = match &site.target {
                        Some(Target::Builtin(Operator::Nat(NatOp::Even))) => None,
                        Some(Target::Item(Item::Struct(m, j))) => {
                            let Some(field) = &self.project.modules[*m].file.structs[*j].proof_field else { continue };
                            if matches!(field.claim, crate::parser::FieldClaim::Below(_)) {
                                return None;
                            }
                            Some(field.index)
                        }
                        _ => continue,
                    };
                    let call = DirectCall::prefix(&nodes[i..])?;
                    consumed = i + call.len;
                    let arg = match field {
                        Some(name) => call.args.iter().find(|(label, _)| *label == Some(name))?.1,
                        None => DirectCall::exact(call.single()?)?.single()?,
                    };
                    let n = self.expression(arg, scope, true, repeated)?.value()?;
                    let code = if field.is_some() {
                        let input = if self.can_consume(&n, repeated) {
                            n.code
                        } else {
                            format!("{}.clone()", n.receiver())
                        };
                        self.proof_record(&step.ty, input)?
                    } else {
                        crate::aot::host::natural(NatOp::Even, &n.code, None)?
                    };
                    Value {
                        code,
                        ty: step.ty.clone(),
                        local: false,
                        fallible: n.fallible,
                    }
                }
                Expr::ArgumentValue(_) | Expr::IndexBase(_) => continue,
                Expr::Expand { input, .. } => {
                    let (frame, site) = self.site_in_frame(*pos)?;
                    let args = input
                        .expressions
                        .iter()
                        .map(|arg| self.expression(arg, scope, true, repeated))
                        .collect::<Option<Vec<_>>>()?;
                    let labels = vec![None; args.len()];
                    stack.push(self.call(*pos, site, frame, args, &labels, scope, repeated, needed)?);
                    continue;
                }
                Expr::Range => {
                    let end = stack.pop()?.value()?;
                    let start = stack.pop()?.value()?;
                    if start.ty != end.ty || !matches!(start.ty, Ty::I64 | Ty::RustNumber(crate::value::RustNumber::I32)) {
                        return None;
                    }
                    stack.push(Operand::Range(start, end));
                    continue;
                }
                Expr::Logical { op, rhs } => {
                    let lhs = stack.pop()?.value()?;
                    let rhs = self
                        .expression(&rhs.expression, scope, true, repeated)?
                        .value()?;
                    if lhs.ty != Ty::Bool || rhs.ty != Ty::Bool {
                        return None;
                    }
                    let op = op.symbol();
                    Value {
                        code: format!("({} {op} {})", lhs.code, rhs.code),
                        ty: Ty::Bool,
                        fallible: lhs.fallible || rhs.fallible,
                        local: false,
                    }
                }
                Expr::Binary(op) => {
                    let rhs = stack.pop()?;
                    let lhs = stack.pop()?;
                    let (_, step) = self.site(*pos)?;
                    if matches!(op, Operator::Eq | Operator::Ne)
                        && let (Some(a), Some(b)) =
                            (self.shared_text(&lhs, scope), self.shared_text(&rhs, scope))
                    {
                        let op = if *op == Operator::Eq { "==" } else { "!=" };
                        stack.push(Operand::Value(Value::new(
                            format!("({a} {op} {b})"),
                            Ty::Bool,
                        )));
                        continue;
                    }
                    let a = lhs.value()?;
                    let b = rhs.value()?;
                    #[cfg(feature = "compiler")]
                    if a.ty == b.ty && self.float_identity(nodes, i, &a.ty) {
                        stack.push(Operand::Value(a));
                        continue;
                    }
                    #[cfg(feature = "compiler")]
                    if a.ty == Ty::I64 && b.ty == Ty::I64
                        && let Some(end) = self.integer_identity(nodes, i)
                    {
                        // Keep the original operand and evaluate it exactly once.
                        stack.push(Operand::Value(a));
                        consumed = end;
                        continue;
                    }
                    #[cfg(feature = "compiler")]
                    if a.ty == Ty::I64 && b.ty == Ty::I64
                        && let Some((end, replacement)) = self.affine_chain(nodes, i, &a)
                    {
                        stack.push(Operand::Value(replacement));
                        consumed = end;
                        continue;
                    }
                    if matches!(op,Operator::Eq|Operator::Ne) && a.ty==b.ty
                        && matches!(&a.ty,Ty::Struct(s) if s.is_borrow() && s.0.arguments[0]==Ty::String)
                        && matches!(&step.instruction,Instruction::Apply(actual,_) if actual==op)
                    {
                        let symbol=if *op==Operator::Eq {"=="} else {"!="};
                        stack.push(Operand::Value(Value{code:format!("({} {symbol} {})",a.code,b.code),ty:Ty::Bool,local:false,fallible:a.fallible||b.fallible}));
                        continue;
                    }
                    // A literal divisor other than zero or -1 cannot trap for any i64.
                    if matches!(op, Operator::Rem | Operator::Div)
                        && a.ty == Ty::I64
                        && b.ty == Ty::I64
                        && let Expr::Number { digits, negative } = &nodes[i.checked_sub(1)?].0
                        && digits
                            .parse::<u64>()
                            .is_ok_and(|n| n != 0 && !(n == 1 && *negative))
                        && matches!(&step.instruction, Instruction::Apply(actual, _) if actual == op)
                    {
                        let op = if *op == Operator::Rem { "%" } else { "/" };
                        stack.push(Operand::Value(Value {
                            code: format!("({} {op} {})", a.code, b.code),
                            ty: Ty::I64,
                            local: false,
                            fallible: a.fallible || b.fallible,
                        }));
                        continue;
                    }
                    self.binary(step, op, a, b)?
                }
                Expr::Unary(op) => {
                    let mut a = stack.pop()?.value()?;
                    let (_, step) = self.site(*pos)?;
                    if !matches!(&step.instruction, Instruction::Apply(actual, _) if actual == op)
                        && !matches!((op, &step.instruction),
                            (Operator::Neg, Instruction::Literal(crate::value::Value::F64(_))))
                    {
                        return None;
                    }
                    match (op, &a.ty) {
                        (Operator::ScalarCast(t), _) => {
                            a.code = format!("({} as {t:?})", a.code);
                            a.ty = t.clone();
                        }
                        (Operator::Not, _) if a.ty == Ty::Bool || a.ty.integer_bits().is_some() => {
                            a.code = format!("(!{})", a.code)
                        }
                        (Operator::Neg, Ty::F64) if a.code == "f64::INFINITY" => {
                            a.code = "f64::NEG_INFINITY".into();
                        }
                        (Operator::Neg, ty) if ty.is_float() => a.code = format!("(-{})", a.code),
                        (Operator::Neg, Ty::I64) if step.overflow_guard.is_some() => {
                            a.code = self
                                .overflow_expr(format!("{}.checked_neg()", a.receiver()), step)?;
                        }
                        (Operator::Neg, Ty::I64) if step.proven_safe => {
                            a.code = format!("(-{})", a.code)
                        }
                        (Operator::Neg, Ty::I64) => {
                            let e =
                                self.diagnostic(step, "OverflowError", "result outside i64 range");
                            a.code = format!("{}.checked_neg().ok_or({e})?", a.receiver());
                            a.fallible = true;
                        }
                        (Operator::Pos, ty) if *ty == Ty::I64 || ty.is_float() => {}
                        _ => return None,
                    }
                    a.local = false;
                    a
                }
                Expr::Index { range } => {
                    let mut end = stack.pop()?.value()?;
                    if end.ty != Ty::I64 && (*range || end.ty != Ty::Usize) {
                        return None;
                    }
                    let start = if *range {
                        Some(stack.pop()?.value()?)
                    } else {
                        None
                    };
                    let base = stack.pop()?;
                    let (_, step) = self.site(*pos)?;
                    if *range
                        && step.refined_index()
                        && let Some(lo) = &start
                        && let Operand::Value(v) | Operand::BorrowedSlice(v) = &base
                        && native_vector(&v.ty)
                    {
                        stack.push(Operand::BorrowedSlice(Value {
                            code: format!(
                                "(&{}[({}) as usize..({}) as usize])",
                                v.receiver(),
                                lo.code,
                                end.code
                            ),
                            ty: v.ty.clone(),
                            local: false,
                            fallible: v.fallible || lo.fallible || end.fallible,
                        }));
                        continue;
                    }
                    if let Some((at, item)) = &*self.iteration_read.borrow()
                        && at == pos
                    {
                        stack.push(Operand::Value(Value::new(item.clone(), Ty::I64)));
                        continue;
                    }
                    if self.module_types.is_some() && !*range && step.refined_index()
                        && step.ty.parameter_name().is_some()
                        && let Operand::Value(v) | Operand::BorrowedSlice(v) = &base
                        && matches!(&v.ty, Ty::Vector(e) if e.ty() == step.ty)
                    {
                        stack.push(Operand::OrderElement(Value {
                            code: format!("&{}[({}) as usize]", v.receiver(), end.code),
                            ty: step.ty.clone(),
                            local: false,
                            fallible: v.fallible || end.fallible,
                        }));
                        continue;
                    }
                    if !*range
                        && step.refined_index()
                        && rust_copy(&step.ty)
                        && let Operand::Value(v) | Operand::BorrowedSlice(v) = &base
                        && (self.project.is_refined_vector(&v.ty) || native_vector(&v.ty))
                    {
                        let field = if self.project.is_refined_vector(&v.ty) {
                            ".r#value"
                        } else {
                            ""
                        };
                        stack.push(Operand::Value(Value {
                            code: format!("{}{field}[({}) as usize]", v.receiver(), end.code),
                            ty: step.ty.clone(),
                            local: false,
                            fallible: v.fallible || end.fallible,
                        }));
                        continue;
                    }
                    if end.ty == Ty::Usize {
                        end.code = format!("({} as i64)", end.code);
                        end.ty = Ty::I64;
                    }
                    if let Operand::Snapshot(read, saved) = base {
                        if read != *pos || *range {
                            return None;
                        }
                        stack.push(Operand::Value(Value {
                            code: format!("{saved}?"),
                            ty: step.ty.clone(),
                            fallible: true,
                            local: false,
                        }));
                        continue;
                    }
                    if self.module_types.is_some()
                        && !*range
                        && let Operand::Value(v) | Operand::BorrowedSlice(v) = &base
                        && let Ty::Vector(e) = &v.ty
                        && let Some(nominal) = match e.ty() {
                            Ty::Struct(s) => Some(s.0.name.clone()),
                            Ty::Enum(e) => Some(e.0.name.clone()),
                            _ => None,
                        }
                        && self.module_types?.name(&nominal).is_some()
                    {
                        let location = self.bounds_location(step);
                        // Keep the index separate until the call decides whether
                        // to copy the record or borrow the element for writing.
                        if self.module_copy(&e.ty()) && let Operand::Value(owned) = base {
                            stack.push(Operand::Element {
                                base: owned,
                                at: end,
                                location,
                            });
                            continue;
                        }
                        let borrow = if matches!(base, Operand::BorrowedSlice(_)) {
                            ""
                        } else {
                            "&"
                        };
                        let index = format!(
                            "airr_host_std::vector_storage::index({borrow}{}, {}, {location})?",
                            v.code, end.code
                        );
                        stack.push(Operand::Value(Value {
                            code: format!("{}[{index}]", v.receiver()),
                            ty: e.ty(),
                            local: true,
                            fallible: true,
                        }));
                        continue;
                    }
                    if let Operand::BorrowedSlice(slice) = base {
                        if *range {
                            return None;
                        }
                        let location = self.bounds_location(step);
                        if matches!(scope.get(&slice.code), Some(Binding::SlicePlace { .. })) {
                            stack.push(Operand::Element {
                                base: Value { code: format!("(*{})", slice.code), ..slice },
                                at: end, location,
                            });
                        } else {
                            stack.push(Operand::Value(Value {
                                code: format!("airr_host_std::vector_storage::at({}, {}, {location})?", slice.code, end.code),
                                ty: step.ty.clone(), fallible: true, local: false,
                            }));
                        }
                        continue;
                    }
                    let base = base.place_or_value()?;
                    if !base.local || !native_vector(&base.ty) {
                        return None;
                    }
                    if let Some(start) = start {
                        if start.ty != Ty::I64 {
                            return None;
                        }
                        let location = self.bounds_location(step);
                        stack.push(Operand::Slice {
                            base,
                            range: format!("{}..{}", start.code, end.code),
                            location,
                        });
                    } else {
                        let location = self.bounds_location(step);
                        stack.push(Operand::Element {
                            base,
                            at: end,
                            location,
                        });
                    }
                    continue;
                }
                Expr::Call {
                    name,
                    dotted,
                    arguments,
                    ..
                } => {
                    let mut args = stack.split_off(stack.len().checked_sub(arguments.len())?);
                    let (frame, site) = self.site_in_frame(*pos)?;
                    let labels = self.prepare_arguments(site, &nodes[..i], arguments, &mut args)?;
                    if let Some(Binding::Value(Ty::Closure(_))) = scope.get(name.as_ref()) {
                        if labels.iter().any(Option::is_some) { return None; }
                        let args = args.into_iter().map(Operand::value).collect::<Option<Vec<_>>>()?;
                        if !args.iter().all(|v| self.can_consume(v, repeated)) { return None; }
                        let fallible = args.iter().any(|arg| arg.fallible);
                        let args = args.into_iter().map(|v| v.code).collect::<Vec<_>>().join(", ");
                        stack.push(Operand::Value(Value {
                            code: format!("{}({args})", ident(name)?),
                            ty: frame.steps[site.value].ty.clone(),
                            local: false,
                            fallible,
                        }));
                        continue;
                    }
                    if let Some(Binding::BorrowingClosure {arguments, ..}) = scope.get(name.as_ref()) {
                        if site.target.is_some() || labels.iter().any(Option::is_some) { return None; }
                        let args = args.into_iter().map(Operand::value).collect::<Option<Vec<_>>>()?;
                        if !args.iter().all(|v| self.can_consume(v, repeated)) { return None; }
                        let fallible = args.iter().any(|v| v.fallible);
                        stack.push(Operand::Value(Value {
                            code: format!("{name}({})", args.into_iter().map(|v| v.code).chain(arguments.iter().map(|name| format!("&mut {name}"))).collect::<Vec<_>>().join(", ")),
                            ty: frame.steps[site.value].ty.clone(), local: false, fallible,
                        }));
                        continue;
                    }
                    if *dotted
                        && (site.target.is_none()
                            || matches!(site.target, Some(Target::Item(Item::TraitMethod(..) | Item::Inherent(_)))))
                    {
                        let (path, method) = name.rsplit_once("::")?;
                        let mut parts = path.split("::");
                        let root = parts.next()?;
                        let mut receiver = scope.get(root)?.read(root, repeated)?;
                        for field in parts {
                            receiver = Operand::Value(self.field_value(receiver.value()?, field, *pos, scope)?);
                        }
                        stack.push(self.method(
                            method, site, frame, receiver, args, &labels, scope, repeated,
                        )?);
                    } else {
                        stack.push(self.call(
                            *pos,
                            site,
                            frame,
                            args,
                            &labels,
                            scope,
                            repeated,
                            needed || i + 1 < nodes.len(),
                        )?);
                    }
                    continue;
                }
                Expr::Method {
                    name,
                    arguments,
                    types,
                    ..
                } if types.is_empty() => {
                    let mut args = stack.split_off(stack.len().checked_sub(arguments.len())?);
                    let recv = stack.pop()?;
                    let (frame, site) = self.site_in_frame(*pos)?;
                    let labels = self.prepare_arguments(site, &nodes[..i], arguments, &mut args)?;
                    stack.push(self.method(
                        name,
                        site,
                        frame,
                        recv,
                        args,
                        &labels,
                        scope,
                        repeated,
                    )?);
                    continue;
                }
                Expr::Format {
                    plan,
                    slots,
                    count,
                    output,
                } => {
                    if nodes.iter().any(|(n, _)| {
                        matches!(n, Expr::If { .. } | Expr::While { .. } | Expr::For { .. })
                    }) {
                        return None;
                    }
                    let args = stack
                        .split_off(stack.len().checked_sub(*count)?)
                        .into_iter()
                        .map(|arg| match arg {
                            Operand::Text(s) => Some(Value::new(format!("{s:?}"), Ty::String)),
                            Operand::BorrowedStr {
                                value,
                                stable: true,
                            } if matches!(
                                scope.get(&value.code),
                                Some(Binding::BorrowedStr | Binding::StaticText)
                            ) =>
                            {
                                Some(value)
                            }
                            other => other.place_or_value(),
                        })
                        .collect::<Option<Vec<_>>>()?;
                    let (_, step) = self.site(*pos)?;
                    if !matches!(
                        &step.instruction,
                        Instruction::Apply(Operator::Format(_) | Operator::PrintFormatted(..), _)
                    ) || !plan
                        .specs()
                        .zip(slots)
                        .all(|(s, &i)| s.accepts(&args[i].ty))
                    {
                        return None;
                    }
                    let template = plan.template_with_slots(Some(slots));
                    let fields = args
                        .iter()
                        .map(|v| format!(", {}", v.code))
                        .collect::<String>();
                    let code = match output {
                        Some(output) => format!("::std::{}!({template:?}{fields})", output.name()),
                        None => format!("format!({template:?}{fields})"),
                    };
                    Value {
                        code,
                        ty: step.ty.clone(),
                        local: false,
                        fallible: args.iter().any(|v| v.fallible),
                    }
                }
                Expr::Next | Expr::Break if repeated => Value::new(
                    if matches!(node, Expr::Next) {
                        "continue"
                    } else {
                        "break"
                    },
                    Ty::Null,
                ),
                Expr::If { yes, no } => {
                    let condition = stack.pop()?.value()?;
                    let tail = (needed || i + 1 < nodes.len()) && no.is_some();
                    let yes_exits = exits(yes);
                    let (yes, mut ty, y) =
                        self.branch_body(yes, &mut scope.clone(), tail, repeated, static_text)?;
                    let mut code = format!("if {} {{\n{}}}", condition.code, indent(&yes));
                    let mut fallible = y || condition.fallible;
                    if let Some(no) = no {
                        let no_exits = exits(no);
                        let (no, other, n) =
                            self.branch_body(no, &mut scope.clone(), tail, repeated, static_text)?;
                        if yes_exits { ty = other.clone(); }
                        if other != ty && !no_exits {
                            let (_, step) = self.site(*pos)?;
                            let (Ty::Struct(target), Ty::Struct(a), Ty::Struct(b)) = (&step.ty, &ty, &other) else {
                                return None;
                            };
                            if !target.accepts_box(a) || !target.accepts_box(b) {
                                return None;
                            }
                            ty = step.ty.clone();
                        }
                        write!(code, " else {{\n{}}}", indent(&no)).ok()?;
                        fallible |= n;
                    }
                    Value {
                        code,
                        ty,
                        fallible,
                        local: false,
                    }
                }
                Expr::For { element, body } => {
                    let mut borrowed_text = false;
                    let (iter, ty, iter_fallible) = match stack.pop()? {
                        Operand::Value(v) if native_vector(&v.ty) && self.can_consume(&v, repeated) => {
                            (v.code, v.ty.vector_element()?, v.fallible)
                        }
                        Operand::Range(start, end) => (format!("{}..{}", start.code, end.code), start.ty, start.fallible || end.fallible),
                        Operand::BorrowedSlice(slice) if self.parameters.borrow().contains(&slice.code) => {
                            let ty = slice.ty.vector_element()?;
                            if !rust_copy(&ty) || self.writes.contains_key(&slice.code) { return None; }
                            (format!("{}.iter().copied()", slice.code), ty, slice.fallible)
                        }
                        Operand::Cursor(cursor) if !cursor.item_fallible => {
                            borrowed_text = cursor.borrowed_text;
                            (cursor.code, cursor.item, cursor.create_fallible)
                        }
                        _ => return None,
                    };
                    let elem = ident(element)?;
                    let mut inner = scope.clone();
                    let binding = if borrowed_text { Binding::BorrowedStr } else { Binding::Value(ty) };
                    if inner.insert(elem.into(), binding).is_some()
                        || self.writes.contains_key(elem)
                    {
                        return None;
                    }
                    let outer = self.iteration_locals.take();
                    self.iteration_locals.borrow_mut().insert(elem.into());
                    let tail = body.last().filter(|s| s.binding.is_none() && s.pattern.is_none())
                        .and_then(|s| s.expression.last()).map(|(_, pos)| *pos);
                    let previous_tail = self.loop_tail.replace(tail);
                    let result = self.block(body, &mut inner, false, true, false);
                    self.loop_tail.set(previous_tail);
                    self.iteration_locals.replace(outer);
                    let (body, _, fallible) = result?;
                    Value {
                        code: format!(
                            "for {elem} in {iter} {{\n{}}}",
                            indent(&body)
                        ),
                        ty: Ty::Null,
                        fallible: fallible || iter_fallible,
                        local: false,
                    }
                }
                Expr::While { condition, body } => {
                    let test = self.expression(condition, scope, true, true)?.value()?;
                    let (header, read) = match self.slice_walk(*pos, condition, body, scope) {
                        Some((header, pos, item)) => (header, Some((pos, item))),
                        None => (format!("while {}", test.code), None),
                    };
                    let prior = self.iteration_read.replace(read);
                    let outer = self.iteration_locals.take();
                    let result = self.block(body, &mut scope.clone(), false, true, false);
                    self.iteration_locals.replace(outer);
                    self.iteration_read.replace(prior);
                    let (body, _, fallible) = result?;
                    Value {
                        code: format!("{header} {{\n{}}}", indent(&body)),
                        ty: Ty::Null,
                        fallible: fallible || test.fallible,
                        local: false,
                    }
                }
                _ => return None,
            };
            stack.push(if static_text {
                Operand::BorrowedStr { value, stable: true }
            } else {
                Operand::Value(value)
            });
        }
        if stack.len() != 1 {
            return None;
        }
        self.restore_site(outer);
        stack.pop()
    }

    pub(super) fn binary(&self, step: &Step, op: &Operator, a: Value, b: Value) -> Option<Value> {
        use Operator::*;
        let Instruction::Apply(actual, _) = &step.instruction else {
            return None;
        };
        if let Nat(op) = actual
            && a.ty == Ty::Nat
            && b.ty == Ty::Nat
        {
            return Some(Value {
                code: super::super::host::natural(*op, &a.code, Some(&b.code))?,
                ty: step.ty.clone(),
                local: false,
                fallible: a.fallible || b.fallible,
            });
        }
        if actual == op && step.ty == Ty::Vector(Element::Bool)
            && matches!(op, Eq | Ne | Lt | Le | Gt | Ge)
            && a.ty.column_element() == b.ty.column_element()
            && matches!(a.ty.column_element()?, Element::U8 | Element::String
                | Element::I64 | Element::Usize | Element::F64 | Element::Bool | Element::Char)
        {
            let symbol = match op {
                Eq => "==", Ne => "!=", Lt => "<", Le => "<=", Gt => ">", Ge => ">=",
                _ => return None,
            };
            let slice = |v: Value| match v.ty {
                Ty::Vector(_) => format!("&({})", v.code),
                _ => format!("std::slice::from_ref(&({}))", v.code),
            };
            let location = self.diagnostic(step, "ShapeError", "");
            return Some(Value {
                code: format!("airr_host_std::vector_storage::compare({}, {}, |a, b| a {symbol} b, {location})?",
                    slice(a), slice(b)),
                ty: step.ty.clone(), local: false, fallible: true,
            });
        }
        let (mut a, mut b) = if matches!(op, Div | Rem) && step.ty == Ty::I64 {
            (
                self.refinement_conversion(a, &Ty::I64)?,
                self.refinement_conversion(b, &Ty::I64)?,
            )
        } else {
            (a, b)
        };
        if actual == op
            && let Some(i) = op.usize_length_operand(&a.ty, &b.ty)
        {
            // Mirror the checker's conversion of a vector length to usize.
            let len = if i == 0 { &mut a } else { &mut b };
            len.code = format!("({} as usize)", len.code);
            len.ty = Ty::Usize;
        }
        if actual == op && matches!(op, ShiftLeft | ShiftRight) {
            use crate::aot::numeric::checked_shift;
            let code = if step.proven_safe {
                let symbol = if *op == ShiftLeft { "<<" } else { ">>" };
                format!("({} {symbol} {})", a.code, b.code)
            } else {
                let error = self.diagnostic(step, "OverflowError", a.ty.shift_message());
                checked_shift(op, &a.code, &b.code, &error)
            };
            return Some(Value {
                code,
                ty: step.ty.clone(),
                local: false,
                fallible: a.fallible || b.fallible || !step.proven_safe,
            });
        }
        if actual != op
            || a.ty != b.ty
            || !(matches!(a.ty, Ty::I64 | Ty::Bool | Ty::Char)
                || a.ty.is_float()
                || a.ty.unsigned_bits().is_some()
                || a.ty == Ty::String && matches!(op, Eq | Ne)
                || matches!(a.ty, Ty::RustNumber(_)) && matches!(op, Eq | Ne | Lt | Le | Gt | Ge))
        {
            return None;
        }
        if matches!(op, Div | Rem) && a.ty == Ty::I64 && step.proven_safe {
            let symbol = if *op == Div { "/" } else { "%" };
            return Some(Value {
                code: format!("({} {symbol} {})", a.code, b.code),
                ty: Ty::I64,
                local: false,
                fallible: a.fallible || b.fallible,
            });
        }
        if matches!(op, Div | Rem) && a.ty == Ty::I64 {
            let method = if *op == Rem { "remainder" } else { "quotient" };
            let overflow =
                self.diagnostic(step, "OverflowError", "integer quotient outside i64 range");
            let code = if step.nonzero_divisor() {
                let checked = if *op == Rem {
                    "checked_rem"
                } else {
                    "checked_div"
                };
                format!(
                    "({}).{checked}({}).ok_or_else(|| {overflow})?",
                    a.code, b.code
                )
            } else {
                let zero = self.diagnostic(step, "DivisionByZeroError", "integer divisor is zero");
                format!(
                    "airr_host_std::{method}({}, {}, {zero}, {overflow})?",
                    a.code, b.code
                )
            };
            return Some(Value {
                code,
                ty: Ty::I64,
                local: false,
                fallible: true,
            });
        }
        if matches!(op, Div | Rem) && a.ty.unsigned_bits().is_some() && !step.proven_safe {
            let method = if *op == Div {
                "checked_div"
            } else {
                "checked_rem"
            };
            let e = self.diagnostic(step, "DivisionByZeroError", "integer divisor is zero");
            return Some(Value {
                code: format!("{}.{method}({}).ok_or({e})?", a.receiver(), b.code),
                ty: a.ty,
                local: false,
                fallible: true,
            });
        }
        let symbol = match op {
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div if a.ty.is_float() || a.ty.unsigned_bits().is_some() => "/",
            Rem if a.ty.unsigned_bits().is_some() => "%",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
            Eq => "==",
            Ne => "!=",
            BitAnd => "&",
            BitOr => "|",
            BitXor => "^",
            _ => return None,
        };
        let mut fallible = a.fallible || b.fallible;
        let code = if a.ty.integer_bits().is_some()
            && (!step.proven_safe || step.overflow_guard.is_some())
            && matches!(op, Add | Sub | Mul)
        {
            let method = match op {
                Add => "checked_add",
                Sub => "checked_sub",
                _ => "checked_mul",
            };
            let checked = format!("{}.{method}({})", a.receiver(), b.code);
            if step.overflow_guard.is_some() {
                self.overflow_expr(checked, step)?
            } else {
                let e = self.diagnostic(step, "OverflowError", step.ty.overflow_message());
                fallible = true;
                format!("{checked}.ok_or({e})?")
            }
        } else {
            format!("({} {symbol} {})", a.code, b.code)
        };
        Some(Value {
            code,
            ty: step.ty.clone(),
            local: false,
            fallible,
        })
    }
}
