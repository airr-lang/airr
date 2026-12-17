use super::*;

impl<'p, 'a> Program<'p, 'a> {
    pub(super) fn expression(
        &mut self,
        nodes: &'p [(Expr<'a>, Position)],
        scope: &mut Scope,
        fail: &mut bool,
    ) -> Option<Value> {
        let mut stack: Vec<Operand<'p, 'a>> = vec![];
        for (node, pos) in nodes {
            let pos = *pos;
            let value = match node {
                Expr::Callee { .. } | Expr::ArgumentValue(_) | Expr::IndexBase(_) => continue,
                Expr::Number { digits, negative } => {
                    let neg = if *negative { "-" } else { "" };
                    let suffix = if digits.contains(['.', 'E', 'e']) {
                        "f64"
                    } else {
                        "i64"
                    };
                    Value::new(format!("{neg}{digits}{suffix}"))
                }
                Expr::Usize(digits) => Value::new(format!("{digits}usize")),
                Expr::Text(s) => Value::new(format!("{s:?}")),
                Expr::OwnedText(s) => Value::new(crate::aot::host::owned_text(s)),
                Expr::Name(n) => self.name(n, pos, scope)?,
                Expr::Move(n) if matches!(nodes, [(Expr::Move(_), _), (Expr::Match(_), _)]) => {
                    let v = scope.remove(*n)?;
                    if v.storage != Storage::OptionalHandle {
                        return None;
                    }
                    v
                }
                Expr::Closure(f) => {
                    stack.push(Operand::Closure(f));
                    continue;
                }
                Expr::Call {
                    name,
                    dotted,
                    arguments,
                    types,
                    ..
                } => {
                    let args = stack.split_off(stack.len().checked_sub(arguments.len())?);
                    if arguments.iter().any(|a| a.label.is_some()) {
                        return None;
                    }
                    if *dotted
                        && let Some((base, m)) = name.split_once("::")
                        && let Some(v) = scope.get(base).cloned()
                    {
                        self.method(m, pos, v, args, arguments, types, scope, fail)?
                    } else {
                        self.call(name, pos, args, arguments, scope, fail)?
                    }
                }
                Expr::Method {
                    name,
                    arguments,
                    types,
                    ..
                } => {
                    let args = stack.split_off(stack.len().checked_sub(arguments.len())?);
                    let recv = stack.pop()?.value()?;
                    if arguments.iter().any(|a| a.label.is_some()) {
                        return None;
                    }
                    self.method(name, pos, recv, args, arguments, types, scope, fail)?
                }
                Expr::Field(field) if field.bytes().all(|b| b.is_ascii_digit()) => {
                    let v = stack.pop()?.value()?;
                    Value::new(format!("{}.{field}", v.code))
                }
                Expr::Binary(op) => {
                    let b = stack.pop()?.value()?;
                    let a = stack.pop()?.value()?;
                    self.binary(pos, op, a, b, fail)?
                }
                Expr::Unary(Operator::Not) => {
                    Value::new(format!("!({})", stack.pop()?.value()?.code))
                }
                Expr::Range => {
                    let b = stack.pop()?.value()?;
                    let a = stack.pop()?.value()?;
                    Value::with(
                        format!("{}..{}", a.code, b.code),
                        Storage::Iterator(Box::new(Storage::Value)),
                    )
                }
                Expr::Index { range: false } => {
                    let b = stack.pop()?.value()?;
                    let a = stack.pop()?.value()?;
                    if let Storage::Array(width) = a.storage
                        && let Some(i) = b
                            .code
                            .strip_suffix("i64")
                            .and_then(|i| i.parse::<usize>().ok())
                        && i < width
                    {
                        stack.push(Operand::Value(Value::new(format!("{}[{i}]", a.code))));
                        continue;
                    }
                    if !matches!(
                        a.storage,
                        Storage::Slice | Storage::SliceMut | Storage::Vector | Storage::Array(_)
                    ) || !scope.values().any(|v| v.code == a.code)
                    {
                        return None;
                    }
                    let index = b.code.strip_suffix("i64")?.parse().ok()?;
                    *fail = true;
                    Value::new(self.checks.index(&a.code, index, pos))
                }
                Expr::For { element, body } => {
                    let v = stack.pop()?.value()?;
                    if let Storage::Chunks { slice, width } = &v.storage
                        && let Some(code) =
                            self.array_loop(element, body, scope, fail, slice, *width)
                    {
                        stack.push(Operand::Value(Value::new(code)));
                        continue;
                    }
                    let mut iterator = v.code;
                    let item = match v.storage {
                        Storage::Chunks { .. } => Storage::Slice,
                        Storage::Iterator(item) => *item,
                        Storage::EnumeratedMut => {
                            if !body
                                .first()
                                .and_then(|s| s.pattern.as_ref())
                                .is_some_and(|p| p.fields.first().is_some_and(|p| p.0 == "_"))
                            {
                                iterator.push_str(".map(|(i, value)| (i as i64, value))");
                            }
                            Storage::Pair(Box::new(Storage::Value), Box::new(Storage::ElementMut))
                        }
                        _ => return None,
                    };
                    let mut inner = scope.clone();
                    let (pattern, body) = self.pattern(element, body, &mut inner, item)?;
                    let body = self.block(body, &mut inner, fail, false)?.text;
                    Value::new(format!(
                        "for {pattern} in {iterator} {{\n{}}}",
                        indent(&body)
                    ))
                }
                Expr::If { yes, no } => {
                    let cond = stack.pop()?.value()?;
                    let yes = self.block(yes, &mut scope.clone(), fail, true)?;
                    let storage = yes.storage;
                    let yes = yes.text;
                    let mut code = format!("if {} {{\n{}}}", cond.code, indent(&yes));
                    if let Some(no) = no {
                        let no = self.block(no, &mut scope.clone(), fail, true)?;
                        if no.storage != storage {
                            return None;
                        }
                        let no = no.text;
                        write!(code, " else {{\n{}}}", indent(&no)).ok()?;
                    }
                    Value::with(code, storage)
                }
                Expr::Match(arms) => {
                    let input = stack.pop()?.value()?;
                    if input.storage != Storage::OptionalHandle
                        || !matches!(nodes, [(Expr::Move(_), _), (Expr::Match(_), _)])
                    {
                        return None;
                    }
                    let mut code = format!("match {} {{\n", input.code);
                    for a in arms {
                        let mut inner = scope.clone();
                        let pattern = match (a.variant.as_str(), a.bindings.as_slice()) {
                            ("Some", [n]) => {
                                let n = ident(n)?;
                                inner.insert(n.into(), Value::with(n, Storage::Handle));
                                format!("Some({n})")
                            }
                            ("None", []) => "None".into(),
                            _ => return None,
                        };
                        let [stmt] = a.body.as_slice() else {
                            return None;
                        };
                        if a.variant == "Some" {
                            let name = format!("{}::join", a.bindings[0]);
                            if !matches!(stmt.expression.as_slice(),[(Expr::Callee {..},_), (Expr::Call{name:actual,dotted:true,arguments,..},_)] if actual.as_ref()==name && arguments.is_empty())
                            {
                                return None;
                            }
                        } else if !matches!(stmt.expression.as_slice(),[(Expr::Name(n),_)] if n=="NULL")
                        {
                            return None;
                        }
                        let value = self.expression(&stmt.expression, &mut inner, fail)?;
                        writeln!(
                            code,
                            "    {}\n    {pattern} => {},",
                            self.comment(stmt.position()?),
                            value.code
                        )
                        .ok()?;
                    }
                    code.push('}');
                    Value::new(code)
                }
                Expr::Format {
                    plan,
                    slots,
                    count,
                    output,
                } => {
                    let fields = stack
                        .split_off(stack.len().checked_sub(*count)?)
                        .into_iter()
                        .map(|v| Some(format!(", {}", v.value()?.code)))
                        .collect::<Option<String>>()?;
                    let template = plan.template_with_slots(Some(slots));
                    let name = output.as_ref().map_or("format", |p| p.name());
                    Value::new(format!("std::{name}!({template:?}{fields})"))
                }
                Expr::Panic => {
                    let msg = stack.pop()?.value()?;
                    Value::new(if let Some(args) = msg.code.strip_prefix("std::format!") {
                        format!("panic!{args}")
                    } else {
                        format!("panic!(\"{{}}\", {})", msg.code)
                    })
                }
                _ => return None,
            };
            stack.push(Operand::Value(value));
        }
        if stack.len() != 1 {
            return None;
        }
        stack.pop()?.value()
    }

    fn name(&mut self, n: &str, pos: Position, scope: &Scope) -> Option<Value> {
        if let Some(v) = scope.get(n) {
            if matches!(v.storage, Storage::Handle | Storage::OptionalHandle) {
                return None;
            }
            return Some(v.clone());
        }
        match n {
            "NULL" => Some(Value::new("()")),
            "true" | "false" => Some(Value::new(n)),
            "None" if matches!(self.target(pos), Some(Target::Item(Item::Variant(..)))) => {
                Some(Value::with("None", Storage::OptionalHandle))
            }
            _ => {
                let (Item::Function(0, i), _) = self.project.direct(0, n)? else {
                    return None;
                };
                let f = &self.project.modules[0].file.functions[i];
                let fails = self.function(f, None)?;
                let n = ident(n)?;
                if fails && !self.fallible_callbacks {
                    return None;
                }
                let code = if fails || !self.fallible_callbacks {
                    n.into()
                } else {
                    let params = f
                        .parameters
                        .iter()
                        .map(|p| ident(p.name))
                        .collect::<Option<Vec<_>>>()?
                        .join(", ");
                    format!("|{params}| Ok({n}({params}))")
                };
                Some(Value::with(code, Storage::Callback))
            }
        }
    }

    pub(super) fn pattern(
        &self,
        n: &str,
        body: &'p [Statement<'a>],
        scope: &mut Scope,
        item: Storage,
    ) -> Option<(String, &'p [Statement<'a>])> {
        if n == "_" {
            return Some(("_".into(), body));
        }
        if let Some(n) = ident(n) {
            if scope.contains_key(n) {
                return None;
            }
            scope.insert(n.into(), Value::with(n, item));
            return Some((n.into(), body));
        }
        let (s, rest) = body.split_first()?;
        let pat = s.pattern.as_ref()?;
        if !matches!(s.expression.as_slice(),[(Expr::Name(name),_)] if name==n)
            || pat.constructor.is_some()
        {
            return None;
        }
        let Storage::Pair(a, b) = item else {
            return None;
        };
        if pat.fields.len() != 2 {
            return None;
        }
        let mut names = vec![];
        for ((n, _, by_ref), storage) in pat.fields.iter().zip([*a, *b]) {
            if *n != "_" {
                let name = ident(n)?;
                if *by_ref != (storage == Storage::ElementMut) || scope.contains_key(name) {
                    return None;
                }
                let code = if *by_ref {
                    format!("*{name}")
                } else {
                    name.into()
                };
                scope.insert(name.into(), Value::with(code, storage));
            }
            names.push(*n);
        }
        Some((format!("({})", names.join(", ")), rest))
    }

    // A private scalar operator can be inlined at several call sites. Prove the
    // divisor at every one, including tuple-field projections from constructors.
    fn positive_divisor(&self, pos: Position, op: &Operator) -> bool {
        fn nonzero(frame: &Checked, mut id: usize) -> bool {
            use crate::value::Value as Constant;
            let mut fields = Vec::new();
            loop {
                match &frame.steps[id].instruction {
                    Instruction::Alias(input) => id = *input,
                    Instruction::Apply(Operator::Field(name), args) => {
                        let Ty::Struct(s) = &frame.steps[args[0]].ty else {
                            return false;
                        };
                        let Some(i) = s.0.fields.iter().position(|f| f.name == *name) else {
                            return false;
                        };
                        fields.push(i);
                        id = args[0];
                    }
                    Instruction::Apply(Operator::Construct(_), args) => {
                        let Some(i) = fields.pop() else {
                            return false;
                        };
                        id = args[i];
                    }
                    Instruction::Literal(Constant::Usize(n)) => {
                        return fields.is_empty() && *n != 0;
                    }
                    _ => return false,
                }
            }
        }
        let mut found = false;
        for f in self.checked.frames() {
            for s in &f.steps {
                if s.source == self.project.modules[0].source
                    && s.pos == pos
                    && let Instruction::Apply(actual, args) = &s.instruction
                    && actual == op
                {
                    if !nonzero(f, args[1]) {
                        return false;
                    }
                    found = true;
                }
            }
        }
        found
    }

    fn binary(
        &mut self,
        pos: Position,
        op: &Operator,
        a: Value,
        b: Value,
        fail: &mut bool,
    ) -> Option<Value> {
        let symbol = match op {
            Operator::Add => "+",
            Operator::Mul => "*",
            Operator::Div => "/",
            Operator::Rem => "%",
            Operator::Eq => "==",
            Operator::Gt => ">",
            Operator::Lt => "<",
            _ => return None,
        };
        let ty = self.result(pos)?;
        if let Some(Target::Item(Item::TraitMethod(id, slot))) = self.target(pos) {
            let method = &self.project.trait_decl(id).methods[slot].function;
            let tr = self.project.trait_decl(id).name;
            if self.project.std_item(&["ops", tr, method.name], pos).ok()
                != Some(Item::TraitMethod(id, slot))
            {
                return None;
            }
            let [index] = self
                .project
                .matching(id, &ty, &[Some(ty.clone())], pos)
                .ok()?[..]
            else {
                return None;
            };
            let (owner, f) = self
                .project
                .function(self.project.instance(index).methods[slot]);
            if owner != 0
                || !self.sites(pos).all(|(frame, site)| {
                    frame.native_calls.iter().any(|call| {
                        call.caller == (0, pos)
                            && call.module == owner
                            && call.definition == f.pos
                            && call.output == site.value
                            && call.inputs.len() == 2
                            && call.inputs.iter().all(|id| frame.steps[*id].ty == ty)
                    })
                })
            {
                return None;
            }
            let kind = match (op, tr) {
                (Operator::Add, "Add") => "Add",
                (Operator::Mul, "Mul") => "Mul",
                (Operator::Div, "Div") => "Div",
                _ => return None,
            };
            let receiver = self.plain_type(&ty)?;
            let fails = self.function(f, Some((&format!("std::ops::{kind}"), &receiver)))?;
            *fail |= fails;
            let suffix = if fails { "?" } else { "" };
            return Some(Value::new(format!(
                "({} {symbol} {}){suffix}",
                a.code, b.code
            )));
        }
        if !self.sites(pos).all(|(f,s)| matches!(&f.steps[s.value].instruction, Instruction::Apply(actual,_) if actual==op)){return None;}
        let (a, b) = (a.code, b.code);
        if ty == Ty::Usize && matches!(op, Operator::Div | Operator::Rem) {
            if !self.positive_divisor(pos, op)
                && !b
                    .strip_suffix("usize")
                    .and_then(|s| s.parse::<usize>().ok())
                    .is_some_and(|n| n > 0)
            {
                let method = if *op == Operator::Rem {
                    "checked_rem"
                } else {
                    "checked_div"
                };
                let error = self.checks.error(Check::DivisionByZero, pos);
                *fail = true;
                return Some(Value::new(format!("{a}.{method}({b}).ok_or({error})?")));
            }
        } else if ty != Ty::F64 && ty != Ty::Bool {
            return None;
        }
        Some(Value::new(format!("({a} {symbol} {b})")))
    }
}
