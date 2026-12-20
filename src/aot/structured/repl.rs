//! Emit the new statements only. The prefix is used to reconstruct the
//! emitter's checked lexical scope, never to reconstruct runtime values.
use super::*;
#[cfg(feature = "compiler")]
use rust_repl::{Declaration, PreparedCell, Session};
#[cfg(feature = "compiler")]
use std::collections::BTreeSet;
#[cfg(feature = "compiler")]
mod table;

#[cfg(feature = "compiler")]
pub(crate) enum Preview {
    Debug,
    Vector,
    VectorResult,
    Text,
    Summary(String),
    Table(String),
    TableResult(String),
    Query,
}

#[cfg(feature = "compiler")]
impl Preview {
    fn for_type(project: &Project<'_>, ty: &Ty) -> Self {
        if let Some(preview) = table::preview(project, ty) {
            return preview;
        }
        if matches!(ty, Ty::Vector(_)) {
            return Self::Vector;
        }
        if let Some(Item::Struct(owner, index)) = project.nominal_item(ty)
            && project.is_standard(owner)
        {
            let module = &project.modules[owner];
            let name = module.file.structs[index].name;
            if matches!(
                (module.name.as_str(), name),
                ("std.python.json", "Value")
                    | ("std.python.datetime", "Date" | "DateTime" | "Time")
            ) {
                return Self::Text;
            }
        }
        if let Ok(Item::Trait(id)) = project.std_item(&["iter", "Iterator"], Position::START)
            && project
                .candidates(id, ty, None, Position::START)
                .is_ok_and(|v| !v.is_empty())
        {
            return Self::Summary(format!("{ty:?}"));
        }
        Self::Debug
    }

    // Apply after :time has saved its result. A suppressed result (:load,
    // :timeit) needs no formatting, and an iterator must never be advanced.
    pub(crate) fn apply(self, cell: &mut PreparedCell, rows: usize, cols: usize) {
        let Some(expr) = &mut cell.expression else {
            return;
        };
        *expr = match self {
            Self::Debug => return,
            Self::Vector => format!("airr_host_std::repl::Vector(&({expr}))"),
            Self::VectorResult => {
                format!("({expr}).as_ref().map(|v| airr_host_std::repl::Vector(v.as_slice()))")
            }
            Self::Text => format!("airr_host_std::repl::Text(&({expr}).r#text)"),
            Self::Query => format!(
                r#"airr_host_std::repl::Text(&format!("Query (lazy, steps={{}})", (&({expr})).1.as_slice().len()))"#
            ),
            Self::Table(ref columns) | Self::TableResult(ref columns) => {
                let index = cell.parameters.len();
                cell.parameters.extend([rows as u64, cols as u64]);
                let code = &mut cell.statements;
                if matches!(self, Self::TableResult(_)) {
                    // Display the borrowed Result without propagating errors or
                    // rolling back earlier statements in this cell.
                    writeln!(code, "match &({expr}) {{ Ok(__repl_ok) =>").unwrap();
                    table::record(code, "", "__repl_ok", columns, Some(index));
                    code.push_str(
                        "Err(e) => __repl_store.display(&::std::result::Result::<(), _>::Err(e)), }\n",
                    );
                } else {
                    table::record(code, "", expr, columns, Some(index));
                }
                cell.expression = None;
                return;
            }
            Self::Summary(name) => {
                format!("{{ let _ = &({expr}); airr_host_std::repl::Text({name:?}) }}")
            }
        };
    }
}

#[cfg(feature = "compiler")]
pub(crate) fn repl_cell(
    project: &Project<'_>,
    program: &Checked,
    prior: usize,
    published: usize,
    imported_records: &mut BTreeSet<String>,
    moved: &BTreeSet<String>,
    session: &Session,
    locate: &MapSourceLocation<'_>,
) -> Option<(PreparedCell, Preview)> {
    let body = &project.modules[0].file.script.statements;
    let (prefix, current) = body.split_at_checked(prior)?;
    let definitions = Definitions::default();
    let files = DiagnosticFiles::default();
    let diagnostics = RuntimeDiagnostics {
        files: &files,
        messages: RefCell::default(),
        locate: Some(locate),
    };
    let mut cell = session.cell();
    let types =
        super::super::directory::Types::repl(&project.modules[0].file, published, &mut cell.items);
    let mut emit = Emitter::new(project, program, 0, &definitions, &diagnostics, body);
    emit.module_types = Some(&types);
    let mut scope = Scope::new();
    emit.block(prefix, &mut scope, false, false, false)?;
    // The AOT emitter borrows plain literals until it sees a later write.
    // Promote an earlier literal to owned storage at the first such write.
    let mut promoted = BTreeSet::new();
    for (name, binding) in &scope {
        if matches!(binding, Binding::Value(Ty::String))
            && session.binding_type(name) == Some("&'static str")
        {
            writeln!(cell.statements, "let mut {name} = {name}.to_owned();").ok()?;
            promoted.insert(name.clone());
        }
    }
    let mut statements = current;
    let tail = current.split_last().and_then(|(last, rest)| {
        if last.binding.is_some() || !last.destination.is_empty() || last.pattern.is_some() {
            return None;
        }
        statements = rest;
        Some(last)
    });
    let (code, _, fallible) = emit.block(statements, &mut scope, false, false, false)?;
    cell.statements.push_str(&code);
    let mut can_fail = fallible;
    let mut preview = Preview::Debug;
    if let Some(last) = tail {
        let match_value = matches!(last.expression.last(), Some((Expr::Match(_), _)));
        match emit.expression(&last.expression, &scope, match_value, false)? {
            Operand::Cursor(cursor) | Operand::CursorPlace(cursor) => {
                can_fail |= cursor.create_fallible;
                preview = Preview::Summary(format!("Iterator<{:?}>", cursor.item));
                cell.expression = Some(cursor.code);
            }
            operand => {
                let value = operand.value()?;
                can_fail |= value.fallible;
                preview = Preview::for_type(project, &value.ty);
                cell.expression = Some(value.code);
            }
        }
    }
    for name in moved {
        if session.has_binding(name) {
            // Moving an input into a fallible closure would also lose it
            // when an earlier operation fails. Require separate submissions.
            if can_fail {
                return None;
            }
            cell.consumed.insert(name.clone());
        }
    }
    let mut seen = BTreeSet::new();
    for s in current {
        if s.pattern.is_some() || s.reference {
            return None;
        }
        let Some((name, _)) = s.binding else { continue };
        if name == "_"
            || moved.contains(name)
            || (session.has_binding(name) && !promoted.contains(name))
            || !seen.insert(name)
        {
            continue;
        }
        if name.starts_with("__repl_") {
            return None;
        }
        let rust_type = match scope.get(name)? {
            Binding::StaticText => "&'static str".to_owned(),
            Binding::Cursor {
                stored_type: Some(ty),
                ..
            } => ty.clone(),
            Binding::Value(ty) if !matches!(ty, Ty::Future(_) | Ty::Closure(_)) => {
                emit.rust_type(ty)?
            }
            _ => return None,
        };
        cell.outputs.push(Declaration {
            name: ident(name)?.into(),
            mutable: s.binding_kind != BindingKind::Let,
            rust_type: Some(rust_type),
        });
    }
    for (alias, item) in &project.modules[0].libraries {
        if let Item::RustCrate(id) = item {
            let internal = project.rust.dependency_alias(*id)?;
            // A direct import may also be a package's private dependency.
            // Its qualified re-export is already accessible to the cell.
            if alias != internal && !internal.contains("::") {
                writeln!(cell.preamble, "extern crate {alias} as {internal};").ok()?;
            }
        }
    }
    // Helpers belong to this particular instantiation of the checked script.
    // They never become persistent Rust user imports.
    cell.preamble
        .push_str("mod __airr_helpers {\nuse super::*;\n");
    for (name, declaration) in definitions.imported_records.into_inner() {
        if imported_records.insert(name) {
            cell.items.push_str(&declaration);
        }
    }
    let items = definitions.items.into_inner();
    if items.contains_key("@OverflowError") {
        cell.preamble.push_str(r#"
            impl std::fmt::Display for OverflowError {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(self.0) }
            }
            impl std::error::Error for OverflowError {}
        "#);
    }
    for (helper, _) in items.into_values().flatten() {
        cell.preamble.push_str(&helper);
        cell.preamble.push('\n');
    }
    cell.preamble
        .push_str("}\nuse __airr_helpers::*;\nmod errors {\n");
    for (name, message) in diagnostics.messages.into_inner() {
        writeln!(
            cell.preamble,
            "pub(super) const {name}: &str = {message:?};"
        )
        .ok()?;
    }
    cell.preamble.push_str("}\n");
    files.emit(&mut cell.preamble);
    for part in [&mut cell.preamble, &mut cell.statements]
        .into_iter()
        .chain(cell.expression.iter_mut())
    {
        if part.contains('\0') {
            crate::aot::emit_rust_blocks(part, program).ok()?;
        }
    }
    Some((cell, preview))
}

/// Reuse the script backend for package calls without a source-shaped Rust
/// equivalent. The compiler checks the retained history, but only the new body
/// is callable. Its arguments and results are owned by the session worker.
#[cfg(feature = "compiler")]
pub(crate) fn package_cell(
    project: &Project<'_>,
    prior: usize,
    scope: &crate::check::ReplScope,
    published: &mut BTreeSet<String>,
    session: &Session,
    mut code: &str,
    location: &dyn Fn(usize) -> (String, usize),
) -> Result<Option<(PreparedCell, Preview)>, Diagnostic> {
    use super::super::host;
    let current = &project.modules[0].file.script.statements[prior..];
    if !project
        .modules
        .iter()
        .enumerate()
        .any(|(i, m)| !m.owned && !project.is_standard(i))
        || current.iter().any(|s| s.reference || s.pattern.is_some())
    {
        return Ok(None);
    }
    let mut used = BTreeSet::new();
    while !code.is_empty() {
        let before = code;
        if airr_lexer::next_kind(&mut code) == airr_lexer::Kind::Name {
            let name = &before[..before.len() - code.len()];
            if session.has_binding(name) {
                used.insert(name);
            }
        }
    }
    let mut inputs = Vec::new();
    let mut consumed = BTreeSet::new();
    for name in scope.moved.iter().filter(|n| session.has_binding(n)) {
        // Only a checked propagation from a retained table result can move
        // through this path. The call receives a clone of the worker slot.
        let [statement] = current else {
            return Ok(None);
        };
        if !matches!(&statement.expression[..],
            [(Expr::Name(n), _), (Expr::Propagate, _), ..] if n == name)
            || !matches!(
                table::preview(project, &scope.types[name]),
                Some(Preview::TableResult(_))
            )
        {
            return Ok(None);
        }
        consumed.insert(name.clone());
    }
    let mut args = vec![
        "&::std::cell::Cell::new(0)".to_owned(),
        "&__repl_store.parameters".to_owned(),
    ];
    for &name in &used {
        let Some(ty) = scope.types.get(name) else {
            return Ok(None);
        };
        let stored = session.binding_type(name);
        let arg = match ty {
            Ty::Vector(_) if stored.is_some_and(|s| s.starts_with("Vec<")) => {
                format!("airr_std::ScalarVector::from_vec({name}.clone())")
            }
            Ty::String if stored == Some("&'static str") => format!("{name}.to_owned()"),
            _ if host::rust_type(ty).as_deref() == stored => format!("{name}.clone()"),
            _ => return Ok(None),
        };
        args.push(arg);
        inputs.push((name, ty));
    }
    let Some((mut program, outputs, tail)) =
        crate::check::repl_body(project, prior, &inputs, scope)?
    else {
        return Ok(None);
    };
    fn remap(program: &mut Checked, location: &dyn Fn(usize) -> (String, usize)) {
        for step in &mut program.steps {
            if &*step.source == "<repl>" {
                let (source, line) = location(step.pos.line);
                step.source = source.into();
                step.artifact_source = step.source.clone();
                step.pos.line = line;
            }
        }
        for body in program.functions.iter_mut().chain(&mut program.workers) {
            remap(body, location);
        }
    }
    remap(&mut program, location);
    let mut cell = session.cell();
    cell.consumed_on_success = consumed;
    cell.inputs = Some(used.into_iter().map(str::to_owned).collect());
    cell.preamble = host::source_with_items(
        &program,
        true,
        false,
        project,
        &mut BTreeSet::new(),
        Some((&mut cell.items, published, &mut cell.parameters)),
    )?;
    // Embedded Rust can read external files or expand a stateful macro.
    cell.reusable = !program.frames().flat_map(|frame| &frame.steps).any(|step| {
        matches!(&step.instruction, crate::check::Instruction::RustCall(f, _) if f.body.is_some())
    });
    super::super::emit_rust_blocks(&mut cell.preamble, &program).map_err(Diagnostic::compiler)?;
    let call = format!("program({})?", args.join(", "));
    if !outputs.is_empty() || tail.is_none() {
        writeln!(cell.statements, "let __repl_out = {call};").unwrap();
    }
    for (i, name) in outputs.iter().enumerate() {
        if ident(name).is_none() || name.starts_with("__repl_") {
            return Ok(None);
        }
        let ty = &scope.types[name];
        let Some(rust_type) = host::rust_type(ty) else {
            return Ok(None);
        };
        let mut local = name.as_str();
        if session.has_binding(name) {
            if session.binding_type(name) != Some(rust_type.as_str()) {
                return Ok(None);
            }
            writeln!(cell.statements, "{name} = __repl_out.{i};").unwrap();
        } else {
            let mutable = current.iter().any(|s| {
                s.binding.is_some_and(|(n, _)| n == name) && s.binding_kind != BindingKind::Let
            });
            let declaration = Declaration {
                name: name.clone(),
                mutable,
                rust_type: Some(rust_type),
            };
            // A single table binding has no tail referring to its source
            // name. The frontend maps its schema back to the public name.
            if cell.reusable && scope.slot.as_ref().is_some_and(|s| s.name == *name) {
                local = "__repl_table_output";
                cell.bind_output(local, declaration);
            } else {
                cell.outputs.push(declaration);
            }
            writeln!(cell.statements, "let {local} = __repl_out.{i};").unwrap();
        }
        if let Some(Preview::Table(columns)) = table::preview(project, ty) {
            table::record(&mut cell.statements, local, local, &columns, None);
        }
    }
    let mut preview = Preview::Debug;
    if let Some(ty) = tail {
        let expr = if outputs.is_empty() {
            format!("{call}.0")
        } else {
            format!("__repl_out.{}", outputs.len())
        };
        let result = project.result_items(&ty, Position::START);
        // repl_body returns a placeholder for bare records and Results.
        // Read their live binding after any preceding statements have run.
        let expr = if (result.is_some() || matches!(&ty, Ty::Struct(s) if !s.is_tuple()))
            && let [(Expr::Name(name), _)] = current.last().unwrap().expression.as_slice()
        {
            if outputs.is_empty() && current.len() > 1 {
                writeln!(cell.statements, "let _ = {call};").unwrap();
            }
            name.to_string()
        } else {
            expr
        };
        cell.expression = Some(match ty {
            Ty::Enum(_) if result.is_some() => {
                preview = if matches!(result, Some((Ty::Vector(_), _))) {
                    Preview::VectorResult
                } else {
                    table::preview(project, &ty).unwrap_or(Preview::Debug)
                };
                expr
            }
            Ty::Vector(_) => {
                preview = Preview::Vector;
                format!("({expr}).into_vec()")
            }
            Ty::Struct(ref s) if !s.is_tuple() => {
                preview = table::preview(project, &ty)
                    .unwrap_or_else(|| Preview::Summary(format!("{ty:?}")));
                expr
            }
            _ => expr,
        });
    }
    Ok(Some((cell, preview)))
}

impl<'p, 'a> Emitter<'p, 'a> {
    // Imported records live in the session. Their checked method bodies are
    // specialized per cell, just like ordinary function calls.
    pub(super) fn imported_method(
        &self,
        id: crate::modules::FunctionId,
        step: &Step,
        receiver: Operand<'p, 'a>,
        args: Vec<Operand<'p, 'a>>,
        labels: &[Option<&str>],
        repeated: bool,
    ) -> Option<Operand<'p, 'a>> {
        let (module, f) = self.project.function(id);
        if self.project.is_standard(module) {
            match self.project.modules[module].name.as_str() {
                "std.compat.queues" => return compat_queues::method(f.name, step, receiver, args),
                "std.python.random" => return self.python_random_method(f, step, receiver, args, labels),
                "std.python.collections" => return self.python_collection_method(f, step, receiver, args),
                _ => (),
            }
        }
        let (first, rest) = f.parameters.split_first()?;
        if module == 0
            || !(first.reference || first.mutable)
            || f.is_generic()
            || f.is_async
            || f.returns.is_none()
            || f.raises.is_some()
            || f.return_origins.is_reference()
            || rest.len() != args.len()
        {
            return None;
        }
        let recv = receiver.value()?;
        let record = self.rust_type(&recv.ty)?;
        if !self
            .definitions
            .imported_records
            .borrow()
            .contains_key(&record)
        {
            return None;
        }
        let name = format!("{record}_{}", ident(f.name)?);
        let mut inputs = vec![recv.ty];
        let borrow = if first.mutable { "&mut " } else { "&" };
        let mut codes = vec![format!("{borrow}({})", recv.code)];
        let mut fallible = recv.fallible;
        for ((operand, param), label) in args.into_iter().zip(rest).zip(labels) {
            if param.mutable || label.is_some_and(|s| s != param.name) {
                return None;
            }
            let mut arg = if param.reference { operand.length_input()? } else { operand.value()? };
            if param.reference {
                arg.code = format!("&({})", arg.code);
            } else if arg.local && arg.ty == Ty::String {
                arg.code = format!("{}.clone()", arg.receiver());
            } else if !self.can_consume(&arg, repeated) {
                return None;
            }
            fallible |= arg.fallible;
            inputs.push(arg.ty);
            codes.push(arg.code);
        }
        let done = self.definitions.items.borrow().get(&name).cloned();
        let may_fail = if let Some(done) = done {
            done?.1
        } else {
            self.definitions
                .items
                .borrow_mut()
                .insert(name.clone(), None);
            let mut emit = Emitter::new(
                self.project,
                self.checked,
                module,
                self.definitions,
                self.diagnostics,
                &f.body,
            );
            emit.module_types = self.module_types;
            let (code, fail) = emit.function(&name, Some(f), &inputs, &f.body, &step.ty, true)?;
            self.definitions
                .items
                .borrow_mut()
                .insert(name.clone(), Some((code, fail)));
            fail
        };
        let suffix = if may_fail { "?" } else { "" };
        // A free function would borrow a mutable receiver before evaluating
        // its arguments. For a local receiver, keep method-call ordering
        // and allow reads such as h.update(h.digest()).
        let code = if first.mutable && codes.len() > 1 && ident(&recv.code).is_some() {
            let slot = if recv.code == "__airr_args" { "__airr_params" } else { "__airr_args" };
            let values = codes[1..].join(", ");
            let fields = (0..codes.len() - 1).map(|i| format!("{slot}.{i}")).collect::<Vec<_>>();
            format!("match ({values},) {{ {slot} => {name}({}, {}){suffix} }}", codes[0], fields.join(", "))
        } else {
            format!("{name}({}){suffix}", codes.join(", "))
        };
        Some(Operand::Value(Value {
            code,
            ty: step.ty.clone(),
            fallible: fallible || may_fail,
            local: false,
        }))
    }
}

impl Emitter<'_, '_> {
    /// Keep a dependency's owned records distinct from same-named local
    /// records. A module's numeric index can change when a cell adds imports.
    pub(super) fn imported_record(&self, record: &crate::value::RecordType) -> Option<String> {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let layout = &record.0;
        if layout.module == self.project.modules[0].identity
            || layout.fields.is_empty()
        {
            return None;
        }
        let module = self
            .project
            .modules
            .iter()
            .find(|module| module.identity == layout.module)?;
        if !layout.arguments.is_empty() && module.name != "std.python.collections" {
            return None;
        }
        let decl = module
            .file
            .structs
            .iter()
            .find(|r| r.name == layout.name && !r.positional)?;
        let mut fields = Vec::new();
        let mut debug = String::new();
        for field in &layout.fields {
            if !matches!(field.ty, Ty::String | Ty::I64 | Ty::Bool | Ty::F64 | Ty::Vector(Element::U8))
                && !matches!(field.ty, Ty::RustObject(kind) if kind.is_python_adapter()) {
                return None;
            }
            let key = &field.name;
            fields.push(format!("pub r#{key}: {}", self.rust_type(&field.ty)?));
            write!(debug, ".field({key:?}, &self.r#{key})").ok()?;
        }
        let mut hash = DefaultHasher::new();
        (&module.identity, &fields).hash(&mut hash);
        let name = format!("__AirrRecord{:016x}{}", hash.finish(), ident(decl.name)?);
        let declaration = format!(
            "#[derive(Clone)]\npub struct {name} {{ {} }}\n\
             impl std::fmt::Debug for {name} {{\n\
                 fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{\n\
                     f.debug_struct({:?}){debug}.finish()\n\
                 }}\n\
             }}\n",
            fields.join(", "),
            decl.name
        );
        self.definitions
            .imported_records
            .borrow_mut()
            .insert(name.clone(), declaration);
        Some(name)
    }
}
