use super::{ActiveCall, Call, Compiler, Instruction, Target, bind_arguments, named_constant};
use crate::{
    diagnostic::{Diagnostic, Position},
    modules::Item,
    parser::{self, Closure, Expr, Statement},
    value::{
        BoundName, ClosureBound, ClosureLayout, ClosureType, Code, Field, Operator, Ty, Value,
        Values,
    },
};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    rc::Rc,
    sync::Arc,
};

use super::Locals;

// Bindings created in a closure stay local. A nested closure can also be the
// only reader of an outer value, so walk its body with its parameters in scope.
fn free_in_block(
    stmts: &[Statement<'_>],
    bound: &mut HashSet<String>,
    free: &mut BTreeMap<(String, bool), Position>,
    visible: &dyn Fn(&str) -> bool,
) {
    for s in stmts {
        free_in_expr(&s.expression, bound, free, visible);
        free_in_expr(&s.destination, bound, free, visible);
        if let Some(pattern) = &s.pattern {
            bound.extend(
                pattern
                    .fields
                    .iter()
                    .filter(|(n, _, _)| *n != "_")
                    .map(|(n, _, _)| n.to_string()),
            );
        }
        if let Some((name, pos)) = s.binding {
            if s.binding_kind == parser::BindingKind::Update {
                if !bound.contains(name) {
                    free.entry((name.into(), false)).or_insert(pos);
                }
            } else {
                bound.insert(name.into());
            }
        }
    }
}

fn free_in_expr(
    expr: &[(Expr<'_>, Position)],
    bound: &mut HashSet<String>,
    free: &mut BTreeMap<(String, bool), Position>,
    visible: &dyn Fn(&str) -> bool,
) {
    for (node, pos) in expr {
        let name = match node {
            Expr::Move(name) => Some((*name, false)),
            Expr::Name(name) => Some((name.as_str(), false)),
            Expr::DottedName { name, .. } => Some((name.as_str(), true)),
            Expr::Callee { name, dotted } => Some((name.as_ref(), *dotted)),
            _ => None,
        };
        if let Some((path, dotted)) = name {
            let binding = if dotted {
                path.split("::").next().unwrap()
            } else {
                path
            };
            if !bound.contains(binding) {
                free.entry((path.to_owned(), dotted)).or_insert(*pos);
            }
            continue;
        }
        match node {
            #[cfg(feature = "ts")]
            Expr::TsCall { inputs, .. } => {
                for &name in inputs {
                    if !bound.contains(name) {
                        free.entry((name.into(), false)).or_insert(*pos);
                    }
                }
            }
            Expr::RustBlock { inputs, body, .. } => {
                for (name, _) in parser::rust_operands(inputs.as_deref(), body) {
                    if !bound.contains(name) && (inputs.is_some() || visible(name)) {
                        free.entry((name.into(), false)).or_insert(*pos);
                    }
                }
            }
            Expr::Match(arms) | Expr::Try { arms, .. } => {
                if let Expr::Try { body, .. } = node {
                    free_in_block(body, &mut bound.clone(), free, visible);
                }
                for arm in arms {
                    let mut scope = bound.clone();
                    scope.extend(arm.bindings.iter().map(|name| name.to_string()));
                    free_in_block(&arm.body, &mut scope, free, visible);
                }
            }
            Expr::Expand { input, .. } => {
                for expr in &input.expressions {
                    free_in_expr(expr, bound, free, visible);
                }
            }
            Expr::Closure(inner) => {
                for p in inner.parameters.iter().rev().take(inner.writable_captures) {
                    if !bound.contains(p.name) {
                        free.entry((p.name.into(), false)).or_insert(*pos);
                    }
                }
                let mut scope = bound.clone();
                scope.extend(inner.parameters.iter().map(|p| p.name.to_string()));
                free_in_block(&inner.body, &mut scope, free, visible);
            }
            Expr::ConstSelect { arms, .. } => {
                for (_, body) in arms {
                    free_in_block(body, &mut bound.clone(), free, visible);
                }
            }
            Expr::Logical { rhs, .. } => {
                free_in_expr(&rhs.expression, &mut bound.clone(), free, visible)
            }
            Expr::If { yes, no } => {
                free_in_block(yes, &mut bound.clone(), free, visible);
                if let Some(no) = no {
                    free_in_block(no, &mut bound.clone(), free, visible);
                }
            }
            Expr::For { element, body } | Expr::ConstFor { element, body, .. } => {
                let mut scope = bound.clone();
                scope.insert((*element).into());
                free_in_block(body, &mut scope, free, visible);
            }
            Expr::While { condition, body } => {
                free_in_expr(condition, bound, free, visible);
                free_in_block(body, &mut bound.clone(), free, visible);
            }
            _ => {}
        }
    }
}

pub(crate) fn captures(
    closure: &Closure<'_>,
    visible: &dyn Fn(&str) -> bool,
) -> BTreeMap<(String, bool), Position> {
    let mut bound = closure
        .parameters
        .iter()
        .map(|p| p.name.to_string())
        .collect();
    let mut free = BTreeMap::new();
    free_in_block(&closure.body, &mut bound, &mut free, visible);
    free
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn local_value(
        &mut self,
        module: usize,
        name: &str,
        names: &mut Locals,
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        if names.borrowing_closures.contains_key(name) {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                format!("call borrowing closure {name} directly in its defining scope"),
            ));
        }
        let id = if let Some(reference) = names.aliases.get(name) {
            self.read_reference(module, reference, names, pos)?
        } else if let Some(&id) = names.values.get(name) {
            id
        } else if names.pending_constants.contains(name) {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "const evaluation needs a fixed value for {name}. Use ordinary control flow or const for"
                ),
            ));
        } else if names.runtime_names.contains(name) {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("const evaluation cannot read runtime binding {name}"),
            ));
        } else {
            return Ok(None);
        };
        self.note_map_use(module, id, names, pos);
        self.read_owner(module, id, name, names, pos).map(Some)
    }

    pub(super) fn bind_borrowing_closure(
        &mut self,
        module: usize,
        name: &str,
        closure: &Rc<Closure<'a>>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        self.check_writable(name, pos)?;
        if names.location(name).is_some() || names.borrowing_closures.contains_key(name) {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "a borrowing closure needs a fresh local name",
            ));
        }
        let callback = self.borrowing_closure(module, closure, names, pos)?;
        names.borrowing_closures.insert(name.into(), callback);
        self.push(module, Instruction::Literal(Value::Null), pos)
    }

    pub(super) fn borrowing_closure(
        &mut self,
        module: usize,
        closure: &Rc<Closure<'a>>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<super::references::BorrowingClosure, Diagnostic> {
        let mut captures = Vec::new();
        for p in &closure.parameters[closure.parameters.len() - closure.writable_captures..] {
            let at = names
                .location(p.name)
                .ok_or_else(|| Diagnostic::new("NameError", pos, p.name))?;
            self.check_place_writable(&at, pos)?;
            let id = self.local_value(module, p.name, names, pos)?.unwrap();
            captures.push((p.name.to_owned(), at, self.steps[id].ty.clone()));
        }
        let mut loans = Vec::new();
        for (i, (_, place, ty)) in captures.iter().enumerate() {
            let key = format!("#callback:{}:{i}", self.steps.len());
            names.callback_sources.insert(key.clone(), place.clone());
            loans.push(Field {
                name: key,
                ty: ty.clone(),
            });
        }
        let value = self.make_closure(module, closure, names, pos, loans)?;

        Ok(super::references::BorrowingClosure { value, captures })
    }

    pub(super) fn call_borrowing_closure(
        &mut self,
        module: usize,
        closure: &super::references::BorrowingClosure,
        call: Call<'_>,
        mut ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let mut arguments = call.arguments.to_vec();
        let mut places = call.places.to_vec();
        for (name, place, ty) in &closure.captures {
            self.scope_access(place, true, names, call.pos)?;
            let id = self.read_reference(module, place, names, call.pos)?;
            self.require_type(Some(ty.clone()), id, call.pos, name)?;
            arguments.push(parser::Argument {
                label: Some(name),
                access: parser::Access::Mut,
            });
            places.push(names.borrow_input(place.clone()));
            ids.push(id);
        }
        self.invoke_closure(
            module,
            closure.value,
            Call {
                arguments: &arguments,
                places: &places,
                ..call
            },
            ids,
            names,
        )
    }

    pub(super) fn function_value(
        &mut self,
        module: usize,
        target: Target,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let (owner, code) = match target {
            Target::Item(Item::Function(owner, i)) => (
                owner,
                Code::Named(self.project.modules[owner].file.functions[i].name.into()),
            ),
            Target::Item(Item::TraitMethod(id, n)) => {
                let tr = self.project.trait_decl(id);
                (
                    id.owner,
                    Code::Named(format!("{}::{}", tr.name, tr.methods[n].function.name)),
                )
            }
            Target::Item(Item::Struct(owner, i)) => {
                self.project.check_public_fields(module, owner, i, None, pos)?;
                (owner, Code::Named(self.project.modules[owner].file.structs[i].name.into()))
            }
            Target::Item(Item::Variant(owner, i, v)) => {
                let e = &self.project.modules[owner].file.enums[i];
                (
                    owner,
                    Code::Named(format!("{}::{}", e.name, e.variants[v].0)),
                )
            }
            Target::Builtin(op) => (module, Code::Builtin(op)),
            _ => return Err(Diagnostic::new("TypeError", pos, "expected a function")),
        };
        let ty = ClosureType(Arc::new(ClosureLayout {
            module: self.project.modules[owner].identity.clone(),
            code,
            loans: vec![],
            captures: vec![],
            generics: vec![],
            bounds: vec![],
        }));
        self.push(
            module,
            Instruction::Literal(Value::Closure(ty, Values(vec![]))),
            pos,
        )
    }

    pub(super) fn closure_uses(&self, closure: &Closure<'_>) -> std::collections::BTreeSet<String> {
        let mut uses = std::collections::BTreeSet::new();
        self.assigned_in(&closure.body, &mut uses);
        if let Some(last) = closure.body.last()
            && last.binding.is_none()
            && !last.discards_value()
        {
            super::flow::moved_binding(&last.expression, &mut uses);
        }
        uses
    }

    fn consumes_capture(&self, closure: &Closure<'_>, ty: &ClosureType) -> bool {
        let consumed = self.closure_uses(closure);
        ty.0.captures.iter().any(|field| {
            self.moves_data(&field.ty)
                && consumed.contains(&super::ownership::flag(&field.name))
        })
    }

    pub(super) fn make_closure(
        &mut self,
        module: usize,
        closure: &Rc<Closure<'a>>,
        names: &mut Locals,
        pos: Position,
        loans: Vec<Field>,
    ) -> Result<usize, Diagnostic> {
        let free = captures(closure, &|name| {
            names.values.contains_key(name) || names.aliases.contains_key(name)
        });
        let mut captures = Vec::new();
        let mut values = Vec::new();
        let mut captured_names = HashSet::new();
        let mut borrowed = Vec::new();
        let consumed = self.closure_uses(closure);
        for ((path, dotted), at) in free {
            let name = match path.split_once("::") {
                Some((head, _))
                    if dotted && self.local_value(module, head, names, at)?.is_some() =>
                {
                    head.to_string()
                }
                _ => path,
            };
            if !captured_names.insert(name.clone()) {
                continue;
            }
            if named_constant(&name).is_some() {
                continue;
            }
            let id = if let Some(id) = self.local_value(module, &name, names, at)? {
                if closure.moving || consumed.contains(&super::ownership::flag(&name)) {
                    self.move_binding(module, &name, id, names, at)?
                } else {
                    if !self.steps[id].static_text && self.moves_data(&self.steps[id].ty)
                        && !matches!(self.steps[id].ty, Ty::Closure(_))
                        && let Some(input) = names.location(&name).and_then(|p| names.borrow_input(p))
                    {
                        borrowed.push((id, input));
                    }
                    id
                }
            } else {
                let target = self.target(module, &name, at)?;
                if target.is_none() && !self.named_methods(module, &name).is_empty() {
                    continue;
                }
                let target = target.ok_or_else(|| Diagnostic::new("NameError", at, &name))?;
                // Items use the closure's lexical module and imports.
                if matches!(
                    target,
                    Target::Builtin(_)
                        | Target::Item(
                            Item::Function(..)
                                | Item::RustFunction(_)
                                | Item::Struct(..)
                                | Item::TraitMethod(..)
                                | Item::Variant(..)
                        )
                ) {
                    continue;
                }
                self.function_value(module, target, at)?
            };
            if let Some(place) = names.location(&name) {
                self.scope_access(&place, false, names, at)?;
            }
            captures.push(Field {
                name,
                ty: self.steps[id].ty.clone(),
            });
            values.push(id);
        }
        let mut generics: Vec<_> = self
            .type_arguments
            .iter()
            .map(|(name, ty)| Field {
                name: name.clone(),
                ty: ty.clone(),
            })
            .collect();
        generics.sort_by(|a, b| a.name.cmp(&b.name));
        let mut bounds = Vec::new();
        if let Some(frame) = self.calls.last() {
            let captured = captures.iter().zip(&values).flat_map(|(field, id)| {
                frame
                    .receivers
                    .get(id)
                    .into_iter()
                    .flatten()
                    .map(move |(path, indices)| {
                        (
                            BoundName::Capture(field.name.clone()),
                            path.clone(),
                            indices,
                        )
                    })
            });
            let parameters = frame
                .type_bounds
                .iter()
                .map(|(name, ids)| (BoundName::Parameter(name.clone()), Vec::new(), ids));
            for (name, path, indices) in parameters.chain(captured) {
                bounds.push(ClosureBound {
                    name,
                    path,
                    traits: indices
                        .iter()
                        .map(|&i| self.project.trait_instance(i))
                        .collect(),
                });
            }
            bounds.sort_by(|a, b| (&a.name, &a.path).cmp(&(&b.name, &b.path)));
        }
        let ty = ClosureType(Arc::new(ClosureLayout {
            module: self.project.modules[module].identity.clone(),
            loans,
            code: Code::Lambda(closure.source.into(), closure.pos.line, closure.pos.column),
            captures,
            generics,
            bounds,
        }));
        #[cfg(feature = "ts")]
        if self.project.cfg.is_ts() && ty.0.captures.iter().zip(&values).any(|(field, &input)| {
            // A ref binding can have the same value type as an owned capture.
            // Retain its origin while the defining scope is still available.
            self.steps[input].borrowed_slice || self.steps[input].receiver_view
                || self.borrowed_parameter(&field.name)
                || names.aliases.get(&field.name).is_some_and(|place| {
                    // bind_scoped gives loop and pattern locals their own storage.
                    place.candidates().any(|p| {
                        !p.path.is_empty()
                            || !p.root.starts_with('#')
                            || p.root.split_once(':').map(|(_, n)| n) != Some(field.name.as_str())
                    })
                })
                || matches!(&field.ty, Ty::Closure(c) if self.project.borrowed_callbacks.borrow().contains(c))
        }) {
            self.project.borrowed_callbacks.borrow_mut().insert(ty.clone());
        }
        self.project.closures.borrow_mut().insert(
            (ty.0.module.clone(), ty.0.code.clone()),
            (closure.clone(), self.imports().map(Rc::from)),
        );
        let result = self.push(
            module,
            Instruction::Apply(Operator::Closure(ty), values),
            pos,
        )?;
        if !borrowed.is_empty() {
            let sources = borrowed
                .iter()
                .map(|(id, input)| (*id, Some(input), true))
                .collect::<Vec<_>>();
            self.track_native_loans(module, result, &sources, names, pos)?;
        }
        Ok(result)
    }

    #[cfg(feature = "ts")]
    pub(super) fn ts_callback(
        &mut self,
        ty: Ty,
        hint: Option<&Ty>,
        pos: Position,
        dynamic: bool,
    ) -> Result<crate::ts::callback::Body, Diagnostic> {
        let Ty::Closure(c) = &ty else { unreachable!() };
        let error = |message| Diagnostic::new("TypeError", pos, message);
        if self.project.borrowed_callbacks.borrow().contains(c) {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "TypeScript callbacks cannot retain borrowed captures",
            ));
        }
        if !c.0.loans.is_empty()
            || ty.carries_borrow()
            || ty.owns_resources()
            || ty.needs_statement_cleanup()
        {
            return Err(error(
                "TypeScript callbacks cannot retain loans or native resources",
            ));
        }
        let project = self.project;
        let owner = project
            .modules
            .iter()
            .position(|m| m.identity == c.0.module)
            .ok_or_else(|| error("unknown callback module"))?;
        let closure = project
            .closures
            .borrow()
            .get(&(c.0.module.clone(), c.0.code.clone()))
            .map(|(f, _)| f.clone());
        let mut once = false;
        let parameters = match (&c.0.code, &closure) {
            (Code::Lambda(..), Some(f)) => {
                if f.writable_captures != 0 {
                    return Err(error("TypeScript callbacks cannot write captured bindings"));
                }
                for field in &c.0.captures {
                    if self.moves_data(&field.ty) {
                        if !f.moving {
                            return Err(error(
                                "use move for a TypeScript callback with owned captures",
                            ));
                        }
                        if matches!(field.ty, Ty::Closure(_)) {
                            return Err(error(
                                "TypeScript callbacks cannot capture another closure with owned data",
                            ));
                        }
                    }
                }
                once = self.consumes_capture(f, c);
                &f.parameters
            }
            (Code::Named(name), _) => {
                let Some(Item::Function(m, i)) = project.resolve_item(owner, name, pos, None)?
                else {
                    return Err(error(
                        "expected a function or closure for a TypeScript callback",
                    ));
                };
                let f = &project.modules[m].file.functions[i];
                if f.is_async || f.return_origins.is_reference() || !f.contract.requires.is_empty()
                {
                    return Err(error(
                        "TypeScript callbacks require a synchronous function without references or requires",
                    ));
                }
                &f.parameters
            }
            _ => {
                return Err(error(
                    "expected a named function or closure for a TypeScript callback",
                ));
            }
        };
        let bindings =
            c.0.generics
                .iter()
                .map(|f| (f.name.clone(), f.ty.clone()))
                .collect();
        let mut params = vec![];
        for (i, p) in parameters.iter().enumerate() {
            if p.mutable || p.reference || p.default.is_some() {
                return Err(error(
                    "TypeScript callbacks require by-value arguments without defaults",
                ));
            }
            let t = if let Some(t) = hint.and_then(Ty::tuple_fields).and_then(|ts| ts.get(i)) {
                t.clone()
            } else {
                let name =
                    p.ty.as_ref()
                        .ok_or_else(|| error("annotate exported callback parameters"))?;
                project.bound_type(owner, name, &bindings, None, pos)?
            };
            crate::ts::callback::check_value(project, &t, pos, dynamic)?;
            params.push((t, parser::Access::Read));
        }
        let (program, output, effects) = self.callback_body(owner, ty, &params, pos, false)?;
        if !effects.0.is_empty() {
            return Err(Diagnostic::new(
                "EffectError",
                pos,
                "TypeScript callback has unhandled errors",
            ));
        }
        crate::ts::callback::check_value(project, &output, pos, dynamic)?;
        Ok(crate::ts::callback::Body {
            program,
            inputs: params.into_iter().map(|(t, _)| t).collect(),
            output,
            once,
        })
    }

    pub(super) fn invoke(
        &mut self,
        caller: usize,
        value: usize,
        call: Call<'_>,
        ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        self.check_owner_arguments(caller, &ids, call, names)?;
        #[cfg(feature = "compiler")]
        if self.steps[value].ty.graph_inputs(true).is_some() {
            call.check_read_arguments()?;
            if !call.types.is_empty() || call.arguments.iter().enumerate().any(|(i,a)|
                a.label.is_some() && !(a.label == Some("stream") && i + 1 == ids.len())) {
                return Err(Diagnostic::new("ArgumentError", call.pos,
                    "compiled graph expects positional tensor inputs and an optional final stream"));
            }
            if call.arguments.last().is_some_and(|a| a.label == Some("stream")) {
                self.check_stream(*ids.last().unwrap(), call.pos)?;
            } else if ids.last().is_some_and(|&id| self.steps[id].ty.is_cuda_stream()) {
                return Err(Diagnostic::new("ArgumentError", call.pos, "use stream = for a CUDA stream"));
            }
            let mut args = vec![value];
            args.extend(ids);
            if let super::simt::Context::Capture { node, .. } = &mut self.simt {
                // Opaque TensorIR calls occupy a graph version even though
                // only SIMT and Tile emit device access certificates.
                *node += 1;
            }
            return self.push(caller, Instruction::Apply(
                Operator::Tensor(crate::value::TensorOp::Execute), args), call.pos);
        }
        let callable = self.project.callable;
        let bounded = self
            .calls
            .last()
            .and_then(|frame| frame.receivers.get(&value))
            .and_then(|paths| paths.get(&[][..]))
            .is_some_and(|indices| {
                indices
                    .iter()
                    .any(|&i| Some(self.project.instance(i).trait_id) == callable)
            });
        if matches!(self.steps[value].ty, Ty::Closure(_)) && !bounded {
            if let Some(callback) = self.bound_callback(value, names, call.pos)? {
                return self.call_borrowing_closure(caller, &callback, call, ids, names);
            }
            return self.invoke_closure(caller, value, call, ids, names);
        }
        let Some(id) = callable else {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                format!("{} is not callable", call.name),
            ));
        };
        let mut arguments = vec![parser::Argument::default()];
        arguments.extend_from_slice(call.arguments);
        let mut places = vec![None];
        places.extend_from_slice(call.places);
        let mut operands = vec![value];
        operands.extend(ids);
        self.dispatch(
            caller,
            Call {
                name: "call",
                places: &places,
                arguments: &arguments,
                ..call
            },
            operands,
            Some((id, 0)),
            None,
            names,
        )
    }

    pub(super) fn invoke_closure(
        &mut self,
        caller: usize,
        value: usize,
        call: Call<'_>,
        ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let trace = if self.project.record_native_calls
            && let Ty::Closure(c) = &self.steps[value].ty
            && let Some((f, _)) = self
                .project
                .closures
                .borrow()
                .get(&(c.0.module.clone(), c.0.code.clone()))
            && let Some(owner) = self
                .project
                .modules
                .iter()
                .position(|m| m.owned && m.identity == c.0.module)
        {
            Some((
                owner,
                f.pos,
                f.parameters.iter().map(|p| p.name).collect::<Vec<_>>(),
            ))
        } else {
            None
        };
        let trace = trace.and_then(|(owner, pos, params)| {
            super::bind_arguments(call.name, &params, call.arguments, &ids, call.pos)
                .ok()
                .map(|inputs| (owner, pos, inputs))
        });
        let parent = self.inline_site.take();
        self.inline_site = Some(std::rc::Rc::new(super::InlineSite {
            file: self.project.modules[caller].source.clone(),
            artifact_file: self.project.modules[caller].artifact_source.clone(),
            pos: call.pos,
            #[cfg(feature = "compiler")]
            device_function: self.on_device().then(|| call.name.into()),
            parent: parent.clone(),
        }));
        let result = self.closure_body(caller, value, call, ids, names);
        self.inline_site = parent;
        let output = result?;
        if let Some((owner, definition, inputs)) = trace {
            self.native_calls.push(super::NativeCall {
                caller: (caller, call.pos),
                module: owner,
                definition,
                reference_target: None,
                inputs,
                output,
            });
        }
        Ok(output)
    }

    fn closure_body(
        &mut self,
        caller: usize,
        value: usize,
        call: Call<'_>,
        ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let Ty::Closure(ty) = self.steps[value].ty.clone() else {
            unreachable!("closure implementation")
        };
        for &id in std::iter::once(&value).chain(&ids) {
            self.note_map_use(caller, id, names, call.pos);
        }
        let owner = self
            .project
            .modules
            .iter()
            .position(|m| m.identity == ty.0.module)
            .ok_or_else(|| {
                Diagnostic::new(
                    "ModuleError",
                    call.pos,
                    format!("unknown defining module {}", ty.0.module),
                )
            })?;
        match &ty.0.code {
            #[cfg(feature = "ts")]
            Code::TsCallback(params, result) => {
                let expected = params.tuple_fields().expect("checked callback signature");
                call.check_read_arguments()?;
                if ids.len() != expected.len()
                    || !call.types.is_empty()
                    || call.arguments.iter().any(|a| a.label.is_some())
                {
                    return Err(Diagnostic::new(
                        "ArgumentError",
                        call.pos,
                        "TypeScript callback expects positional arguments",
                    ));
                }
                if !self.panic_allowed() {
                    return Err(Diagnostic::new(
                        "EffectError",
                        call.pos,
                        "calling a TypeScript callback requires #[panic]",
                    ));
                }
                for (id, t) in ids.iter().zip(expected) {
                    self.require_type(Some(t.clone()), *id, call.pos, call.name)?;
                    self.require_owned_slice(caller, *id, call.pos)?;
                }
                let target = crate::ts::Call {
                    target: crate::ts::Target::Callback,
                    names: vec![],
                    callbacks: BTreeMap::new(),
                };
                let args = std::iter::once(value).chain(ids).collect();
                let id = self.step(
                    caller,
                    Instruction::TsCall(Rc::new(target), args),
                    result.clone(),
                    call.pos,
                );
                self.source_site(caller, call.pos, id, None);
                return Ok(id);
            }
            Code::Named(name) => {
                let target = self.project.resolve_item(owner, name, call.pos, None)?;
                return self.call(
                    caller,
                    target.map(Target::Item),
                    Call { name, ..call },
                    ids,
                    names,
                );
            }
            Code::Builtin(op) => {
                return self.call(caller, Some(Target::Builtin(op.clone())), call, ids, names);
            }
            Code::Lambda(..) => {}
        };
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                "closures do not take explicit type arguments",
            ));
        }
        let key = (ty.0.module.clone(), ty.0.code.clone());
        let (closure, imports) = self
            .project
            .closures
            .borrow()
            .get(&key)
            .cloned()
            .ok_or_else(|| {
                Diagnostic::new("CompileError", call.pos, "missing closure definition")
            })?;
        let doc_scope = imports.is_some();
        // Moving a value into the environment still permits multiple reads.
        // Only a call that moves it out of the environment consumes the closure.
        if names.values.get(call.name) == Some(&value) && self.consumes_capture(&closure, &ty) {
            self.set_owner_flag(caller, call.name, false, names, call.pos)?;
        }
        let params: Vec<_> = closure.parameters.iter().map(|p| p.name).collect();
        let ids = bind_arguments(call.name, &params, call.arguments, &ids, call.pos)?;
        for (p, &id) in closure.parameters.iter().zip(&ids) {
            if !p.reference && !p.mutable {
                self.require_owned_slice(caller, id, call.pos)?;
            }
        }
        let scope_body = self.scope_body(&ids);
        let mut writes =
            self.mutable_arguments(caller, call, &params, &closure.parameters, &ids, names)?;
        if self.calls.len() >= 64 {
            return Err(Diagnostic::new(
                "CompileError",
                call.pos,
                "closure call nested too deeply",
            ));
        }
        let mut locals = Locals {
            maps: self.call_map_scope(names),
            ..Default::default()
        };
        writes.extend(self.entry_arguments(caller, &ids, names, &mut locals, call.pos)?);
        writes.extend(self.entry_arguments(caller, &[value], names, &mut locals, call.pos)?);
        if closure.parameters.iter().any(|p| p.reference || p.mutable) {
            let actual = self.argument_locations(call, &params)?;
            for ((p, &id), input) in closure.parameters.iter().zip(&ids).zip(actual) {
                if p.reference || p.mutable {
                    self.map_parameter(
                        &mut locals,
                        p.name,
                        id,
                        input.as_ref(),
                        names,
                        (caller, call.pos),
                    )?;
                }
            }
        }
        for (i, field) in ty.0.captures.iter().enumerate() {
            let id = self.push(
                owner,
                Instruction::Apply(Operator::Capture(i), vec![value]),
                closure.pos,
            )?;
            if self.thread_depth > 0
                && self.calls.is_empty()
                && closure.moving
                && self.steps[id].ty.owns_resources()
            {
                self.own_capture(id);
            }
            locals.values.insert(field.name.clone(), id);
        }
        let generics =
            ty.0.generics
                .iter()
                .map(|f| (f.name.clone(), f.ty.clone()))
                .collect();
        let annotation = |t| {
            self.project
                .bound_type(owner, t, &generics, None, closure.pos)
        };
        let mut type_bounds = HashMap::new();
        let mut receivers = HashMap::new();
        for bound in &ty.0.bounds {
            let indices = bound
                .traits
                .iter()
                .map(|t| self.project.find_instance(t, call.pos))
                .collect::<Result<Vec<_>, _>>()?;
            match &bound.name {
                BoundName::Parameter(name) => {
                    type_bounds.insert(name.clone(), indices);
                }
                BoundName::Capture(name) => {
                    receivers
                        .entry(locals.values[name])
                        .or_insert_with(crate::modules::ReceiverBounds::new)
                        .insert(bound.path.clone(), indices);
                }
            }
        }
        let scope = super::bound_scope(&type_bounds);
        let mut inputs = HashSet::new();
        for (p, mut id) in closure.parameters.iter().zip(ids) {
            let (name, hint) = (p.name, &p.ty);
            if !type_bounds.is_empty() && !inputs.insert(id) {
                id = self.push(owner, Instruction::Alias(id), closure.pos)?;
            }
            if let Some(ty) = hint {
                let bounds = self.project.receiver_bounds(owner, ty, &scope, call.pos)?;
                if !bounds.is_empty() {
                    receivers.insert(id, bounds);
                }
            }
            let expected = hint.as_ref().map(annotation).transpose()?;
            self.require_type(expected, id, call.pos, name)?;
            if name != "_" {
                locals.values.insert(name.into(), id);
            }
        }
        let expected = closure.returns.as_ref().map(annotation).transpose()?;
        let outer = std::mem::replace(&mut self.type_arguments, generics);
        self.calls.push(ActiveCall {
            test_entry: None,
            catch_index: expected
                .as_ref()
                .is_some_and(|ty| self.returns_index_error(ty, call.pos)),
            can_raise: expected
                .as_ref()
                .is_some_and(|ty| self.is_std_result(ty, call.pos)),
            first_step: self.steps.len(),
            first_bound: self.ranges.len(),
            result_exits: vec![],
            returns: vec![],
            owner_depth: self.owner_depth(),
            doc_scope,
            function: None,
            allowed: None,
            readonly: closure
                .parameters
                .iter()
                .filter(|p| !p.mutable)
                .map(|p| p.name.to_owned())
                .chain(ty.0.captures.iter().map(|f| f.name.clone()))
                .collect(),
            callbacks: vec![ty],
            type_bounds,
            receivers,
        });
        let outer_place = std::mem::take(&mut self.want_place);
        self.enter_owner_scope();
        self.bind_owners(owner, locals.values.values().copied(), call.pos)?;
        let result = self.block(owner, closure.body.iter(), &mut locals);
        self.want_place = outer_place;
        let result = result.and_then(|out| self.join_returns(owner, out, &mut locals, &writes, closure.pos));
        let result = result.and_then(|out| {
            let out = if self.panic_exit() && !self.calls.last().unwrap().result_exits.is_empty() {
                Some(self.normal_after_exit(owner, expected.as_ref(), closure.pos))
            } else {
                out
            };
            self.join_result_exits(
                owner,
                out,
                &mut locals,
                &writes,
                expected.as_ref(),
                closure.pos,
            )
        });
        if self.panic_exit() {
            self.calls.pop();
            self.type_arguments = outer;
            self.pop_owner_scope();
            result?;
            return Ok(self.diverging_value(owner, expected, closure.pos));
        }
        if scope_body && result.is_ok() {
            writes.extend(self.close_scope(owner, &mut locals, call.pos)?);
        }
        self.calls.pop();
        self.type_arguments = outer;
        let result = match result? {
            Some(id) => id,
            None => self.push(owner, Instruction::Literal(Value::Null), closure.pos)?,
        };
        self.check_callback_escape(&self.steps[result].ty, names, call.pos)?;
        let keep = writes
            .iter()
            .map(|(name, _, _)| (name.clone(), locals.values[name]))
            .collect::<Vec<_>>();
        self.leave_owner_scope(owner, Some(result), &keep, &locals, call.pos)?;
        self.pop_owner_scope();
        self.require_type(expected, result, closure.pos, "closure return")?;
        self.require_owner(result, call.pos, caller);
        self.track_temporary(caller, result, call.pos)?;
        self.write_arguments(caller, &writes, &locals, names, call.pos)?;
        self.note_map_use(caller, result, names, call.pos);
        self.value_result(caller, result, call.pos)
    }
}

#[cfg(feature = "ts")]
pub(crate) fn export_callback(
    project: &crate::modules::Project<'_>,
    ty: Ty,
    pos: Position,
    allow_panic: bool,
) -> Result<crate::ts::callback::Body, Diagnostic> {
    let mut compiler = Compiler::new(project);
    compiler.script_panic = allow_panic;
    compiler.ts_callback(ty, None, pos, false)
}

/// Check a callable's concrete signature using symbolic arguments. None of the
/// resulting instructions are added to the user's executing function.
impl Compiler<'_, '_> {
    pub(super) fn refine_callable(
        &mut self,
        owner: usize,
        receiver: &Ty,
        args: &mut [Ty],
        bindings: &mut HashMap<String, Ty>,
        declared: Option<&[usize]>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if declared.is_none() && !receiver.has_inference() && !args.iter().any(Ty::has_inference) {
            return Ok(());
        }
        let [input, output] = args else {
            unreachable!("call signature")
        };
        // A closure with a known input can supply its result through normal
        // impl lookup. A partially typed signature also needs the caller's variables.
        let infer_result =
            !receiver.has_inference() && !input.has_inference() && matches!(output, Ty::Infer(_));
        if declared.is_none() && matches!(receiver, Ty::Closure(_)) && !infer_result {
            if self.declared_effects.is_some() {
                return Ok(());
            }
            // Only concrete constraints on the caller's variables escape the probe.
            let mut variables = self.inferred.clone();
            callable_signature(
                self.project,
                owner,
                receiver,
                input,
                Some(output),
                pos,
                Some(&mut variables),
            )?;
            for (i, known) in variables.into_iter().enumerate() {
                if let Some(ty) = known {
                    self.constrain_types(&Ty::Infer(i), &ty, pos, "callable signature")?;
                }
            }
        } else {
            let project = self.project;
            let indices = match declared {
                Some(indices) => indices.to_vec(),
                None => {
                    let hints = args
                        .iter()
                        .map(|t| (!t.has_inference()).then(|| t.clone()))
                        .collect::<Vec<_>>();
                    project.matching(
                        project.callable.expect("Callable bound"),
                        receiver,
                        &hints,
                        pos,
                    )?
                }
            };
            let candidates: Vec<_> = indices
                .into_iter()
                .map(|i| project.instance(i))
                .filter(|item| {
                    Some(item.trait_id) == project.callable
                        && item.receiver == *receiver
                        && args
                            .iter()
                            .zip(&item.arguments)
                            .all(|(hint, ty)| crate::modules::matches_type_hint(hint, ty))
                })
                .collect();
            match candidates.as_slice() {
                [] if declared.is_some() => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "no declared callable signature matches these arguments",
                    ));
                }
                [] => return Ok(()),
                [item] => {
                    for (hint, ty) in args.iter().zip(&item.arguments) {
                        self.constrain_types(hint, ty, pos, "callable signature")?;
                    }
                }
                _ => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "ambiguous callable signature; add a type annotation",
                    ));
                }
            }
        }
        for ty in args.iter_mut().chain(bindings.values_mut()) {
            *ty = self.resolve_inference(ty, pos)?;
        }
        Ok(())
    }
}

pub(crate) fn callable_signature(
    project: &crate::modules::Project<'_>,
    owner: usize,
    closure: &Ty,
    input: &Ty,
    output: Option<&Ty>,
    pos: Position,
    variables: Option<&mut [Option<Ty>]>,
) -> Result<(Ty, crate::value::ErrorSet), Diagnostic> {
    if variables.is_none()
        && (closure.has_inference()
            || input.has_inference()
            || output.is_some_and(Ty::has_inference))
    {
        return Err(Diagnostic::new(
            "TypeError",
            pos,
            "cannot infer callable signature; add a type annotation",
        ));
    }
    let saved_imports = if let Ty::Closure(c) = closure {
        project
            .closures
            .borrow()
            .get(&(c.0.module.clone(), c.0.code.clone()))
            .and_then(|(_, imports)| imports.clone())
    } else {
        None
    };
    let ((signature, inferred), _) = super::functions::check(project, |compiler| {
        if let Some(variables) = &variables {
            compiler.inferred = variables.to_vec();
        }
        compiler.doc_imports = saved_imports.as_deref();
        #[cfg(feature = "ts")]
        if project.cfg.is_ts() {
            // This probe has no caller. Check panic permission when the function
            // is invoked or the callback is materialized by its host binding.
            compiler.script_panic = true;
        }
        compiler.declared_effects = Some(Default::default());
        let function = compiler.parameter(owner, closure.clone(), pos);
        let mut locals = Locals::default();
        let mut ids = Vec::new();
        let mut arguments = Vec::new();
        let mut places = Vec::new();
        for (i, ty) in input
            .tuple_fields()
            .expect("call signature")
            .iter()
            .enumerate()
        {
            let input = crate::value::RecordType::mutable_input(ty);
            let id = compiler.parameter(owner, input.map_or(ty, |(item, _)| item).clone(), pos);
            let name = format!("#arg{i}");
            locals.values.insert(name.clone(), id);
            ids.push(id);
            arguments.push(parser::Argument {
                access: if input.is_some() {
                    parser::Access::Mut
                } else {
                    parser::Access::Read
                },
                label: None,
            });
            places.push(locals.borrow_input(super::LocalReference::binding(&name)));
        }
        let call = Call {
            places: &places,
            name: "call",
            arguments: &arguments,
            types: &[],
            pos,
        };
        let mut loans = Vec::new();
        closure.callback_loans(&mut loans);
        for loan in loans {
            let id = compiler.parameter(owner, loan.ty, pos);
            locals.values.insert(loan.name.clone(), id);
            locals.callback_sources.insert(loan.name.clone(), super::LocalReference::binding(&loan.name));
        }
        let result = if let Some(bound) = compiler.bound_callback(function, &locals, pos)? {
            compiler.call_borrowing_closure(owner, &bound, call, ids, &mut locals)?
        } else {
            compiler.invoke_closure(owner, function, call, ids, &mut locals)?
        };
        compiler.require_type(output.cloned(), result, pos, "callable result")?;
        compiler.verify_storage_borrows()?;
        let result_type = compiler.steps[result].ty.clone();
        if result_type.has_inference() || compiler.steps[result].empty_group.is_some() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "cannot infer callable result type",
            ));
        }
        let errors = compiler.inferred_effects()?;
        let mut inferred = Vec::new();
        if let Some(variables) = &variables {
            for i in 0..variables.len() {
                let ty = compiler.resolve_inference(&Ty::Infer(i), pos)?;
                inferred.push((!ty.has_inference()).then_some(ty));
            }
        }
        Ok(((result_type, errors), inferred))
    })?;
    if let Some(variables) = variables {
        variables.clone_from_slice(&inferred);
    }
    Ok(signature)
}
