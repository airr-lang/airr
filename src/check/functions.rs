use super::{
    ActiveCall, Argument, Call, Checked, Compiler, Diagnostic, FunctionId, Locals, Project, Ty,
};
use crate::value::{ErrorSet, FunctionCall, Operator};
use indexmap::IndexMap;

mod effects;
#[cfg(feature = "ts")]
pub(super) fn pure_callback(program: &Checked) -> bool {
    use super::{Instruction, Operator, Terminator};
    !program.blocks.iter().any(|b| matches!(b.end, Some(Terminator::Panic(_))))
        && program.steps.iter().all(|s| s.analysis_only || match &s.instruction {
            Instruction::BlockArgument(_) | Instruction::Alias(_) | Instruction::Literal(_) => true,
            Instruction::Apply(op, _) => matches!(op, Operator::Capture(_)) || effects::local(op, false),
            Instruction::RustCall(..) | Instruction::TsCall(..) => false,
        })
}
mod outline;
pub(super) use outline::Outlines;

// Keep setup and test-body instances distinct so a setup failure cannot satisfy
// a test's expected-error attribute. Indices stay stable when another cycle is found.
#[derive(Default)]
pub(super) struct Functions(IndexMap<(FunctionId, bool), FunctionCall>);

fn frame_value(ty: &Ty) -> bool {
    match ty {
        Ty::I64
        | Ty::Usize
        | Ty::Char
        | Ty::BigInt
        | Ty::Nat
        | Ty::RustNumber(_)
        | Ty::U8
        | Ty::Bool
        | Ty::String
        | Ty::ByteView
        | Ty::Null
        | Ty::F64 => true,
        Ty::Struct(s)
            if s.is_borrow()
                && matches!(&s.0.arguments[0], Ty::Struct(rec) if rec.0.module != "<builtin>") =>
        {
            true
        }
        Ty::Enum(e) => e.0.variants.iter().flat_map(|v| &v.fields).all(frame_value),
        Ty::Struct(s) if s.0.module != "<builtin>" && s.arena_element().is_none() => {
            s.0.fields.iter().all(|f| frame_value(&f.ty))
        }
        _ => ty
            .tuple_fields()
            .is_some_and(|fields| fields.iter().all(frame_value)),
    }
}

impl Functions {
    pub(super) fn register_call(
        &mut self,
        id: FunctionId,
        test_body: bool,
        inputs: Vec<Ty>,
        output: Ty,
    ) -> FunctionCall {
        let index = self.0.len();
        self.0
            .entry((id, test_body))
            .or_insert_with(|| FunctionCall {
                index,
                inputs,
                output,
                errors: Default::default(),
            })
            .clone()
    }

    pub(super) fn call(&self, id: FunctionId, test_body: bool) -> Option<FunctionCall> {
        self.0.get(&(id, test_body)).cloned()
    }

    pub(super) fn discover(
        &mut self,
        project: &Project<'_>,
        cycle: &[ActiveCall],
        test_body: bool,
    ) -> Result<(), Diagnostic> {
        let mut group = Vec::new();
        for frame in cycle {
            let Some(id @ FunctionId::Free(owner, _)) = frame.function else {
                return Ok(());
            };
            let (_, function) = project.function(id);
            let Some(result) = &function.returns else {
                return Ok(());
            };
            if function.is_generic() || function.return_origins.is_reference() {
                return Ok(());
            }
            let resolve = |ty| project.resolve_type(owner, ty, function.pos, None);
            let mut inputs = Vec::with_capacity(function.parameters.len());
            for parameter in &function.parameters {
                let Some(ty) = &parameter.ty else {
                    return Ok(());
                };
                if parameter.mutable {
                    return Ok(());
                }
                inputs.push(resolve(ty)?);
            }
            let success = resolve(result)?;
            // Recursive frames have no writeback slots. Their bodies are checked
            // with shared inputs, and a borrowed result must carry its own source.
            if function.parameters.iter().any(|p| p.reference) && success.carries_borrow() {
                return Ok(());
            }
            let (declared, _) = project.raise_contract(
                owner,
                function.raises.as_deref().unwrap_or_default(),
                &Default::default(),
                function.pos,
            )?;
            let output = if function.infer_raises || declared.is_some() {
                let error = if let Some((_, ty)) = declared {
                    ty
                } else {
                    project.resolve_type(
                        owner,
                        &crate::parser::TypeName::Named("std::convert::Infallible".into()),
                        function.pos,
                        None,
                    )?
                };
                project.result_type(success, error, function.pos)?
            } else {
                success
            };
            // These values can cross a recursive frame without exporting a loan or owner.
            if !inputs.iter().chain([&output]).all(frame_value) {
                return Ok(());
            }
            group.push((id, inputs, output));
        }
        for (id, inputs, output) in group {
            let index = self.0.len();
            self.0
                .entry((id, test_body))
                .or_insert_with(|| FunctionCall {
                    index,
                    inputs,
                    output,
                    errors: ErrorSet(vec![]),
                });
        }
        Ok(())
    }

    fn bodies(&mut self, project: &Project<'_>) -> Result<Vec<Checked>, Diagnostic> {
        // A recursive call uses its declared or inferred error contract. Recheck
        // the group until errors propagated around every cycle stop changing.
        loop {
            let count = self.0.len();
            let mut changed = false;
            let mut first_error = None;
            let mut bodies = Vec::with_capacity(count);
            for index in 0..count {
                let (&(id, test_body), signature) = self.0.get_index(index).unwrap();
                let inputs = signature.inputs.clone();
                let mut compiler = Compiler::new(project);
                compiler.functions = std::mem::take(self);
                compiler.defining = Some(id);
                compiler.async_entry = project.function(id).1.is_async;
                compiler.test_body = test_body;
                let result = compiler.check_function_body(id, &inputs, false);
                *self = compiler.functions;
                if self.0.len() != count {
                    changed = true;
                    break;
                }
                // A caller can precede its callee in the table. Until the
                // callee's body is checked, its provisional success type may
                // still lack the Result wrapper implied by raises or !.
                let (body, errors) = match result {
                    Ok(checked) => checked,
                    Err(error) => {
                        first_error.get_or_insert(error);
                        continue;
                    }
                };
                let signature = &mut self.0[index];
                let output = &body.steps[body.outputs[0]].ty;
                if signature.errors != errors || &signature.output != output {
                    signature.errors = errors;
                    signature.output = output.clone();
                    changed = true;
                }
                bodies.push(body);
            }
            if !changed {
                if let Some(error) = first_error {
                    return Err(error);
                }
                return Ok(bodies);
            }
        }
    }
}

impl Compiler<'_, '_> {
    pub(super) fn caller_places(
        &self,
        function: &crate::parser::Function<'_>,
        ids: &[usize],
    ) -> (Locals, Vec<Option<super::BorrowInput>>) {
        // Shared inputs belong to the external caller. Keep their storage live
        // through the return so a loan inside an enum can cross this boundary.
        let mut caller = Locals::default();
        let places: Vec<_> = function
            .parameters
            .iter()
            .zip(ids)
            .map(|(p, &id)| {
                if !p.reference && !p.mutable {
                    return None;
                }
                caller.values.insert(p.name.into(), id);
                let mut place = super::LocalReference::binding(p.name);
                if p.reference && self.steps[id].ty == Ty::String {
                    place.paths[0]
                        .path
                        .push(super::references::Projection::BorrowedStr {
                            source: id,
                            value: id,
                        });
                }
                caller.borrow_input(place)
            })
            .collect();
        (caller, places)
    }

    pub(super) fn check_function_body(
        &mut self,
        id: FunctionId,
        inputs: &[Ty],
        native_helper: bool,
    ) -> Result<(Checked, ErrorSet), Diagnostic> {
        let (owner, function) = self.project.function(id);
        let pos = function.pos;
        self.declared_effects = Some(Default::default());
        let ids: Vec<_> = inputs
            .iter()
            .map(|ty| self.parameter(owner, ty.clone(), pos))
            .collect();
        #[cfg(any(feature = "ts", feature = "cpp-codegen"))]
        if self.project.cfg.keep_binding_names() {
            for (p, &id) in function.parameters.iter().zip(&ids) {
                self.steps[id].binding_name = Some(p.name.into());
            }
        }
        let (mut caller, places) = self.caller_places(function, &ids);
        if native_helper {
            // These shared handles belong to the caller. Register them outside
            // the callee's first scope so leaving it cannot release the inputs.
            self.bind_owners(owner, ids.iter().copied(), pos)?;
        }
        let mut arguments = vec![Argument::default(); inputs.len()];
        if function.tile || self.on_device() {
            for (arg, param) in arguments.iter_mut().zip(&function.parameters) {
                if param.mutable {
                    arg.access = crate::parser::Access::Mut;
                }
            }
        }
        let call = Call {
            name: function.name,
            arguments: &arguments,
            places: &places,
            types: &[],
            pos,
        };
        self.checking_body = Some(id);
        // A logical task has no physical thread parameters. Only its
        // internal entry receives the extent and guards inactive lanes.
        #[cfg(feature = "compiler")]
        let parallel_exit = if self.simt == super::simt::Context::Parallel {
            let output = function.parameters.iter().position(|p| p.mutable)
                .expect("checked parallel output");
            Some(self.parallel_guard(owner, pos, inputs[output].clone())?)
        } else {
            None
        };
        let result = self
            .call_function(owner, id, None, call, ids, &mut caller)
            .map_err(|e| e.in_file(&self.project.modules[owner].source))?;
        #[cfg(feature = "compiler")]
        let result = if let Some(exit) = parallel_exit {
            self.parallel_exit(owner, pos, result, exit)?
        } else {
            result
        };
        // Only native helpers get independent Rust stacks of opaque handles.
        // Recursive and async calls still use the seed resource runtime.
        if let Some(step) = self.steps.iter().find(|step| {
            matches!(
                &step.instruction,
                super::Instruction::Apply(
                    Operator::Thread(_) | Operator::BoxNew(_) | Operator::CloneBox(_),
                    _
                )
            ) || (!native_helper
                && matches!(
                    step.instruction,
                    super::Instruction::Apply(Operator::Owners(_), _)
                ))
                || (step.ty.owns_resources() && !(native_helper && outline::native_value(&step.ty)))
        }) {
            return Err(Diagnostic::new(
                "CompileError",
                step.pos,
                if function.is_async {
                    "owned resources across an async call require per-call resource scopes"
                } else {
                    "recursive function needs per-call resource scopes"
                },
            )
            .in_file(&step.source));
        }
        let errors = self.inferred_effects()?;
        let setup = if self.test_body { 0 } else { self.steps.len() };
        let body = self.finish(result, setup, &caller)?;
        Ok((body, errors))
    }
}

/// A concrete declaration has a contract even if the script never calls it.
/// Generic and unannotated parameters are checked at instantiation.
pub(crate) fn validate_declarations(
    project: &Project<'_>,
    dropped: &[(usize, String)],
    exporting_module: bool,
) -> Result<(), Diagnostic> {
    for (owner, module) in project.modules.iter().enumerate() {
        // Only successful lexical checks of immutable dependency sources are
        // reusable. Type resolution and call checking still use this project.
        if module.bindings_checked.as_ref().is_some_and(|done| done.get()) {
            continue;
        }
        super::bindings::Bindings::new(project, owner, &[])
            .script(
                &module.file.script.statements,
                if owner == 0 { dropped } else { &[] },
            )
            .map_err(|error| error.in_file(&module.source))?;
        let file = &module.file;
        let methods = file
            .implementations
            .iter()
            .flat_map(|i| &i.methods)
            .chain(file.inherent.iter().flat_map(|i| &i.methods));
        let defaults = file
            .traits
            .iter()
            .flat_map(|t| &t.methods)
            .map(|m| &m.function);
        for function in file.functions.iter().chain(methods).chain(defaults) {
            // An unused generic body may never be instantiated. Catch a
            // leftover preview hole even then, respecting real plan functions.
            #[cfg(feature = "compiler")]
            if function.is_generic()
                && crate::plan::placeholder(function)
                && !function.parameters.iter().any(|p| p.name == "plan")
                && project
                    .resolve_item(owner, "plan", function.pos, None)?
                    .is_none()
            {
                return Err(Diagnostic::new(
                    "NameError",
                    function.pos,
                    "replace plan() with an implementation or use 'airr plan' to preview",
                )
                .in_file(&module.source));
            }
            super::bindings::Bindings::new(project, owner, &function.parameters)
                .with_constants(&function.const_parameters)
                .statements(&function.body)
                .map_err(|error| error.in_file(&module.source))?;
        }
        if let Some(done) = &module.bindings_checked {
            done.set(true);
        }
    }
    let free = project
        .modules
        .iter()
        .enumerate()
        .flat_map(|(owner, module)| {
            let inherent = module
                .file
                .inherent
                .iter()
                .enumerate()
                .filter(move |(_, block)| module.owned && block.generics.is_empty())
                .flat_map(move |(i, block)| {
                    (0..block.methods.len()).map(move |slot| FunctionId::Inherent(owner, i, slot))
                });
            (0..module.file.functions.len())
                .filter(move |&index| {
                    let f = &module.file.functions[index];
                    module.owned || f.no_alloc || f.pure
                })
                .map(move |index| FunctionId::Free(owner, index))
                .chain(inherent)
                .map(|id| (id, None))
        });
    let methods = project
        .declared_methods()
        .into_iter()
        .map(|(function, method)| (function, Some(method)));
    #[cfg(feature = "analysis")]
    let mut editor = project.hints.as_ref().zip(project.workspace).and_then(|(hints, inputs)| {
        let mut memo = inputs.editor_memo.take()?;
        memo.prepare(project);
        Some((hints, inputs, memo))
    });
    for (definition, method) in free.chain(methods) {
        let (owner, function) = project.function(definition);
        // module_source checks every root export with its actual host inputs
        // before publishing any Rust. Keep the lexical checks above and check
        // all other concrete bodies here, including unused private helpers.
        if exporting_module
            && matches!(definition, FunctionId::Free(0, _))
            && function.is_module_export()
            && !function.no_alloc
            && !function.pure
        {
            continue;
        }
        if function.tile
            || function.is_generic()
            || function
                .parameters
                .iter()
                .any(|p| p.ty.is_none() && !(method.is_some() && p.name == "self"))
        {
            if function.no_alloc || function.pure {
                return Err(Diagnostic::new(
                    "EffectError",
                    function.pos,
                    "cannot verify effects without concrete parameter types and known callees (including comparators)",
                ).in_file(&project.modules[owner].source));
            }
            continue;
        }
        let pos = function.pos;
        let instance = method.map(|(index, _)| project.instance(index));
        let mut bindings = std::collections::HashMap::new();
        project.bind_proof_types(owner, function, None, &mut bindings)?;
        if let Some(block) = project.inherent_block(definition) {
            let ty = project.resolve_type(owner, &block.receiver, pos, None)?;
            bindings.insert("Self".into(), ty);
        }
        let mut types = Vec::new();
        for parameter in &function.parameters {
            let ty = match (&instance, parameter.ty.as_ref()) {
                (Some(item), _) if parameter.name == "self" => item.receiver.clone(),
                (Some(item), Some(annotation)) => {
                    project.bound_type(owner, annotation, &item.types, None, pos)?
                }
                (None, Some(annotation)) => {
                    project.bound_type(owner, annotation, &bindings, None, pos)?
                }
                _ => unreachable!("checked concrete parameter"),
            };
            types.push(ty);
        }
        let check_body = || check(project, |compiler| {
            #[cfg(feature = "compiler")]
            {
                compiler.simt = super::simt::Context::Declaration;
            }
            compiler.script_panic = function.allow_panic;
            compiler.const_eval = function.const_only;
            if types.first().is_some_and(super::constants::is_proof_handle) {
                compiler.symbolic_hypotheses(owner, pos);
            }
            if function.is_async {
                compiler.defining = Some(definition);
                compiler.async_entry = true;
            }
            let mut locals = Locals::default();
            let mut ids = Vec::new();
            let mut places = Vec::new();
            let mut arguments = Vec::new();
            for (p, ty) in function.parameters.iter().zip(&types) {
                let id = compiler.parameter(owner, ty.clone(), pos);
                locals.bind_scoped(p.name, id);
                places.push(
                    locals
                        .location(p.name)
                        .and_then(|place| locals.borrow_input(place)),
                );
                arguments.push(Argument {
                    label: None,
                    access: if p.mutable {
                        crate::parser::Access::Mut
                    } else {
                        crate::parser::Access::Read
                    },
                });
                ids.push(id);
            }
            compiler.checking_body = Some(definition);
            let result = compiler.call_function(
                owner,
                definition,
                method,
                Call {
                    name: function.name,
                    arguments: &arguments,
                    places: &places,
                    types: &[],
                    pos,
                },
                ids,
                &mut locals,
            );
            // A const selector may need the actual argument. Check the
            // prefix now and the selected arm at each concrete invocation.
            if function.const_only
                && matches!(&result, Err(e) if e.kind == super::constants::DEFERRED)
            {
                super::constants::validate_steps(&compiler.steps)?;
                return Ok(());
            }
            let result = result?;
            compiler.verify_markers()?;
            if function.const_only {
                super::constants::validate_steps(&compiler.steps)?;
            }
            // A returned vector projection can go stale even in an unused,
            // synchronous function with no native handles.
            compiler.verify_storage_borrows()?;
            if function.is_async
                || compiler.has_native_loans()
                || types
                    .iter()
                    .any(|ty| matches!(ty, Ty::Struct(record) if record.rust_path().is_some()))
            {
                compiler.verify_map_borrows()?;
            }
            compiler.verify_unwraps()?;
            if function.no_alloc || function.pure {
                compiler.verify_effect_guarantees(function, result)?;
            }
            if function.is_async {
                compiler.verify_ownership()?;
            }
            if compiler.steps.iter().any(|s| s.allocation_bound) {
                // This declaration may never be called. Check its vector
                // transfers with abstract borrowed inputs even in that case.
                compiler.finish(result, 0, &locals)?;
            }
            Ok(())
        }).map(|_| ());
        #[cfg(feature = "analysis")]
        let result = match &mut editor {
            Some((hints, _, memo)) if matches!(definition, FunctionId::Free(0, _)) =>
                memo.check(hints, pos, check_body),
            _ => check_body(),
        };
        #[cfg(not(feature = "analysis"))]
        let result = check_body();
        result.map_err(|e| e.in_file(&project.modules[owner].source))?;
        if (function.no_alloc || function.pure)
            && (project.cfg.resource_report || project.cfg.vc_report)
        {
            project.contracts.borrow_mut().record_effects(function);
        }
    }
    #[cfg(feature = "analysis")]
    if let Some((_, inputs, memo)) = editor {
        inputs.editor_memo.replace(Some(memo));
    }
    Ok(())
}

// The seed still specializes acyclic calls at their use sites. When the checker
// first closes a cycle, retry it with independent, checked function definitions.
pub(super) fn check<'p, 'a, T>(
    project: &'p Project<'a>,
    mut build: impl FnMut(&mut Compiler<'p, 'a>) -> Result<T, Diagnostic>,
) -> Result<(T, Vec<Checked>), Diagnostic> {
    let mut functions = Functions::default();
    let mut bodies = Vec::new();
    loop {
        let count = functions.0.len();
        let mut compiler = Compiler::new(project);
        compiler.functions = functions;
        let result = build(&mut compiler);
        functions = compiler.functions;
        if functions.0.len() == count {
            return Ok((result?, bodies));
        }
        bodies = functions.bodies(project)?;
    }
}

pub(super) fn program<'p, 'a>(
    project: &'p Project<'a>,
    mut build: impl FnMut(&mut Compiler<'p, 'a>) -> Result<Option<Checked>, Diagnostic>,
) -> Result<Option<Checked>, Diagnostic> {
    let mut outlines = None;
    let (mut checked, bodies) = check(project, |compiler| {
        let result = build(compiler)?;
        outlines = compiler.outlines.take();
        Ok(result)
    })?;
    if let Some(program) = &mut checked {
        #[cfg(feature = "cpp-codegen")]
        if project.cfg.cpp_debug
            && bodies.is_empty()
            && program.workers.is_empty()
            && let Some(debug) = cpp_frames(project, program, &mut build)
        {
            return Ok(Some(debug));
        }
        if bodies.is_empty()
            && program.workers.is_empty()
            && !program.is_async
            && let Some(outlines) = outlines
            && let Some(compact) = outlines.rebuild(project, build)
        {
            return Ok(Some(compact));
        }
        program.functions = bodies;
    }
    Ok(checked)
}

// Keep real call frames for ordinary by-value functions in a C++ debug
// build. First check the original program with all caller facts, including
// preconditions. Only use the separate bodies if they and their caller also
// check independently. Generics, loans and writebacks stay specialized.
#[cfg(feature = "cpp-codegen")]
fn cpp_frames<'p, 'a>(
    project: &'p Project<'a>,
    program: &Checked,
    build: &mut impl FnMut(&mut Compiler<'p, 'a>) -> Result<Option<Checked>, Diagnostic>,
) -> Option<Checked> {
    let mut functions = Functions::default();
    for call in &program.native_calls {
        let module = &project.modules[call.module];
        let Some((index, f)) = module.file.functions.iter().enumerate()
            .find(|(_, f)| f.pos == call.definition)
        else {
            continue;
        };
        let id = FunctionId::Free(call.module, index);
        if program.frame_definition == Some(id)
            || f.is_generic()
            || f.is_async
            || f.const_only
            || f.tile
            || f.returns.is_none()
            || f.return_origins.is_reference()
            || f.parameters.iter().any(|p| p.ty.is_none() || p.reference || p.mutable)
        {
            continue;
        }
        let inputs = call.inputs.iter()
            .map(|&id| program.steps[id].ty.clone())
            .collect::<Vec<_>>();
        let output = &program.steps[call.output].ty;
        if inputs.iter().all(frame_value) && frame_value(output) {
            functions.register_call(id, false, inputs, output.clone());
        }
    }
    if functions.0.is_empty() {
        return None;
    }
    let bodies = functions.bodies(project).ok()?;
    let mut compiler = Compiler::new(project);
    compiler.functions = functions;
    let mut debug = build(&mut compiler).ok()??;
    if compiler.functions.0.len() != bodies.len() || !debug.workers.is_empty() {
        return None;
    }
    debug.functions = bodies;
    Some(debug)
}
