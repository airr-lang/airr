use super::{
    BorrowInput, Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, Ty,
    bind_arguments,
};
use crate::{
    parser::{Access, Argument},
    value::{ErrorSet, RecordType, ThreadOp},
};
use std::collections::{BTreeSet, HashSet};

impl Compiler<'_, '_> {
    pub(super) fn check_send(
        &self,
        ty: &Ty,
        seen: &mut HashSet<Ty>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        self.project.thread_traits(ty, seen, false, pos)
    }
    pub(super) fn check_sync(&self, ty: &Ty, pos: Position) -> Result<(), Diagnostic> {
        self.project
            .thread_traits(ty, &mut HashSet::new(), true, pos)
    }
    pub(super) fn spawn_thread(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        _: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "spawn infers its return type",
            ));
        }
        let f = bind_arguments(call.name, &["f"], call.arguments, ids, pos)?[0];
        let ty = self.steps[f].ty.clone();
        if !matches!(ty, Ty::Closure(_)) {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "spawn expects a zero-argument function",
            ));
        }
        self.check_send(&ty, &mut HashSet::new(), pos)?;
        let (index, output, effects) = self.worker_callback(module, ty, &[], pos)?;
        self.require_owner(f, pos, module);
        self.note_owners();
        let handle = RecordType::join_handle(output, effects);
        self.push(
            module,
            Instruction::Apply(
                Operator::Thread(ThreadOp::Spawn(index, self.owner_scope(), handle)),
                vec![f],
            ),
            pos,
        )
    }

    pub(super) fn worker_callback(
        &mut self,
        module: usize,
        ty: Ty,
        params: &[(Ty, Access)],
        pos: Position,
    ) -> Result<(usize, Ty, ErrorSet), Diagnostic> {
        self.checked_callback(module, ty, params, pos, true)
    }

    pub(super) fn checked_callback(
        &mut self,
        module: usize,
        ty: Ty,
        params: &[(Ty, Access)],
        pos: Position,
        threaded: bool,
    ) -> Result<(usize, Ty, ErrorSet), Diagnostic> {
        let (checked, output, effects) = self.callback_body(module, ty, params, pos, threaded)?;
        let index = self.workers.len();
        self.workers.push(checked);
        Ok((index, output, effects))
    }

    pub(super) fn callback_body(
        &mut self,
        module: usize,
        ty: Ty,
        params: &[(Ty, Access)],
        pos: Position,
        threaded: bool,
    ) -> Result<(super::Checked, Ty, ErrorSet), Diagnostic> {
        if self.thread_depth >= 64 {
            return Err(Diagnostic::new(
                "CompileError",
                pos,
                "recursive worker declaration",
            ));
        }
        let ((mut checked, output, effects), functions) =
            super::functions::check(self.project, |child| {
                child.thread_depth = self.thread_depth + 1;
                child.test_body = self.test_body;
                child.script_panic = self.panic_allowed();
                child.doc_imports = self.doc_imports;
                child.declared_effects = Some(BTreeSet::new());
                let input = child.parameter(module, ty.clone(), pos);
                let mut locals = Locals::default();
                let mut inputs = vec![];
                let mut places = vec![];
                let mut arguments = vec![];
                for (i, (ty, access)) in params.iter().enumerate() {
                    let name = format!("#arg{i}");
                    let id = child.parameter(module, ty.clone(), pos);
                    if ty.owns_resources() {
                        child.borrow_owner_input(id, &name);
                    }
                    locals.values.insert(name.clone(), id);
                    inputs.push(id);
                    places.push(locals.borrow_input(super::LocalReference::binding(&name)));
                    arguments.push(Argument {
                        label: None,
                        access: *access,
                    });
                }
                let run = Call {
                    name: if threaded { "spawn" } else { "callback" },
                    places: &places,
                    arguments: &arguments,
                    types: &[],
                    pos,
                };
                let result = child.invoke_closure(module, input, run, inputs, &mut locals)?;
                let output = child.steps[result].ty.clone();
                if threaded {
                    self.check_send(&output, &mut HashSet::new(), pos)?;
                }
                let mut returned = vec![result];
                for (i, (_, access)) in params.iter().enumerate() {
                    if *access == Access::Mut {
                        returned.push(locals.values[&format!("#arg{i}")]);
                    }
                }
                let result = if returned.len() > 1 {
                    let types = returned
                        .iter()
                        .map(|&id| child.steps[id].ty.clone())
                        .collect();
                    child.push(
                        module,
                        Instruction::Apply(Operator::Construct(RecordType::tuple(types)), returned),
                        pos,
                    )?
                } else {
                    result
                };
                let effects = child.inferred_effects()?;
                let setup = if child.test_body {
                    0
                } else {
                    child.steps.len()
                };
                let checked = child.finish(result, setup, &locals)?;
                Ok((checked, output, effects))
            })?;
        checked.functions = functions;
        Ok((checked, output, effects))
    }

    pub(super) fn join_thread(
        &mut self,
        module: usize,
        handle: usize,
        place: Option<&BorrowInput>,
        call: Call<'_>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        if !call.arguments.is_empty() || !call.types.is_empty() {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "join takes no arguments",
            ));
        }
        let handle = if let Some(p) = place {
            let [path] = p.place.paths.as_slice() else {
                return Err(Diagnostic::new(
                    "OwnershipError",
                    pos,
                    "join needs one owning binding",
                ));
            };
            if !path.path.is_empty() {
                return Err(Diagnostic::new(
                    "OwnershipError",
                    pos,
                    "cannot consume a borrowed thread handle",
                ));
            }
            self.move_owner(module, &path.root, names, pos)?
        } else {
            self.require_owner(handle, pos, module);
            handle
        };
        self.note_owners();
        self.push(
            module,
            Instruction::Apply(
                Operator::Thread(ThreadOp::Join(self.owner_scope())),
                vec![handle],
            ),
            pos,
        )
    }
}
