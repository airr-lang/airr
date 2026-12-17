use super::{Compiler, Diagnostic, Instruction, Locals, Operator, Position, Terminator, Value};
use crate::value::OwnerAction;
use std::collections::{HashMap, HashSet};

pub(super) use super::airr::ownership_names::flag;
use super::airr::ownership_sets;

#[derive(Default)]
pub(super) struct Ownership {
    scopes: Vec<OwnerScope>,
    next_scope: usize,
    reads: HashMap<usize, String>,
    transfers: HashSet<usize>,
    checks: Vec<Check>,
}

struct OwnerScope {
    id: usize,
    active: bool,
    statement: bool,
}

struct Check {
    id: usize,
    block: usize,
    module: usize,
    pos: Position,
    // A named check requires a live flag. An unnamed one requires an owned value.
    name: Option<String>,
}

impl Compiler<'_, '_> {
    /// An ordinary binding transfers an owned allocation. Explicit reference
    /// expressions still take their value from the place named by the loan.
    pub(super) fn moves_data(&self, ty: &crate::value::Ty) -> bool {
        use crate::value::Ty;
        match ty {
            t if t.tensor_parts().is_some() => true,
            Ty::Future(_)
            | Ty::String
            | Ty::Vector(_)
            | Ty::InferredVector(_)
            | Ty::Hash(_)
            | Ty::BigInt
            | Ty::Regex => true,
            Ty::Struct(s) if !s.is_borrow() && !s.is_entry() => {
                // These library iterators carry a view of immutable input. Their
                // source handle stays fixed and each copy owns its position.
                let module = match s.0.name.as_str() {
                    "Iter" => Some("slice"),
                    "CharIndices" => Some("str"),
                    "Matches" => Some("regex"),
                    _ => None,
                };
                let cursor = module.is_some_and(|module| {
                    matches!(self.project.std_item(&[module, &s.0.name], Position::START),
                        Ok(crate::modules::Item::Struct(m, _)) if self.project.modules[m].identity == s.0.module)
                });
                !cursor && s.0.fields.iter().any(|f| self.moves_data(&f.ty))
            }
            Ty::Enum(e) => {
                e.0.variants
                    .iter()
                    .any(|v| v.fields.iter().any(|ty| self.moves_data(ty)))
            }
            Ty::Closure(c) => c.0.captures.iter().any(|f| self.moves_data(&f.ty)),
            _ => false,
        }
    }

    pub(super) fn move_binding(
        &mut self,
        module: usize,
        name: &str,
        value: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if self.steps[value].static_text
            || !names.values.contains_key(name)
            || names.aliases.contains_key(name)
        {
            return Ok(value);
        }
        let borrowed = self
            .calls
            .last()
            .and_then(|f| f.function)
            .is_some_and(|id| {
                self.project
                    .function(id)
                    .1
                    .parameters
                    .iter()
                    .any(|p| p.name == name && (p.reference || p.mutable))
            });
        if borrowed {
            if !self.want_place && self.steps[value].ty.tensor_parts().is_some() {
                return Err(Diagnostic::new("BorrowError", pos,
                    format!("cannot move borrowed {name}, use .clone()")));
            }
            return Ok(value);
        }
        if self.steps[value].ty.owns_resources() {
            return self.move_owner(module, name, names, pos);
        }
        if self.moves_data(&self.steps[value].ty) {
            if let Some(place) = names.location(name) {
                self.scope_access(&place, true, names, pos)?;
            }
            self.set_owner_flag(module, name, false, names, pos)?;
            self.source_site(module, pos, value, None);
        }
        Ok(value)
    }

    pub(super) fn borrow_owner_input(&mut self, id: usize, name: &str) {
        ownership_sets::borrow_input(&mut self.ownership.reads, id, name.into());
    }
    pub(super) fn pattern_owns(&self, id: usize) -> bool {
        self.ownership.transfers.contains(&id)
    }

    pub(super) fn transfer_pattern_field(&mut self, source: usize, field: usize) {
        ownership_sets::transfer_field(&mut self.ownership.transfers, source, field);
    }
    pub(super) fn own_capture(&mut self, id: usize) {
        self.ownership.transfers.insert(id);
    }
    pub(super) fn owner_scope(&self) -> usize {
        self.ownership
            .scopes
            .iter()
            .rev()
            .find(|s| !s.statement)
            .map_or(0, |s| s.id)
    }
    pub(super) fn owner_depth(&self) -> usize {
        self.ownership.scopes.len()
    }
    pub(super) fn note_owners(&mut self) {
        if let Some(scope) = self
            .ownership
            .scopes
            .iter_mut()
            .rev()
            .find(|s| !s.statement)
        {
            scope.active = true;
        }
    }

    pub(super) fn enter_owner_scope(&mut self) {
        self.push_scope(false);
    }

    pub(super) fn push_scope(&mut self, statement: bool) {
        self.ownership.next_scope += 1;
        self.ownership.scopes.push(OwnerScope {
            id: self.ownership.next_scope,
            active: false,
            statement,
        });
    }

    pub(super) fn track_temporary(
        &mut self,
        module: usize,
        id: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !self.steps[id].ty.needs_statement_cleanup() {
            return Ok(());
        }
        if let Some(scope) = self.ownership.scopes.last_mut().filter(|s| s.statement) {
            scope.active = true;
            let action = OwnerAction::Transfer(scope.id);
            self.push(
                module,
                Instruction::Apply(Operator::Owners(action), vec![id]),
                pos,
            )?;
        }
        Ok(())
    }

    pub(super) fn leave_statement(
        &mut self,
        module: usize,
        result: Option<usize>,
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !self.ownership.scopes.last().is_some_and(|s| s.active) {
            return Ok(());
        }
        let keep = names
            .values
            .iter()
            .filter(|(name, id)| !name.starts_with('#') && self.steps[**id].ty.needs_statement_cleanup())
            .map(|(name, &id)| (name.clone(), id))
            .collect::<Vec<_>>();
        self.leave_scope_at(self.owner_depth() - 1, module, result, &keep, names, pos)
    }

    pub(super) fn pop_owner_scope(&mut self) {
        self.ownership.scopes.pop().expect("active file scope");
    }

    pub(super) fn bind_owners(
        &mut self,
        module: usize,
        ids: impl Iterator<Item = usize>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let files = ids
            .filter(|&id| self.steps[id].ty.owns_resources())
            .collect::<Vec<_>>();
        if !files.is_empty() {
            self.note_owners();
            self.push(
                module,
                Instruction::Apply(
                    Operator::Owners(OwnerAction::Bind(self.owner_scope())),
                    files,
                ),
                pos,
            )?;
        }
        Ok(())
    }

    pub(super) fn leave_owner_scope(
        &mut self,
        module: usize,
        result: Option<usize>,
        keep: &[(String, usize)],
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let depth = self
            .ownership
            .scopes
            .iter()
            .rposition(|scope| !scope.statement)
            .unwrap_or(0);
        self.leave_scopes_from(depth, module, result, keep, names, pos)
    }

    pub(super) fn leave_scopes_from(
        &mut self,
        depth: usize,
        module: usize,
        result: Option<usize>,
        keep: &[(String, usize)],
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for i in (depth..self.owner_depth()).rev() {
            self.leave_scope_at(i, module, result, keep, names, pos)?;
        }
        Ok(())
    }

    fn leave_scope_at(
        &mut self,
        index: usize,
        module: usize,
        result: Option<usize>,
        keep: &[(String, usize)],
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let scopes = &self.ownership.scopes[..=index];
        let Some(scope) = scopes.last().filter(|s| s.active) else {
            return Ok(());
        };
        let parent_index = scopes[..index]
            .iter()
            .rposition(|s| scope.statement || !s.statement);
        let parent = parent_index.map_or(0, |i| scopes[i].id);
        let scope = scope.id;
        let mut args = Vec::new();
        let mut keep_file =
            |this: &mut Self, id: usize, live: Option<usize>| -> Result<(), Diagnostic> {
                if this.steps[id].ty.owns_resources() {
                    let live = match live {
                        Some(live) => live,
                        None => this.push(module, Instruction::Literal(Value::Bool(true)), pos)?,
                    };
                    args.extend([live, id]);
                }
                Ok(())
            };
        if let Some(result) = result {
            keep_file(self, result, None)?;
        }
        for (name, id) in keep {
            keep_file(self, *id, names.values.get(&flag(name)).copied())?;
        }
        if !args.is_empty()
            && let Some(s) = parent_index.map(|p| &mut self.ownership.scopes[p])
        {
            s.active = true;
        }
        self.push(
            module,
            Instruction::Apply(Operator::Owners(OwnerAction::Leave(scope, parent)), args),
            pos,
        )?;
        Ok(())
    }

    pub(super) fn replace_owner(
        &mut self,
        module: usize,
        name: &str,
        result: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if let Some(&prior) = names.values.get(name)
            && !self
                .calls
                .last()
                .is_some_and(|frame| frame.readonly.contains(name))
        {
            let live = self.owner_flag(module, name, names, pos)?;
            self.push(
                module,
                Instruction::Apply(Operator::Owners(OwnerAction::Release), vec![live, prior]),
                pos,
            )?;
        }
        if self.steps[result].ty.contains_guard() {
            return self.track_temporary(module, result, pos);
        }
        // A named owner must no longer look temporary when a callee borrows it.
        self.bind_owners(module, std::iter::once(result), pos)
    }

    pub(super) fn check_owner_arguments(
        &mut self,
        module: usize,
        ids: &[usize],
        call: super::Call<'_>,
        names: &mut Locals,
    ) -> Result<(), Diagnostic> {
        for (&id, place) in ids.iter().zip(call.places) {
            self.check_owner_argument(module, id, place.as_ref(), names, call.pos)?;
        }
        Ok(())
    }

    pub(super) fn check_owner_argument(
        &mut self,
        module: usize,
        id: usize,
        input: Option<&super::BorrowInput>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if self.steps[id].ty.owns_resources()
            && let Some(input) = input
        {
            if !self.current_argument(input, names) {
                return Err(Diagnostic::new(
                    "OwnershipError",
                    pos,
                    "file argument was replaced while evaluating this call",
                ));
            }
            for path in input.place.candidates() {
                self.check_live(module, &path.root, names, pos)?;
            }
        }
        Ok(())
    }

    pub(super) fn require_owner(&mut self, id: usize, pos: Position, module: usize) {
        if self.steps[id].ty.owns_resources() {
            self.ownership.checks.push(Check {
                id,
                pos,
                module,
                block: self.current,
                name: None,
            });
        }
    }

    pub(super) fn set_owner_flag(
        &mut self,
        module: usize,
        name: &str,
        live: bool,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let key = flag(name);
        let value = self.push(module, Instruction::Literal(Value::Bool(live)), pos)?;
        names.values.insert(key, value);
        Ok(())
    }

    pub(super) fn owner_flag(
        &mut self,
        module: usize,
        root: &str,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let key = flag(root);
        let live = if let Some(&id) = names.values.get(&key) {
            id
        } else {
            let id = self.push(module, Instruction::Literal(Value::Bool(true)), pos)?;
            names.values.insert(key, id);
            id
        };
        Ok(live)
    }

    pub(super) fn check_live(
        &mut self,
        module: usize,
        root: &str,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let live = self.owner_flag(module, root, names, pos)?;
        self.ownership.checks.push(Check {
            id: live,
            block: self.current,
            module,
            pos,
            name: Some(root.into()),
        });
        Ok(())
    }

    pub(super) fn check_projection_owner(
        &mut self,
        module: usize,
        root: &str,
        names: &Locals,
        pos: Position,
    ) {
        if let Some(&id) = names.values.get(&flag(root)) {
            self.ownership.checks.push(Check {
                id,
                block: self.current,
                module,
                pos,
                name: Some(root.into()),
            });
        }
    }

    pub(super) fn read_owner(
        &mut self,
        module: usize,
        id: usize,
        name: &str,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if !self.steps[id].ty.owns_resources() {
            self.check_projection_owner(module, name, names, pos);
            return Ok(id);
        }
        if let Some(place) = names.aliases.get(name).cloned() {
            for path in place.candidates() {
                self.check_live(module, &path.root, names, pos)?;
            }
        } else {
            self.check_live(module, name, names, pos)?;
        }
        let read = self.push(module, Instruction::Alias(id), pos)?;
        if let Some(frame) = self.calls.last_mut()
            && let Some(bounds) = frame.receivers.get(&id).cloned()
        {
            frame.receivers.insert(read, bounds);
        }
        self.ownership.reads.insert(read, name.into());
        Ok(read)
    }

    /// Replacing the complete Option with None leaves the caller's place
    /// initialized and transfers the old payload without running its destructor.
    pub(super) fn take_owned_option(
        &mut self,
        module: usize,
        receiver: usize,
        call: super::Call<'_>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        if !call.types.is_empty()
            || call.arguments.len() != 1
            || call.arguments[0].access == crate::parser::Access::Read
        {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "take requires a mutable receiver and no type arguments",
            ));
        }
        let place = call
            .places
            .first()
            .and_then(Option::as_ref)
            .ok_or_else(|| Diagnostic::new("TypeError", pos, "take requires a writable binding"))?;
        self.check_place_writable(&place.place, pos)?;
        let super::Ty::Enum(option) = self.steps[receiver].ty.clone() else {
            unreachable!("std Option")
        };
        let empty = self.push(
            module,
            Instruction::Apply(Operator::Variant(option, 1), vec![]),
            pos,
        )?;
        self.write_reference(module, &place.place, empty, names, pos)?;
        self.note_owners();
        self.push(
            module,
            Instruction::Apply(
                Operator::Owners(OwnerAction::Transfer(self.owner_scope())),
                vec![receiver],
            ),
            pos,
        )?;
        let old = self.push(module, Instruction::Alias(receiver), pos)?;
        self.ownership.transfers.insert(old);
        Ok(old)
    }

    pub(super) fn move_owner(
        &mut self,
        module: usize,
        name: &str,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if let Some(place) = names.location(name) {
            self.scope_access(&place, true, names, pos)?;
        }
        let read = self
            .local_value(module, name, names, pos)?
            .ok_or_else(|| Diagnostic::new("NameError", pos, name))?;
        if !self.steps[read].ty.owns_resources() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "move requires an owning binding, received {:?}",
                    self.steps[read].ty
                ),
            ));
        }
        let binding = if let Some(place) = names.aliases.get(name) {
            let payload = place.paths.first().filter(|p| {
                place.paths.len() == 1
                    && p.path.is_empty()
                    && p.root == format!("#{}:{name}", names.values[&p.root])
            });
            let owner = payload
                .and_then(|p| match &self.steps[names.values[&p.root]].instruction {
                    // A standard List tail is unboxed when the pattern takes it.
                    Instruction::Apply(Operator::Payload(..) | Operator::BoxTake(..), args) => {
                        Some((p.root.clone(), args[0]))
                    }
                    _ => None,
                })
                .ok_or_else(|| {
                    Diagnostic::new(
                        "OwnershipError",
                        pos,
                        format!("cannot move borrowed {name}"),
                    )
                })?;
            // A pattern can take its payload only when the scrutinee itself was transferred.
            self.require_owner(owner.1, pos, module);
            owner.0
        } else {
            self.require_owner(names.values[name], pos, module);
            name.into()
        };
        if self
            .calls
            .last()
            .and_then(|f| f.function)
            .is_some_and(|id| {
                self.project
                    .function(id)
                    .1
                    .parameters
                    .iter()
                    .any(|p| p.name == name && (p.reference || p.mutable))
            })
        {
            return Err(Diagnostic::new(
                "OwnershipError",
                pos,
                format!("cannot move borrowed {name}"),
            ));
        }
        self.set_owner_flag(module, &binding, false, names, pos)?;
        self.note_owners();
        self.push(
            module,
            Instruction::Apply(
                Operator::Owners(OwnerAction::Transfer(self.owner_scope())),
                vec![read],
            ),
            pos,
        )?;
        let id = self.push(module, Instruction::Alias(read), pos)?;
        self.ownership.transfers.insert(id);
        Ok(id)
    }

    pub(super) fn verify_ownership(&self) -> Result<(), Diagnostic> {
        if self.ownership.checks.is_empty() {
            return Ok(());
        }
        let (reachable, preds) = self.reachable_predecessors();
        for check in &self.ownership.checks {
            if !reachable[check.block] {
                continue;
            }
            let mut work = vec![check.id];
            let mut seen = HashSet::new();
            while let Some(id) = work.pop() {
                if !seen.insert(id) {
                    continue;
                }
                let error = |message: String| {
                    Diagnostic::new("OwnershipError", check.pos, message)
                        .in_file(&self.project.modules[check.module].source)
                };
                if check.name.is_none() {
                    if self.ownership.transfers.contains(&id) {
                        continue;
                    }
                    if let Some(name) = self.ownership.reads.get(&id) {
                        return Err(error(format!(
                            "use move({name}) to transfer ownership of {name}"
                        )));
                    }
                }
                let step = &self.steps[id];
                match &step.instruction {
                    Instruction::Literal(Value::Bool(false)) if let Some(name) = &check.name => {
                        return Err(error(format!("use of moved value {name}")));
                    }
                    Instruction::Alias(src) => work.push(*src),
                    Instruction::BlockArgument(slot) => {
                        work.extend(preds[step.block].iter().map(|args| args[*slot]))
                    }
                    Instruction::Apply(Operator::Print | Operator::BoxErase(_), args) => work.push(args[0]),
                    Instruction::Apply(
                        Operator::Field(_)
                        | Operator::Payload(..)
                        | Operator::Capture(_)
                        | Operator::Hash(crate::value::HashOp::SlotValue)
                        | Operator::BoxRead(_)
                        | Operator::CloneBox(crate::value::CloneOp::Input(_)),
                        _,
                    ) if check.name.is_none() => {
                        return Err(error("cannot transfer a borrowed value. Move its owning binding or explicitly clone the value".into()));
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    pub(super) fn reachable_predecessors(&self) -> (Vec<bool>, Vec<Vec<&[usize]>>) {
        let mut reachable = vec![false; self.blocks.len()];
        let mut todo = vec![0];
        let mut predecessors = vec![Vec::new(); self.blocks.len()];
        while let Some(block) = todo.pop() {
            if std::mem::replace(&mut reachable[block], true) {
                continue;
            }
            match &self.blocks[block].end {
                Some(Terminator::Jump { to, args }) => {
                    predecessors[*to].push(args.as_slice());
                    todo.push(*to);
                }
                Some(Terminator::Branch { condition, yes, no }) => {
                    match &self.original(*condition).instruction {
                        Instruction::Literal(Value::Bool(taken)) => {
                            todo.push(if *taken { *yes } else { *no })
                        }
                        _ => todo.extend([*yes, *no]),
                    }
                }
                _ => {}
            }
        }
        (reachable, predecessors)
    }
}
