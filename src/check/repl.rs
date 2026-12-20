//! A checked table statement can leave one new, opaque value in the worker.
//! Keep that change of storage in the history check, without expanding the
//! query plan again. These parameters are never part of the executable cell.
use super::{
    Compiler, Diagnostic, Expr, Instruction, Item, Locals, Position, ReplScope, Statement, Ty,
    Value, ownership,
};
use crate::parser::BindingKind;
use std::collections::{BTreeMap, HashSet};

pub(crate) type ReplSlots = BTreeMap<usize, ReplSlot>;

#[derive(Clone, Copy)]
pub(crate) enum ReplHistory<'s> {
    Reuse(&'s ReplSlots),
    Verify(&'s ReplSlots),
}

#[derive(PartialEq)]
pub(crate) struct ReplSlot {
    pub name: String,
    ty: Ty,
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn repl_bindings(&self, scope: &mut ReplScope, names: &Locals, first_step: usize) {
        let mut incoming = None;
        for (name, &value) in &names.values {
            // A consumed worker input still needs its type to compile this cell.
            scope
                .types
                .insert(name.clone(), self.steps[value].ty.clone());
            let Some(&flag) = names.values.get(&ownership::flag(name)) else {
                continue;
            };
            match self.steps[flag].instruction {
                Instruction::Literal(Value::Bool(false)) => {
                    scope.moved.insert(name.clone());
                }
                Instruction::BlockArgument(_) | Instruction::Alias(_) if flag >= first_step => {
                    let preds = incoming.get_or_insert_with(|| self.all_predecessors());
                    if self.cell_can_move(flag, first_step, preds) {
                        scope.conditional_moves.insert(name.clone());
                    }
                }
                _ => {}
            }
        }
    }

    // A later :timeit iteration can take a different branch. Follow all
    // alternatives and loop backedges, stopping at the previous cell.
    fn cell_can_move(&self, flag: usize, first_step: usize, preds: &[Vec<&[usize]>]) -> bool {
        let mut work = vec![flag];
        let mut seen = HashSet::new();
        while let Some(id) = work.pop() {
            if id < first_step || !seen.insert(id) {
                continue;
            }
            let step = &self.steps[id];
            match step.instruction {
                Instruction::Literal(Value::Bool(false)) => return true,
                Instruction::Alias(src) => work.push(src),
                Instruction::BlockArgument(slot) => {
                    work.extend(preds[step.block].iter().map(|args| args[slot]));
                }
                _ => {}
            }
        }
        false
    }

    pub(super) fn repl_slot(
        &self,
        mut before: Locals,
        after: &Locals,
        statements: &[Statement<'_>],
    ) -> Option<ReplSlot> {
        let [s] = statements else { return None };
        let name = match s.binding {
            Some((name, _)) if s.binding_kind != BindingKind::Update => name,
            None => {
                let [
                    (Expr::Name(name), _),
                    (Expr::ArgumentValue(1), _),
                    (Expr::QueryWrite(_), _),
                    ..,
                ] = &s.expression[..]
                else {
                    return None;
                };
                name.as_str()
            }
            _ => return None,
        };
        let id = *after.values.get(name)?;
        let ty = &self.steps[id].ty;
        let Item::Struct(owner, index) = self.project.nominal_item(ty)? else {
            return None;
        };
        let module = &self.project.modules[owner];
        let [field] = ty.fields()? else { return None };
        if module.owned
            || module.package_name.as_deref() != Some("airr_dataframe")
            || module.file.structs[index].name != "Table"
            || !matches!(&field.ty, Ty::Struct(frame) if frame.opaque_path().is_some())
            || ty.carries_borrow()
            || self.steps[id].receiver_view
        {
            return None;
        }
        // Account for exactly one binding or one direct receiver write.
        // The entire remaining state (including other owners' live flags,
        // projected places and closure captures) must match exactly.
        let flag = ownership::flag(name);
        let live = *after.values.get(&flag)?;
        if !matches!(
            self.steps[live].instruction,
            Instruction::Literal(Value::Bool(true))
        ) {
            return None;
        }
        if s.binding.is_some() {
            if before.location(name).is_some() || before.values.insert(flag, live).is_some() {
                return None;
            }
            if s.binding_kind == BindingKind::Let {
                before.readonly.insert(name.into());
            }
        } else {
            let old = *before.values.get(name)?;
            if old == id || self.steps[old].ty != *ty || before.aliases.contains_key(name) {
                return None;
            }
        }
        before.values.insert(name.into(), id);
        (before == *after).then(|| ReplSlot {
            name: name.into(),
            ty: ty.clone(),
        })
    }

    pub(super) fn repl_prefix(
        &mut self,
        statements: &[Statement<'a>],
        dropped: &[(usize, String)],
        history: ReplHistory<'_>,
        names: &mut Locals,
        keep_tail: bool,
    ) -> Result<(Option<usize>, bool), Diagnostic> {
        // A new import or declaration can change an earlier call. Recheck
        // the original source once and verify each cached change of state.
        // A declaration-only input also needs the old script's tail value.
        let empty = ReplSlots::new();
        let (reuse, verify) = match history {
            ReplHistory::Reuse(slots) if !keep_tail => (slots, &empty),
            ReplHistory::Reuse(slots) | ReplHistory::Verify(slots) => (&empty, slots),
        };
        // Allocate all fresh identities at entry. A previous statement can
        // end in a block with predecessors that cannot supply new arguments.
        let mut inputs = reuse
            .range(..statements.len())
            .map(|(&i, slot)| {
                let pos = statements[i].position().unwrap_or(Position::START);
                (i, slot, self.parameter(0, slot.ty.clone(), pos))
            })
            .collect::<Vec<_>>()
            .into_iter()
            .peekable();
        let mut drops = dropped.iter().peekable();
        let mut verified = 0;
        let mut tail = None;
        for i in 0..=statements.len() {
            while let Some((_, name)) = drops.next_if(|(end, _)| *end == i) {
                names.values.remove(name);
                names.values.remove(&ownership::flag(name));
                names.readonly.remove(name);
                names.runtime_names.remove(name);
            }
            let Some(s) = statements.get(i) else { break };
            if self.blocks[self.current].end.is_some() {
                break;
            }
            if let Some((_, slot, value)) = inputs.next_if(|(at, ..)| *at == i) {
                if s.binding.is_some() {
                    self.bind_statement(0, s, value, names)?;
                } else {
                    let name = &slot.name;
                    let pos = self.steps[value].pos;
                    let place = names.location(name).ok_or_else(|| {
                        Diagnostic::new("NameError", pos, format!("{name} is not declared"))
                    })?;
                    self.check_place_writable(&place, pos)?;
                    self.check_live(0, name, names, pos)?;
                    self.write_reference(0, &place, value, names, pos)?;
                }
            } else {
                let keep = keep_tail && i + 1 == statements.len() && drops.peek().is_none();
                let before = verify.get(&i).map(|slot| (slot, names.clone()));
                let value = self
                    .statement(0, s, names, false, keep)
                    .map_err(|e| e.in_file(&self.project.modules[0].source))?;
                if keep {
                    tail = Some(value);
                }
                if let Some((expected, before)) = before
                    && self
                        .repl_slot(before, names, std::slice::from_ref(s))
                        .as_ref()
                        == Some(expected)
                {
                    verified += 1;
                }
            }
        }
        Ok((tail, verified == verify.len()))
    }
}
