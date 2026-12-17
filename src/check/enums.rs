use super::Locals;
use super::{Call, Compiler, Diagnostic, Instruction, Operator, Position, Terminator, Ty, Value};
use crate::{modules::Item, parser::MatchArm, value::NatOp};
use std::collections::{BTreeSet, HashSet};

impl<'a> Compiler<'_, 'a> {
    pub(super) fn construct_variant(
        &mut self,
        module: usize,
        definition: (usize, usize, usize),
        call: Call<'_>,
        ids: &[usize],
    ) -> Result<usize, Diagnostic> {
        let project = self.project;
        let (owner, index, tag) = definition;
        let e = &project.modules[owner].file.enums[index];
        let (name, fields) = &e.variants[tag];
        call.check_read_arguments()?;
        if ids.len() != fields.len() || call.arguments.iter().any(|a| a.label.is_some()) {
            return Err(Diagnostic::new(
                "ArgumentError",
                call.pos,
                format!("{name} expects {} positional fields", fields.len()),
            ));
        }
        let args = self.constructor_arguments(module, call, &e.parameters, fields, ids)?;
        if project.is_std_enum(owner, index, "Nat") {
            return self.nat_constructor(module, ids, call.pos);
        }
        if e.successor.is_some() {
            return self.construct_indexed(module, (owner, index), args[0].clone(), ids, call.pos);
        }
        let ty = project.enum_type(owner, index, args, &mut vec![])?;
        let mut ids = ids.to_vec();
        if project.is_std_enum(owner, index, "List")
            && let [_, tail] = ids.as_mut_slice()
        {
            self.require_type(Some(Ty::Enum(ty.clone())), *tail, call.pos, "list tail")?;
            *tail = self.push(
                module,
                Instruction::Apply(Operator::BoxNew(self.owner_scope()), vec![*tail]),
                call.pos,
            )?;
        }
        for (hint, &id) in ty.0.variants[tag].fields.iter().zip(&ids) {
            self.require_type(Some(hint.clone()), id, call.pos, name)?;
        }
        let Ty::Enum(ty) = self.resolve_inference(&Ty::Enum(ty), call.pos)? else {
            unreachable!()
        };
        self.push(
            module,
            Instruction::Apply(Operator::Variant(ty, tag), ids),
            call.pos,
        )
    }

    pub(super) fn match_value(
        &mut self,
        module: usize,
        value: usize,
        arms: &[MatchArm<'a>],
        names: &mut Locals,
        pos: Position,
        take: bool,
    ) -> Result<usize, Diagnostic> {
        let layout = match self.steps[value].ty.clone() {
            Ty::Struct(s) if s.indexed_owner().is_some() => {
                return self.match_indexed(module, value, arms, names, pos, take);
            }
            Ty::Nat => Some(self.project.nat_layout(pos)?),
            Ty::Enum(ty) => Some(ty),
            Ty::Null => None,
            ty => return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("match expects an enum or Null, received {ty:?}"),
            )),
        };
        let natural = self.steps[value].ty == Ty::Nat;
        let standard_list = layout.as_ref().is_some_and(|e| self.project.is_std_list(e));
        let mut covered = HashSet::new();
        let mut tags = vec![];
        let mut wildcard = false;
        let mut written = BTreeSet::new();
        for arm in arms {
            if let Some(name) = arm
                .bindings
                .iter()
                .find(|n| super::named_constant(n).is_some())
            {
                return Err(Diagnostic::new(
                    "NameError",
                    arm.pos,
                    format!("{name} is read-only"),
                ));
            }
            if (wildcard
                || layout
                    .as_ref()
                    .is_some_and(|ty| covered.len() == ty.0.variants.len()))
                && !arm.implicit_fallback
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    arm.pos,
                    "unreachable match arm",
                ));
            }
            let tag = if (arm.variant == "_" || layout.is_none() && arm.variant == "NULL")
                && arm.bindings.is_empty()
            {
                wildcard = true;
                None
            } else {
                let Some(ty) = &layout else {
                    return Err(Diagnostic::new(
                        "TypeError",
                        arm.pos,
                        "expected a Null pattern, use NULL or ()",
                    ));
                };
                let item =
                    self.project
                        .resolve_item(module, &arm.variant, arm.pos, self.imports())?;
                let Some(Item::Variant(owner, index, tag)) = item else {
                    return Err(Diagnostic::new(
                        "TypeError",
                        arm.pos,
                        format!(
                            "expected a variant of {}, received {}",
                            ty.0.name, arm.variant
                        ),
                    ));
                };
                let defining = &self.project.modules[owner];
                if defining.identity != ty.0.module || defining.file.enums[index].name != ty.0.name
                {
                    return Err(Diagnostic::new(
                        "TypeError",
                        arm.pos,
                        format!("{} is not a variant of {}", arm.variant, ty.0.name),
                    ));
                }
                if !covered.insert(tag) {
                    return Err(Diagnostic::new(
                        "TypeError",
                        arm.pos,
                        format!("duplicate match arm {}", arm.variant),
                    ));
                }
                if arm.bindings.len() != ty.0.variants[tag].fields.len() {
                    return Err(Diagnostic::new(
                        "TypeError",
                        arm.pos,
                        format!("wrong number of fields in pattern {}", arm.variant),
                    ));
                }
                for &field in &arm.null_fields {
                    let actual = &ty.0.variants[tag].fields[field];
                    if *actual != Ty::Null {
                        return Err(Diagnostic::new(
                            "TypeError",
                            arm.pos,
                            format!("NULL pattern requires Null, received {actual:?}"),
                        ));
                    }
                }
                Some(tag)
            };
            tags.push(tag);
            let mut local = BTreeSet::new();
            self.assigned_in(&arm.body, &mut local);
            if take && let Some(last) = arm.body.last() {
                super::flow::moved_binding(&last.expression, &mut local);
            }
            local.retain(|n| !arm.bindings.contains(&n.as_str()));
            written.extend(local);
        }
        if !wildcard
            && let Some(ty) = &layout
            && let Some((_, missing)) =
                ty.0.variants
                    .iter()
                    .enumerate()
                    .find(|(i, _)| !covered.contains(i))
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("non-exhaustive match, missing {}", missing.name),
            ));
        }
        if arms.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "match requires a reachable arm",
            ));
        }
        self.cursors.include_roots(names, &mut written);
        names.storage_roots(&mut written);
        self.include_entry_writes(names, &mut written);
        self.prepare_owner_flags(module, names, &written, pos)?;
        let roots: Vec<_> = written
            .into_iter()
            .filter(|n| names.values.contains_key(n))
            .collect();
        let discriminant = if layout.is_some() {
            self.push(
                module,
                Instruction::Apply(
                    if natural {
                        Operator::Nat(NatOp::Tag)
                    } else {
                        Operator::Discriminant
                    },
                    vec![value],
                ),
                pos,
            )?
        } else {
            value
        };
        let mut exits = Vec::new();
        let mut places = Vec::new();
        for (i, (arm, tag)) in arms.iter().zip(tags).enumerate() {
            let next = if i + 1 < arms.len() {
                let test = match tag {
                    Some(tag) => {
                        let tag = self.push(module, Instruction::Literal(Value::I64(tag as i64)), arm.pos)?;
                        self.push(module, Instruction::Apply(Operator::Eq, vec![discriminant, tag]), arm.pos)?
                    }
                    None => self.push(module, Instruction::Literal(Value::Bool(true)), arm.pos)?,
                };
                let body = self.new_block();
                let next = self.new_block();
                self.blocks[self.current].end = Some(Terminator::Branch {
                    condition: test,
                    yes: body,
                    no: next,
                });
                self.current = body;
                Some(next)
            } else {
                None
            };
            let mut locals = names.clone();
            for (field, &binding) in arm.bindings.iter().enumerate().filter(|(_, n)| **n != "_") {
                let payload = self.push(
                    module,
                    Instruction::Apply(
                        if natural {
                            Operator::Nat(NatOp::Pred)
                        } else {
                            Operator::Payload(tag.unwrap(), field)
                        },
                        vec![value],
                    ),
                    arm.pos,
                )?;
                self.transfer_pattern_field(value, payload);
                let payload = if standard_list && field == 1 {
                    let ty = self.steps[value].ty.clone();
                    let op = if self.pattern_owns(payload) && !arm.references.contains(&field) {
                        Operator::BoxTake(ty, self.owner_scope())
                    } else {
                        Operator::BoxRead(ty)
                    };
                    self.push(module, Instruction::Apply(op, vec![payload]), arm.pos)?
                } else {
                    payload
                };
                if arm.references.contains(&field) {
                    let place =
                        self.cursor_element(module, payload, Some(value), &locals, arm.pos)?;
                    locals.aliases.insert(binding.into(), place);
                } else {
                    let payload = if self.is_slice_lookup(&self.steps[payload].ty, arm.pos) {
                        let place = self.cursor_element(module, payload, Some(value), &locals, arm.pos)?;
                        self.read_reference(module, &place, &locals, arm.pos)?
                    } else { payload };
                    locals.bind_scoped(binding, payload);
                }
            }
            let result = self.value_block(module, &arm.body, &mut locals, take)?;
            let result = match result {
                Some(id) => id,
                None => self.push(module, Instruction::Literal(Value::Null), arm.pos)?,
            };
            let mut args = vec![result];
            args.extend(roots.iter().map(|n| locals.values[n]));
            if self.blocks[self.current].end.is_none() {
                let place = self.branch_place(module, &arm.body, result, &locals, arm.pos)?;
                places.push((self.current, place));
                exits.push((self.current, args));
            }
            if let Some(next) = next {
                self.current = next;
            }
        }
        if exits.is_empty() {
            return Ok(discriminant);
        }
        self.join_boxes(
            module,
            exits.iter_mut().map(|(block, args)| (*block, &mut args[0])),
            pos,
        )?;
        let join = self.new_block();
        self.current = join;
        let mut merged = vec![];
        for (i, &first) in exits[0].1.iter().enumerate() {
            for (_, args) in &exits[1..] {
                self.unify_values(first, args[i], pos, "one of the match arms").map_err(|mut error| {
                    if i == 0 && [first, args[i]].iter().any(|&id| matches!(
                        self.original(id).instruction, Instruction::Apply(Operator::Print, _)
                    )) {
                        error.message.push_str(
                            ". print returns its argument. Use { print(value); () } for a unit-valued arm",
                        );
                    }
                    error
                })?;
            }
            let id = self.parameter_like(module, first, pos);
            self.steps[id].static_text = exits
                .iter()
                .all(|(_, args)| self.steps[args[i]].static_text);
            merged.push(id);
        }
        for (block, args) in exits {
            self.blocks[block].end = Some(Terminator::Jump { to: join, args });
        }
        names
            .values
            .extend(roots.into_iter().zip(merged.iter().skip(1).copied()));
        if self.want_place {
            self.merge_reference(module, merged[0], &places, names, pos)
        } else {
            Ok(merged[0])
        }
    }
}
