use super::references::Projection;
use super::{
    BorrowInput, Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, Terminator,
    Ty, Value,
};
use crate::{modules::Item, parser::Argument, value::CloneOp};
use std::collections::HashSet;

impl Compiler<'_, '_> {
    // The specialized payload is internal. Until a dyn reference is itself a
    // value type, only a method call may consume the result of as_ref().
    pub(super) fn check_object_view(
        &self,
        receiver: usize,
        name: &str,
        rest: &[(crate::parser::Expr<'_>, Position)],
        pos: Position,
    ) -> Result<(), Diagnostic> {
        use crate::parser::Expr;
        if name == "as_ref"
            && matches!(&self.steps[receiver].ty, Ty::Struct(s) if s.object_trait().is_some())
            && !matches!(rest, [(Expr::ArgumentValue(_), _), (Expr::Method { arguments, types, .. }, _), ..]
                if arguments.is_empty() && types.is_empty())
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "expected a trait method after as_ref() on a boxed trait object",
            ));
        }
        Ok(())
    }

    pub(super) fn object_method(
        &self,
        receiver: usize,
        name: &str,
        pos: Position,
    ) -> Result<Option<(crate::modules::TraitId, usize)>, Diagnostic> {
        let Instruction::Apply(Operator::BoxRead(_) | Operator::BoxTag, args) =
            &self.original(receiver).instruction
        else {
            return Ok(None);
        };
        let Ty::Struct(boxed) = &self.steps[args[0]].ty else {
            return Ok(None);
        };
        let Some(interface) = boxed.object_trait() else {
            return Ok(None);
        };
        let (owner, module) = self
            .project
            .modules
            .iter()
            .enumerate()
            .find(|(_, m)| m.identity == interface.0.module)
            .ok_or_else(|| Diagnostic::compiler("missing trait object module"))?;
        let index = module
            .file
            .traits
            .iter()
            .position(|t| t.name == interface.0.name)
            .ok_or_else(|| Diagnostic::compiler("missing trait object declaration"))?;
        let slot = module.file.traits[index]
            .methods
            .iter()
            .position(|m| m.function.name == name)
            .ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("dyn {} has no method {name}", interface.0.name),
                )
            })?;
        Ok(Some((crate::modules::TraitId { owner, index }, slot)))
    }

    // Erase at a value join, before the usual equality check rejects distinct
    // concrete boxes. The caller's lifetime contract is applied once at return.
    pub(super) fn join_boxes<'b>(
        &mut self,
        module: usize,
        exits: impl IntoIterator<Item = (usize, &'b mut usize)>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let mut exits = exits.into_iter();
        let Some((block, value)) = exits.next() else {
            return Ok(());
        };
        let first = *value;
        if !matches!(&self.steps[first].ty, Ty::Struct(s) if s.is_box()) {
            return Ok(());
        }
        let Some(definition) = self.calls.last().and_then(|frame| frame.function) else {
            return Ok(());
        };
        let (owner, function) = self.project.function(definition);
        let Some((name, _)) = function.returns.as_ref().and_then(|ty| ty.boxed_trait()) else {
            return Ok(());
        };
        let exits = std::iter::once((block, value))
            .chain(exits)
            .collect::<Vec<_>>();
        if exits
            .iter()
            .all(|(_, id)| self.steps[**id].ty == self.steps[first].ty)
        {
            return Ok(());
        }
        let target = self.object_type(owner, name, exits.iter().map(|(_, value)| **value), pos)?;
        let current = self.current;
        for (block, value) in exits {
            self.current = block;
            *value = self.push(
                module,
                Instruction::Apply(Operator::BoxErase(target.clone()), vec![*value]),
                pos,
            )?;
        }
        self.current = current;
        Ok(())
    }

    fn object_type(
        &self,
        owner: usize,
        name: &str,
        values: impl Iterator<Item = usize>,
        pos: Position,
    ) -> Result<crate::value::RecordType, Diagnostic> {
        let interface = self.project.object_trait(owner, name, pos)?;
        let module = &self.project.modules[interface.owner].identity;
        let trait_name = self.project.trait_decl(interface).name;
        let mut keys = Vec::new();
        let mut first = None;
        for id in values {
            let record = match &self.steps[id].ty {
                Ty::Struct(s)
                    if s.is_box()
                        && s.object_trait()
                            .is_none_or(|tr| tr.0.module == *module && tr.0.name == trait_name) =>
                {
                    s
                }
                _ => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("expected Box<dyn {name}>"),
                    ));
                }
            };
            first.get_or_insert(record);
            for key in record.box_payloads() {
                if keys.contains(key) {
                    continue;
                }
                let payload = self.project.expand_box_key(key, pos)?;
                if self
                    .project
                    .candidates(interface, &payload, Some(&[]), pos)?
                    .len()
                    != 1
                {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("{payload:?} does not implement {name}"),
                    ));
                }
                keys.push(key.clone());
            }
        }
        Ok(first
            .expect("nonempty box join")
            .erase_box(module, trait_name, keys))
    }

    // Only the matching arm may read the erased allocation. Native Rust
    // emits the same call through the trait object's vtable.
    pub(super) fn dispatch_object(
        &mut self,
        module: usize,
        tag: usize,
        owner: usize,
        method: (crate::modules::TraitId, usize),
        call: Call<'_>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let Ty::Struct(record) = &self.steps[owner].ty else {
            unreachable!()
        };
        let keys = record.box_payloads().to_vec();
        let (interface, slot) = method;
        let result = self.choose(module, tag, keys.len(), call.pos, |this, i| {
            let ty = this.project.expand_box_key(&keys[i], call.pos)?;
            let implementations = this
                .project
                .candidates(interface, &ty, Some(&[]), call.pos)?;
            let [index] = implementations.as_slice() else {
                return Err(Diagnostic::compiler("missing trait object implementation"));
            };
            let receiver = this.push(
                module,
                Instruction::Apply(Operator::BoxRead(ty), vec![owner]),
                call.pos,
            )?;
            let value = this.call_function(
                module,
                this.project.instance(*index).methods[slot],
                Some((*index, slot)),
                call,
                vec![receiver],
                &mut names.clone(),
            )?;
            Ok(vec![value])
        })?[0];
        self.source_site(
            module,
            call.pos,
            result,
            Some(super::Target::Item(Item::TraitMethod(interface, slot))),
        );
        Ok(result)
    }

    pub(super) fn boxed_return(
        &mut self,
        owner: usize,
        function: &crate::parser::Function<'_>,
        id: usize,
        call: Call<'_>,
        inputs: &[usize],
        names: &Locals,
    ) -> Result<usize, Diagnostic> {
        let Some((name, sources)) = function.returns.as_ref().and_then(|ty| ty.boxed_trait())
        else {
            return Ok(id);
        };
        let pos = function
            .body
            .last()
            .and_then(|s| s.position())
            .unwrap_or(function.pos);
        let erased = self.object_type(owner, name, std::iter::once(id), pos)?;
        let labels: Vec<_> = function.parameters.iter().map(|p| p.name).collect();
        let places = self.argument_locations(call, &labels)?;
        let declared = labels
            .iter()
            .enumerate()
            .filter(|(_, param)| sources.iter().any(|s| s == **param))
            .map(|(i, _)| (inputs[i], places[i].as_ref(), false))
            .collect::<Vec<_>>();
        let result = self.push(
            owner,
            Instruction::Apply(Operator::BoxErase(erased), vec![id]),
            pos,
        )?;
        self.object_loans(owner, id, result, &declared, names, pos)?;
        Ok(result)
    }

    fn scan_clone(
        &self,
        ty: &Ty,
        active: &mut HashSet<Ty>,
        checked: &mut HashSet<Ty>,
        leaves: &mut Vec<Ty>,
        pos: Position,
    ) -> Result<bool, Diagnostic> {
        if active.contains(ty) {
            return Ok(true);
        }
        if !checked.insert(ty.clone()) {
            return Ok(false);
        }
        let derived = |module: &str, name: &str| {
            self.project
                .modules
                .iter()
                .position(|m| m.identity == module)
                .and_then(|owner| self.project.direct(owner, name))
                .is_some_and(|(item, _)| match item {
                    Item::Struct(m, i) => self.project.modules[m].file.structs[i].derive_clone,
                    Item::Enum(m, i) => self.project.modules[m].file.enums[i].derive_clone,
                    _ => false,
                })
        };
        let children: Vec<_> = match ty {
            Ty::Struct(s) if s.is_box() => {
                vec![self.project.expand_box_key(&s.0.arguments[0], pos)?]
            }
            Ty::Struct(s) if derived(&s.0.module, &s.0.name) => {
                s.0.fields.iter().map(|f| f.ty.clone()).collect()
            }
            Ty::Enum(e) if derived(&e.0.module, &e.0.name) => {
                e.0.variants
                    .iter()
                    .flat_map(|v| v.fields.iter().cloned())
                    .collect()
            }
            Ty::I64
            | Ty::U8
            | Ty::Char
            | Ty::F64
            | Ty::Bool
            | Ty::String
            | Ty::ByteView
            | Ty::Null => return Ok(false),
            Ty::Vector(el) if !el.is_aggregate() => return Ok(false),
            _ => {
                leaves.push(ty.clone());
                return Ok(false);
            }
        };
        active.insert(ty.clone());
        let mut recursive = false;
        for child in children {
            recursive |= self.scan_clone(&child, active, checked, leaves, pos)?;
        }
        active.remove(ty);
        Ok(recursive)
    }

    pub(super) fn clone_recursive_box(
        &mut self,
        module: usize,
        root: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        let ty = self.steps[root].ty.clone();
        let mut leaves = vec![];
        if !self.scan_clone(
            &ty,
            &mut HashSet::new(),
            &mut HashSet::new(),
            &mut leaves,
            pos,
        )? {
            return Ok(None);
        }
        self.note_owners();
        let job = self.push(
            module,
            Instruction::Apply(
                Operator::CloneBox(CloneOp::Start(
                    self.owner_scope(),
                    crate::value::RecordType::tuple(leaves.clone()),
                )),
                vec![root],
            ),
            pos,
        )?;
        let header = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: header,
            args: vec![],
        });
        self.current = header;
        let tag = self.push(
            module,
            Instruction::Apply(Operator::CloneBox(CloneOp::Step), vec![job]),
            pos,
        )?;
        if !leaves.is_empty() {
            let done = self.new_block();
            let visit = self.new_block();
            let exhausted = self.push(module, Instruction::Literal(Value::I64(-1)), pos)?;
            let condition = self.push(
                module,
                Instruction::Apply(Operator::Eq, vec![tag, exhausted]),
                pos,
            )?;
            self.blocks[self.current].end = Some(Terminator::Branch {
                condition,
                yes: done,
                no: visit,
            });
            self.current = visit;
            let Item::Trait(clone) = self.project.std_item(&["clone", "Clone"], pos)? else {
                unreachable!("std Clone")
            };
            self.choose(module, tag, leaves.len(), pos, |this, i| {
                let input = this.push(
                    module,
                    Instruction::Apply(
                        Operator::CloneBox(CloneOp::Input(leaves[i].clone())),
                        vec![job],
                    ),
                    pos,
                )?;
                let call = Call {
                    name: "clone",
                    places: &[],
                    arguments: &[Argument::default()],
                    types: &[],
                    pos,
                };
                let result = this.dispatch(module, call, vec![input], Some((clone, 0)), None, names)?;
                this.require_owner(result, pos, module);
                this.push(
                    module,
                    Instruction::Apply(Operator::CloneBox(CloneOp::Accept), vec![job, result]),
                    pos,
                )?;
                Ok(vec![])
            })?;
            self.blocks[self.current].end = Some(Terminator::Jump {
                to: header,
                args: vec![],
            });
            self.current = done;
        }
        self.push(
            module,
            Instruction::Apply(Operator::CloneBox(CloneOp::Finish(ty)), vec![job]),
            pos,
        )
        .map(Some)
    }

    pub(super) fn box_method(
        &mut self,
        module: usize,
        owner: usize,
        place: Option<&BorrowInput>,
        call: Call<'_>,
        names: &Locals,
    ) -> Result<Option<usize>, Diagnostic> {
        let Ty::Struct(s) = &self.steps[owner].ty else {
            return Ok(None);
        };
        let guard = s.is_mutex_guard();
        if !(s.is_box() || guard && call.name != "into_inner")
            || !matches!(call.name, "as_ref" | "as_mut" | "into_inner")
        {
            return Ok(None);
        }
        let pos = call.pos;
        if s.object_trait().is_some() && call.name != "as_ref" {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "a boxed trait object exposes only its shared interface",
            ));
        }
        if !call.arguments.is_empty() || !call.types.is_empty() {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                format!("{} takes no arguments", call.name),
            ));
        }
        if s.object_trait().is_some() && s.box_payloads().len() > 1 {
            return self
                .push(
                    module,
                    Instruction::Apply(Operator::BoxTag, vec![owner]),
                    pos,
                )
                .map(Some);
        }
        let ty = self.project.expand_box_key(&s.0.arguments[0], pos)?;
        if call.name == "into_inner" {
            return self
                .push(
                    module,
                    Instruction::Apply(Operator::BoxTake(ty, self.owner_scope()), vec![owner]),
                    pos,
                )
                .map(Some);
        }
        let writable = call.name == "as_mut";
        if writable && let Some(place) = place {
            self.check_place_writable(&place.place, pos)?;
        }
        let value = self.push(
            module,
            Instruction::Apply(if guard { Operator::GuardRead } else { Operator::BoxRead(ty.clone()) }, vec![owner]),
            pos,
        )?;
        if let Some(input) = place {
            let mut reference = input.place.clone();
            for path in &mut reference.paths {
                let owner =
                    self.storage_witness(module, names.values[&path.root], &path.path, pos)?;
                path.path.push(Projection::BoxValue {
                    owner,
                    ty: ty.clone(),
                    writable,
                });
            }
            return self
                .reference_result(module, value, reference, pos)
                .map(Some);
        }
        Ok(Some(value))
    }
}
