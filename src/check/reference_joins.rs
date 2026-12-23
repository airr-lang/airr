//! A reference carries storage paths, and an SSA integer when control flow
//! selects among them. Neither the predicate nor the subscript is re-evaluated.
use super::references::{LocalReference, Locals, Projection, StoragePath};
use super::{Compiler, Diagnostic, Instruction, Operator, Position, Ty, Value};
use crate::value::{RustNumber, UnicodeScalar, Values};
use std::collections::{BTreeSet, HashMap};

// An inactive SSA edge needs the key's representation, but the selected
// projection never observes this value. Do not require Default on the key.
fn inactive_key(ty: &Ty) -> Option<Value> {
    Some(match ty {
        Ty::I64 => Value::I64(0),
        Ty::U8 => Value::U8(0),
        Ty::Usize => Value::Usize(0),
        Ty::RustNumber(RustNumber::I32) => Value::I32(0),
        Ty::RustNumber(RustNumber::U16) => Value::U16(0),
        Ty::RustNumber(RustNumber::U32) => Value::U32(0),
        Ty::RustNumber(RustNumber::U64) => Value::U64(0),
        Ty::Char => Value::Char(UnicodeScalar('\0')),
        Ty::Null => Value::Null,
        Ty::Bool => Value::Bool(false),
        Ty::String => Value::String(String::new().into()),
        Ty::ByteView => Value::ByteView(String::new().into(), 0, 0),
        Ty::Vector(e) => Value::Vector(e.clone(), Values(vec![])),
        Ty::Struct(s) => Value::Struct(
            s.clone(),
            Values(
                s.0.fields
                    .iter()
                    .map(|field| inactive_key(&field.ty))
                    .collect::<Option<_>>()?,
            ),
        ),
        Ty::Enum(e) => {
            let (tag, fields) = e.0.variants.iter().enumerate().find_map(|(i, v)| {
                Some((i, v.fields.iter().map(inactive_key).collect::<Option<_>>()?))
            })?;
            Value::Variant(e.clone(), tag, Values(fields))
        }
        _ => return None,
    })
}

impl Compiler<'_, '_> {
    pub(super) fn merge_reference(
        &mut self,
        module: usize,
        value: usize,
        exits: &[(usize, Option<LocalReference>)],
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let Some(places): Option<Vec<_>> = exits.iter().map(|(_, p)| p.as_ref()).collect() else {
            return self.value_result(module, value, pos);
        };
        if !places
            .iter()
            .flat_map(|p| p.candidates())
            .all(|p| names.values.contains_key(&p.root))
        {
            return self.value_result(module, value, pos);
        }
        let first = places[0];
        if places.iter().all(|p| *p == first) {
            return self.reference_result(module, value, first.clone(), pos);
        }
        let join = self.current;
        let blocks: Vec<_> = exits.iter().map(|e| e.0).collect();
        let mut offsets = Vec::new();
        let mut zeros = Vec::new();
        let mut count = 0;
        for (&block, place) in blocks.iter().zip(&places) {
            self.current = block;
            zeros.push(self.push(module, Instruction::Literal(Value::I64(0)), pos)?);
            offsets.push(self.offset_tag(module, place.tag, count, pos)?);
            count += place.paths.len();
        }
        self.current = join;
        let tag = self.join_integer(module, &blocks, &offsets, pos);
        let mut merged = LocalReference {
            tag: Some(tag),
            paths: vec![],
            guards: vec![],
        };
        for (i, place) in places.iter().enumerate() {
            for (paths, dest) in [
                (&place.paths, &mut merged.paths),
                (&place.guards, &mut merged.guards),
            ] {
                for p in paths {
                    let mut p = p.clone();
                    for projection in &mut p.path {
                        let mut lift = |operand: &mut usize| {
                            let mut values = zeros.clone();
                            values[i] = *operand;
                            *operand = self.join_integer(module, &blocks, &values, pos);
                        };
                        match projection {
                            Projection::Element { index, .. } => lift(index),
                            Projection::MapValue { key, .. }
                            | Projection::BorrowedStr { value: key, .. } => {
                                // Inactive arms still pass a value of the projected operand's type.
                                let ty = self.steps[*key].ty.clone();
                                let mut values = Vec::new();
                                for (j, &block) in blocks.iter().enumerate() {
                                    self.current = block;
                                    values.push(if j == i {
                                        *key
                                    } else {
                                        let value = inactive_key(&ty).ok_or_else(|| Diagnostic::new(
                                            "TypeError", pos, format!("cannot merge entry references with key {ty:?}")
                                        ))?;
                                        self.push(module, Instruction::Literal(value), pos)?
                                    });
                                }
                                self.current = join;
                                *key = self.join_operand(module, &blocks, &values, ty, pos);
                            }
                            Projection::Range { lo, hi, .. } => {
                                lift(lo);
                                lift(hi);
                            }
                            Projection::Version(witness) => lift(witness),
                            Projection::Field(_) | Projection::BoxValue { .. } => {}
                        }
                    }
                    self.refresh_storage(module, &mut p, 0, names, pos)?;
                    dest.push(p);
                }
            }
        }
        self.reference_result(module, value, merged, pos)
    }

    fn join_integer(
        &mut self,
        module: usize,
        blocks: &[usize],
        values: &[usize],
        pos: Position,
    ) -> usize {
        self.join_operand(module, blocks, values, Ty::I64, pos)
    }

    fn offset_tag(
        &mut self,
        module: usize,
        tag: Option<usize>,
        offset: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if let Some(tag) = tag
            && offset == 0
        {
            return Ok(tag);
        }
        let offset = self.push(module, Instruction::Literal(Value::I64(offset as i64)), pos)?;
        if let Some(tag) = tag {
            let result = self.push(
                module,
                Instruction::Apply(Operator::Add, vec![offset, tag]),
                pos,
            )?;
            // Each tag is less than the number of paths in the source program.
            self.steps[result].proven_safe = true;
            Ok(result)
        } else {
            Ok(offset)
        }
    }

    pub(super) fn refresh_storage(
        &mut self,
        module: usize,
        path: &mut StoragePath,
        start: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for i in start..path.path.len() {
            let (head, tail) = path.path.split_at_mut(i);
            match &mut tail[0] {
                Projection::Element { vector, .. }
                | Projection::Range { vector, .. }
                | Projection::BorrowedStr { source: vector, .. }
                | Projection::MapValue { map: vector, .. }
                | Projection::BoxValue { owner: vector, .. } => {
                    *vector = self.storage_witness(module, names.values[&path.root], head, pos)?;
                }
                Projection::Version(_) | Projection::Field(_) => {}
            }
        }
        Ok(())
    }

    fn append_path(
        &mut self,
        module: usize,
        path: &mut StoragePath,
        suffix: &[Projection],
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for p in suffix {
            match p {
                Projection::Element { index, vector, writable } => {
                    self.project_region(module, path, *index, None, *vector, pos)?;
                    if let Some(Projection::Element { writable: permission, .. }) = path.path.last_mut() {
                        *permission = *writable;
                    }
                }
                Projection::Range { lo, hi, vector } => {
                    self.project_region(module, path, *lo, Some(*hi), *vector, pos)?
                }
                Projection::Version(_) | Projection::Field(_)
                | Projection::BorrowedStr { .. }
                | Projection::MapValue { .. }
                | Projection::BoxValue { .. } => path.path.push(p.clone()),
            }
        }
        Ok(())
    }

    /// Substitute the actual places for the declared parameters. An unused
    /// candidate still constrains permissions, overlap and source validity.
    pub(super) fn rebase_return(
        &mut self,
        module: usize,
        returned: LocalReference,
        sources: &HashMap<&str, Option<LocalReference>>,
        names: &Locals,
        pos: Position,
    ) -> Result<Option<LocalReference>, Diagnostic> {
        if !returned
            .candidates()
            .all(|p| sources.contains_key(p.root.as_str()))
        {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "reference return must originate from a declared parameter or its projections",
            ));
        }
        if sources.values().any(Option::is_none) {
            return Ok(None);
        }
        let mut result = LocalReference {
            tag: None,
            paths: vec![],
            guards: vec![],
        };
        let mut offsets = Vec::new();
        for p in &returned.paths {
            let actual = sources[p.root.as_str()].as_ref().unwrap();
            if returned.paths.len() > 1 {
                offsets.push(self.offset_tag(module, actual.tag, result.paths.len(), pos)?);
            }
            for mut path in actual.paths.clone() {
                path.readonly |= p.readonly;
                let start = path.path.len();
                self.append_path(module, &mut path, &p.path, pos)?;
                if actual.paths.len() > 1 {
                    self.refresh_storage(module, &mut path, start, names, pos)?;
                }
                result.paths.push(path);
            }
            result.guards.extend_from_slice(&actual.guards);
        }
        for p in &returned.guards {
            let actual = sources[p.root.as_str()].as_ref().unwrap();
            for mut path in actual.paths.clone() {
                path.readonly |= p.readonly;
                let start = path.path.len();
                self.append_path(module, &mut path, &p.path, pos)?;
                if actual.paths.len() > 1 {
                    self.refresh_storage(module, &mut path, start, names, pos)?;
                }
                result.guards.push(path);
            }
            result.guards.extend_from_slice(&actual.guards);
        }
        for (&name, source) in sources {
            if !returned.candidates().any(|p| p.root == name) {
                result
                    .guards
                    .extend(source.as_ref().unwrap().candidates().cloned());
            }
        }
        result.tag = if returned.paths.len() == 1 {
            sources[returned.paths[0].root.as_str()]
                .as_ref()
                .unwrap()
                .tag
        } else if returned.paths.len() == result.paths.len() {
            returned.tag
        } else {
            Some(
                self.choose(module, returned.tag.unwrap(), offsets.len(), pos, |_, i| {
                    Ok(vec![offsets[i]])
                })?[0],
            )
        };
        Ok(Some(result))
    }

    pub(super) fn read_choice(
        &mut self,
        module: usize,
        place: &LocalReference,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let read = |this: &mut Self, i: usize| {
            let p = &place.paths[i];
            this.read_path(module, names.values[&p.root], &p.path, pos)
        };
        if let Some(tag) = place.tag {
            Ok(self.choose(module, tag, place.paths.len(), pos, |this, i| {
                Ok(vec![read(this, i)?])
            })?[0])
        } else {
            read(self, 0)
        }
    }

    pub(super) fn write_choice(
        &mut self,
        module: usize,
        place: &LocalReference,
        value: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if let Some(tag) = place.tag {
            let roots: Vec<_> = place
                .paths
                .iter()
                .map(|p| &p.root)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            let values = self.choose(module, tag, place.paths.len(), pos, |this, i| {
                let p = &place.paths[i];
                let updated =
                    this.update_path(module, names.values[&p.root], &p.path, value, names, pos)?;
                Ok(roots
                    .iter()
                    .map(|n| {
                        if **n == p.root {
                            updated
                        } else {
                            names.values[*n]
                        }
                    })
                    .collect())
            })?;
            for (root, new) in roots.into_iter().zip(values) {
                self.write_root(root, names.values[root], new, names, pos)?;
            }
            Ok(())
        } else {
            let p = &place.paths[0];
            let root = names.values[&p.root];
            let new = self.update_path(module, root, &p.path, value, names, pos)?;
            self.write_root(&p.root, root, new, names, pos)
        }
    }
}
