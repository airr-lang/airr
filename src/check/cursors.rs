use super::{
    BorrowInput, Call, Compiler, Diagnostic, Instruction, LocalReference, Locals, Operator,
    Position, Ty, Value, places::Origin,
};
use crate::{
    modules::Item,
    value::{ErrorSet, Layout, RecordType},
};
use std::collections::{BTreeSet, HashMap, HashSet};

struct Source {
    place: LocalReference,
    vector: usize,
    frame: Option<usize>,
    loops: Vec<usize>,
    lookup: Option<(usize, bool)>,
}

#[derive(Default)]
pub(super) struct Cursors {
    sources: HashMap<String, Source>,
    yielded: HashMap<usize, Origin>,
    windows: HashMap<usize, LocalReference>,
    next: HashMap<Origin, Origin>,
    indices: HashMap<usize, Origin>,
}

impl Cursors {
    pub fn include_roots(&self, names: &Locals, written: &mut BTreeSet<String>) {
        for source in self.sources.values() {
            written.extend(
                source
                    .place
                    .paths
                    .iter()
                    .filter(|p| names.values.contains_key(&p.root))
                    .map(|p| p.root.clone()),
            );
        }
    }

    pub fn advance(&mut self, option: usize, before: Origin, after: Origin) {
        self.yielded.insert(option, before.clone());
        self.next.insert(after, before);
    }
}

impl Compiler<'_, '_> {
    pub(super) fn cursor_source<'s>(
        &self,
        ty: &'s Ty,
        item: &str,
        pos: Position,
    ) -> Option<&'s str> {
        let Ty::Struct(record) = ty else { return None };
        if record.0.name != item {
            return None;
        }
        let Item::Struct(m, _) = self.project.std_item(&["slice", item], pos).ok()? else {
            return None;
        };
        if record.0.module != self.project.modules[m].identity {
            return None;
        }
        let [_, Ty::Struct(marker)] = &record.0.arguments[..] else {
            return None;
        };
        let [Ty::Errors(source)] = &marker.0.arguments[..] else {
            return None;
        };
        if !record.is_cursor_loan() {
            return None;
        }
        source.0.first().map(String::as_str)
    }

    pub(super) fn mutable_cursor(
        &mut self,
        module: usize,
        receiver: usize,
        place: Option<&BorrowInput>,
        call: Call<'_>,
        names: &Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        if !call.arguments.is_empty() || !call.types.is_empty() {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "iter_mut takes no arguments",
            ));
        }
        let ty = self.slice_source(module, receiver, place, names, call, None)?;
        let index = self.push(module, Instruction::Literal(Value::I64(0)), pos)?;
        let length = self.push(
            module,
            Instruction::Apply(Operator::Length, vec![receiver]),
            pos,
        )?;
        self.push(
            module,
            Instruction::Apply(Operator::Construct(ty), vec![index, length]),
            pos,
        )
    }

    pub(super) fn windows_mut(
        &mut self,
        module: usize,
        receiver: usize,
        place: Option<&BorrowInput>,
        call: Call<'_>,
        ids: &[usize],
        names: &Locals,
    ) -> Result<usize, Diagnostic> {
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                "windows_mut infers the element type",
            ));
        }
        let width = super::bind_arguments(call.name, &["width"], call.arguments, ids, call.pos)?[0];
        let ty = self.slice_source(module, receiver, place, names, call, None)?;
        let start = self.push(module, Instruction::Literal(Value::I64(0)), call.pos)?;
        let length = self.push(
            module,
            Instruction::Apply(Operator::Length, vec![receiver]),
            call.pos,
        )?;
        let cursor = self.push(
            module,
            Instruction::Apply(Operator::Construct(ty), vec![start, length, width]),
            call.pos,
        )?;
        self.source_site(module, call.pos, cursor, None);
        Ok(cursor)
    }

    pub(super) fn lending_next(
        &mut self,
        module: usize,
        receiver: usize,
        input: Option<BorrowInput>,
        call: Call<'_>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let input = input.ok_or_else(|| {
            Diagnostic::new(
                "BorrowError",
                pos,
                "a lending iterator needs a live cursor binding",
            )
        })?;
        if !call.types.is_empty() || !call.arguments.is_empty() {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "next takes no arguments",
            ));
        }
        let target = self
            .project
            .std_item(&["slice", "LendingIterator", "next"], pos)?;
        let result = self.call(
            module,
            Some(super::Target::Item(target)),
            Call {
                places: &[Some(input.clone())],
                arguments: &[crate::parser::Argument {
                    label: None,
                    access: crate::parser::Access::Receiver,
                }],
                ..call
            },
            vec![receiver],
            names,
        )?;
        let mut guard = input.place;
        for path in &mut guard.paths {
            path.path
                .push(super::references::Projection::Field("index".into()));
            let witness =
                self.storage_witness(module, names.values[&path.root], &path.path, pos)?;
            path.path
                .push(super::references::Projection::Version(witness));
        }
        self.cursors.windows.insert(self.original_id(result), guard);
        self.source_site(module, pos, result, Some(super::Target::Item(target)));
        Ok(result)
    }

    // A user-defined LendingIterator can advance a cursor in one of
    // its fields. Its window must keep the actual caller's field and
    // the original step witness, not a local named 'self'.
    pub(super) fn forward_window(
        &mut self,
        module: usize,
        result: usize,
        call: Call<'_>,
        names: &Locals,
    ) -> Result<(), Diagnostic> {
        let id = self.original_id(result);
        let Some(guard) = self.cursors.windows.get(&id).cloned() else {
            return Ok(());
        };
        let receiver = call.places.first().and_then(Option::as_ref).ok_or_else(|| {
            Diagnostic::new("BorrowError", call.pos, "a lending iterator needs a live cursor binding")
        })?;
        let sources = HashMap::from([("self", Some(receiver.place.clone()))]);
        let guard = self.rebase_return(module, guard, &sources, names, call.pos)?
            .expect("the receiver has a place");
        self.validate_place(module, &guard, names, call.pos)?;
        self.cursors.windows.insert(id, guard);
        Ok(())
    }

    pub(super) fn slice_lookup(
        &mut self,
        module: usize,
        receiver: usize,
        place: Option<&BorrowInput>,
        call: Call<'_>,
        ids: &[usize],
        names: &Locals,
    ) -> Result<usize, Diagnostic> {
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new("TypeError", call.pos, "slice lookup infers the element type"));
        }
        let index = if matches!(call.name, "get" | "get_mut") {
            super::bind_arguments(call.name, &["index"], call.arguments, ids, call.pos)?[0]
        } else {
            super::bind_arguments(call.name, &[], call.arguments, ids, call.pos)?;
            if matches!(call.name, "last" | "last_mut") {
                // Empty vectors produce -1, which SliceSlot handles as None.
                let len = self.push(module, Instruction::Apply(Operator::Length, vec![receiver]), call.pos)?;
                let one = self.push(module, Instruction::Literal(Value::I64(1)), call.pos)?;
                self.push(module, Instruction::Apply(Operator::WrappingSub, vec![len, one]), call.pos)?
            } else {
                self.push(module, Instruction::Literal(Value::I64(0)), call.pos)?
            }
        };
        let ty = self.slice_source(
            module,
            receiver,
            place,
            names,
            call,
            Some((index, matches!(call.name, "get_mut" | "first_mut" | "last_mut"))),
        )?;
        let option = self.option_of(Ty::Struct(ty), call.pos)?;
        let result = self.push(module, Instruction::Apply(Operator::SliceSlot(Ty::Enum(option)), vec![receiver, index]), call.pos)?;
        self.source_site(module, call.pos, result, None);
        Ok(result)
    }

    fn slice_source(
        &mut self,
        module: usize,
        receiver: usize,
        place: Option<&BorrowInput>,
        names: &Locals,
        call: Call<'_>,
        lookup: Option<(usize, bool)>,
    ) -> Result<RecordType, Diagnostic> {
        let pos = call.pos;
        let input = place.ok_or_else(|| {
            Diagnostic::new("BorrowError", pos, format!("{} requires live storage", call.name))
        })?;
        if lookup.is_none_or(|(_, writable)| writable) {
            self.check_place_writable(&input.place, pos)?;
        }
        if !self.current_argument(input, names) {
            return Err(Diagnostic::new("BorrowError", pos, "slice changed during argument evaluation"));
        }
        self.validate_place(module, &input.place, names, pos)?;
        let key = format!("#slice{}", self.steps.len());
        let element = self.steps[receiver]
            .ty
            .vector_element()
            .expect("checked vector");
        let item = if lookup.is_some() {
            "MutElement"
        } else if call.name == "windows_mut" {
            "WindowsMut"
        } else {
            "IterMut"
        };
        let Item::Struct(m, i) = self.project.std_item(&["slice", item], pos)? else {
            return Err(Diagnostic::compiler("missing slice loan type"));
        };
        let marker = Ty::Struct(RecordType(std::sync::Arc::new(Layout {
            module: "<builtin>".into(),
            name: "SliceSource".into(),
            arguments: vec![Ty::Errors(ErrorSet(vec![key.clone()]))],
            fields: vec![],
        })));
        let ty = self
            .project
            .record_type(m, i, vec![element, marker], &mut vec![])?;
        self.cursors.sources.insert(
            key,
            Source {
                place: input.place.clone(),
                vector: receiver,
                frame: self.calls.last().map(|f| f.first_step),
                lookup,
                loops: self.loops.iter().map(|l| l.header).collect(),
            },
        );
        Ok(ty)
    }

    pub(super) fn is_slice_lookup(&self, ty: &Ty, pos: Position) -> bool {
        self.cursor_source(ty, "MutElement", pos)
            .and_then(|k| self.cursors.sources.get(k))
            .is_some_and(|s| s.lookup.is_some())
    }

    pub(super) fn resolve_slice_payload(
        &mut self,
        module: usize,
        payload: usize,
        option: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let ty = &self.steps[payload].ty;
        if !self.is_slice_lookup(ty, pos) && self.cursor_source(ty, "MutWindow", pos).is_none() {
            return Ok(payload);
        }
        let place = self.cursor_element(module, payload, Some(option), names, pos)?;
        let value = self.read_reference(module, &place, names, pos)?;
        self.reference_result(module, value, place, pos)
    }

    pub(super) fn cursor_element(
        &mut self,
        module: usize,
        element: usize,
        option: Option<usize>,
        names: &Locals,
        pos: Position,
    ) -> Result<LocalReference, Diagnostic> {
        let window = self.cursor_source(&self.steps[element].ty, "MutWindow", pos);
        let lending = window.is_some();
        let Some(source) = window.or_else(|| self.cursor_source(&self.steps[element].ty, "MutElement", pos))
            .and_then(|k| self.cursors.sources.get(k))
        else {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "ref requires an element from a writable cursor",
            ));
        };
        let Ty::Struct(marker) = &self.steps[element].ty else {
            unreachable!()
        };
        if self.steps[source.vector].ty.vector_element().as_ref() != marker.0.arguments.first() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "cursor element type differs from its source",
            ));
        }
        if source.frame != self.calls.last().map(|f| f.first_step)
            || !self
                .loops
                .iter()
                .map(|l| l.header)
                .take(source.loops.len())
                .eq(source.loops.iter().copied())
            || source
                .place
                .paths
                .iter()
                .any(|p| !names.values.contains_key(&p.root))
        {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "writable cursor outlived its source",
            ));
        }
        let mut place = source.place.clone();
        let vector = source.vector;
        let lookup = source.lookup;
        if lending {
            let guard = option
                .and_then(|id| self.cursors.windows.get(&self.original_id(id)))
                .ok_or_else(|| {
                    Diagnostic::new(
                        "BorrowError",
                        pos,
                        "cannot prove the originating lending cursor is still valid",
                    )
                })?;
            place.guards.extend(guard.candidates().cloned());
            let start = self.push(
                module,
                Instruction::Apply(Operator::Field("start".into()), vec![element]),
                pos,
            )?;
            let end = self.push(
                module,
                Instruction::Apply(Operator::Field("end".into()), vec![element]),
                pos,
            )?;
            for path in &mut place.paths {
                self.project_region(module, path, start, Some(end), vector, pos)?;
            }
            self.validate_place(module, &place, names, pos)?;
            return Ok(place);
        }
        let index = match lookup {
            Some((index, _)) if self.steps[index].ty == Ty::I64 => index,
            _ => self.push(module, Instruction::Apply(Operator::Field("index".into()), vec![element]), pos)?,
        };
        if let Some(origin) = option
            .and_then(|id| self.cursors.yielded.get(&self.original_id(id)))
            .cloned()
        {
            self.cursors.indices.insert(index, origin);
        }
        // A cursor over a subrange must check its local index before
        // translating to an index in the enclosing vector.
        if place.paths.iter().any(|path| {
            matches!(
                path.path.last(),
                Some(super::references::Projection::Range { .. })
            )
        }) {
            self.push(
                module,
                Instruction::Apply(Operator::Index, vec![vector, index]),
                pos,
            )?;
        }
        for path in &mut place.paths {
            self.project_region(module, path, index, None, vector, pos)?;
            if matches!(lookup, Some((_, false)))
                && let Some(super::references::Projection::Element { writable, .. }) = path.path.last_mut()
            {
                *writable = false;
            }
        }
        self.validate_place(module, &place, names, pos)?;
        Ok(place)
    }

    pub(super) fn cursor_indices_distinct(&self, a: usize, b: usize) -> bool {
        let (Some(a), Some(b)) = (self.cursors.indices.get(&a), self.cursors.indices.get(&b))
        else {
            return false;
        };
        // next advances monotonically. A saturated index cannot name an
        // existing element, because vector lengths fit in signed i64.
        let follows = |mut later: Origin, earlier: &Origin| {
            let mut seen = HashSet::new();
            while seen.insert(later.clone()) {
                let Some(prev) = self.cursors.next.get(&later) else {
                    return false;
                };
                if prev == earlier {
                    return true;
                }
                later = prev.clone();
            }
            false
        };
        a != b && (follows(a.clone(), b) || follows(b.clone(), a))
    }
}
