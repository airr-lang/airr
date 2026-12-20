use super::references::{LocalReference, Projection, StoragePath};
use super::{
    BorrowInput, Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, Terminator,
    Ty, Value, bind_arguments,
};
use crate::{
    modules::Item,
    value::{EnumType, HashOp, RecordType},
};
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Clone, Default, PartialEq)]
struct NativeOrigins {
    owners: Vec<(String, usize)>,
    inherited: Vec<usize>,
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct MapScope {
    frame: usize,
    parameters: HashMap<String, String>,
    string_parameters: HashMap<String, NativeOrigins>,
    outer: HashMap<String, usize>,
    pub(super) temporaries: Vec<(String, usize)>,
}

impl MapScope {
    fn parameter_guard(&self, name: &str) -> String {
        format!("#borrow-parameter:{}:{name}", self.frame)
    }

    fn root(&self, name: &str) -> String {
        self.parameters.get(name).cloned().unwrap_or_else(|| {
            if self.frame == 0 {
                name.into()
            } else {
                format!("#{}:{name}", self.frame)
            }
        })
    }
}

#[derive(Default)]
pub(super) struct MapBorrows {
    loans: HashMap<usize, Vec<(String, usize)>>,
    // Rust records and pending futures can inherit loans from another record,
    // including one selected at a loop header.
    native_sources: HashMap<usize, Vec<usize>>,
    parameter_guards: HashSet<String>,
    uses: Vec<MapUse>,
    exclusive: Vec<(usize, String, usize, Position, usize)>,
    has_borrowing_futures: bool,
    has_mutex_loans: bool,
    guard_writes: std::cell::RefCell<Vec<GuardWrite>>,
    next_frame: usize,
}

struct GuardWrite {
    guard: usize,
    live: Option<usize>,
    binding: String,
    root: String,
    block: usize,
    pos: Position,
}

struct MapUse {
    value: usize,
    module: usize,
    pos: Position,
    block: usize,
    versions: HashMap<String, usize>,
}

fn source(place: &BorrowInput, names: &Locals) -> Option<String> {
    let [path] = place.place.paths.as_slice() else {
        return None;
    };
    path_source(path, names)
}

fn path_source(path: &StoragePath, names: &Locals) -> Option<String> {
    let mut name = names.maps.root(&path.root);
    for p in &path.path {
        let Projection::Field(f) = p else { return None };
        name.push('$');
        name.push_str(f);
    }
    Some(name)
}

// Compile an explicit key method once for its Rust impl, using the same
// trait resolution and body checking as an ordinary AirR call.
pub(crate) fn key_method(project: &super::Project<'_>, ty: &Ty, equality: bool) -> Result<super::Checked, Diagnostic> {
    let pos = Position::START;
    let mut compiler = Compiler::new(project);
    let (path, arity): (&[&str], _) = if equality { (&["cmp", "PartialEq", "eq"], 2) } else { (&["hash", "hash_input"], 1) };
    let item = project.std_item(path, pos)?;
    let args = (0..arity).map(|_| compiler.parameter(0, ty.clone(), pos)).collect();
    let mut locals = Locals::default();
    let value = compiler.call(0, Some(super::Target::Item(item)), Call {
        name: path.last().unwrap(), places: &vec![None; arity], arguments: &vec![Default::default(); arity], types: &[], pos,
    }, args, &mut locals)?;
    compiler.finish(value, 0, &locals)
}

impl Compiler<'_, '_> {
    pub(super) fn native_key(&self, ty: &Ty) -> bool {
        !self.const_eval && (!self.project.cfg.single_file || self.project.record_native_calls)
            && !self.project.cfg.is_ts() && match ty {
                Ty::Struct(s) => s.named_layout(),
                Ty::Enum(e) => e.0.arguments.is_empty(),
                _ => false,
            }
    }

    pub(super) fn custom_equality(
        &mut self, module: usize, op: &Operator, args: &[usize], pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        let [lhs, rhs] = args[..] else { return Ok(None) };
        let ty = &self.steps[lhs].ty;
        if *ty != self.steps[rhs].ty || ty.has_inference() {
            return Ok(None);
        }
        let negative = matches!(op, Operator::Ne | Operator::AssertNe);
        let (name, method, ids) = match ty {
            Ty::Hash(table) if !self.native_key(table.key()) && !self.project.structural_trait(table.key(), "PartialEq") => {
                self.project.check_hash_key(table, pos)?;
                let name = "same_entries";
                let method = self.project.std_item(&["hash", name], pos)?;
                let ids = args.iter().map(|&id| self.push(module,
                    Instruction::Apply(Operator::Hash(HashOp::Entries), vec![id]), pos
                )).collect::<Result<Vec<_>, _>>()?;
                (name, method, ids)
            }
            Ty::Struct(_) | Ty::Enum(_) if !self.native_key(ty) && !self.project.structural_trait(ty, "PartialEq")
                && self.project.implements_key_trait(ty, "PartialEq", pos)? => {
                let name = if negative { "ne" } else { "eq" };
                (name, self.project.std_item(&["cmp", "PartialEq", name], pos)?, args.to_vec())
            }
            _ => return Ok(None),
        };
        let mut value = self.call(module, Some(super::Target::Item(method)), Call {
            name, places: &[None, None], arguments: &[Default::default(), Default::default()],
            types: &[], pos,
        }, ids, &mut Locals::default())?;
        if name == "same_entries" && negative {
            value = self.push(module, Instruction::Apply(Operator::Not, vec![value]), pos)?;
        }
        if matches!(op, Operator::AssertEq | Operator::AssertNe) {
            value = self.push(module, Instruction::Apply(Operator::Assert, vec![value]), pos)?;
        }
        Ok(Some(value))
    }

    fn key_helper(
        &mut self, module: usize, table: usize, input: usize, name: &str, pos: Position,
    ) -> Result<usize, Diagnostic> {
        let keys = self.push(module, Instruction::Apply(Operator::Hash(HashOp::Keys), vec![table]), pos)?;
        let item = self.project.std_item(&["hash", name], pos)?;
        self.call(module, Some(super::Target::Item(item)), Call {
            name, places: &[None, None], arguments: &[Default::default(), Default::default()],
            types: &[], pos,
        }, vec![keys, input], &mut Locals::default())
    }

    pub(super) fn borrowed_hash_query(
        &self, table: &crate::value::HashType, query: &Ty, pos: Position,
    ) -> Result<bool, Diagnostic> {
        if table.accepts_query(query) || query.has_inference() {
            return Ok(false);
        }
        let Item::Trait(borrow) = self.project.std_item(&["borrow", "Borrow"], pos)? else {
            return Ok(false);
        };
        let candidates = self.project.candidates(borrow, table.key(), Some(std::slice::from_ref(query)), pos)?;
        if candidates.len() != 1 {
            return Ok(false);
        }
        self.project.check_hash_key(table, pos)?;
        if !self.project.implements_key_trait(query, "Eq", pos)? || !self.project.implements_key_trait(query, "Hash", pos)? {
            return Err(Diagnostic::new("TypeError", pos, format!("borrowed key {query:?} must implement Eq + Hash")));
        }
        Ok(true)
    }

    pub(super) fn hash_lookup(
        &mut self, module: usize, instruction: &Instruction, pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        let args = match instruction {
            Instruction::Apply(Operator::Hash(op), args) if op.accepts_borrowed_key() => args,
            Instruction::RustCall(f, args) if f.path.starts_with("::std::collections::")
                && matches!(f.path.rsplit("::").next(), Some("get" | "contains" | "contains_key" | "remove" | "take")) => args,
            _ => return Ok(None),
        };
        let [map, q] = args[..] else { return Ok(None) };
        let Ty::Hash(table) = self.steps[map].ty.clone() else { return Ok(None) };
        if !self.borrowed_hash_query(&table, &self.steps[q].ty, pos)? {
            return Ok(None);
        }
        if self.native_key(table.key()) && self.project.has_borrowed_projection(table.key(), &self.steps[q].ty) {
            return Ok(None);
        }
        let found = self.key_helper(module, map, q, "borrowed_key", pos)?;
        let tag = self.push(module, Instruction::Apply(Operator::Discriminant, vec![found]), pos)?;
        let Ty::Enum(option) = &self.steps[found].ty else { unreachable!() };
        let some = option.0.variants.iter().position(|v| v.name == "Some").expect("Option");
        let value = self.choose(module, tag, 2, pos, |this, arm| {
            let result = if arm == some {
                let key = this.push(module, Instruction::Apply(Operator::Payload(some, 0), vec![found]), pos)?;
                let op = match instruction {
                    Instruction::Apply(op, _) => Instruction::Apply(op.clone(), vec![map, key]),
                    Instruction::RustCall(f, _) => Instruction::RustCall(f.clone(), vec![map, key]),
                    _ => unreachable!(),
                };
                this.push(module, op, pos)?
            } else {
                let (ty, write) = match instruction {
                    Instruction::Apply(Operator::Hash(HashOp::Contains), _) => (Ty::Bool, false),
                    Instruction::Apply(Operator::Hash(HashOp::SetRemove), _) => (Ty::Bool, true),
                    Instruction::Apply(Operator::Hash(HashOp::Remove), _) => return Ok(vec![map]),
                    Instruction::Apply(Operator::Hash(HashOp::Previous(e) | HashOp::Get(e, _)), _) => (Ty::Enum(e.clone()), false),
                    Instruction::RustCall(f, _) => {
                        let sig = f.signature.as_ref().expect("checked Rust signature");
                        (sig.output.airr(this.project, pos)?, sig.has_writebacks())
                    }
                    _ => unreachable!(),
                };
                let miss = match ty {
                    Ty::Bool => this.push(module, Instruction::Literal(Value::Bool(false)), pos)?,
                    Ty::Enum(e) => {
                        let none = e.0.variants.iter().position(|v| v.name == "None").ok_or_else(|| Diagnostic::compiler("expected Option"))?;
                        this.push(module, Instruction::Literal(Value::Variant(e, none, crate::value::Values(vec![]))), pos)?
                    }
                    _ => return Err(Diagnostic::compiler("unexpected hash query result")),
                };
                if write {
                    let tuple = RecordType::tuple(vec![this.steps[miss].ty.clone(), Ty::Hash(table.clone())]);
                    this.push(module, Instruction::Apply(Operator::Construct(tuple), vec![miss, map]), pos)?
                } else { miss }
            };
            Ok(vec![result])
        })?[0];
        Ok(Some(value))
    }

    pub(super) fn hash_operand(
        &mut self, module: usize, map: usize, key: usize, query: bool, temporary: bool, pos: Position,
    ) -> Result<usize, Diagnostic> {
        let Ty::Hash(t) = self.steps[map].ty.clone() else { unreachable!() };
        let key = self.normalize_hash_key(module, t.key(), key, query, temporary, pos)?;
        if self.steps[key].ty == *t.key() && !self.native_key(t.key())
            && (!self.project.structural_trait(t.key(), "PartialEq") || !self.project.structural_trait(t.key(), "Hash")) {
            self.project.check_hash_key(&t, pos)?;
            return self.key_helper(module, map, key, "resident_key", pos);
        }
        Ok(key)
    }

    // Both the AirR methods and imported std methods infer a bare integer
    // literal from K. A borrowed query may also arrive through a Ref<T>.
    fn normalize_hash_key(
        &mut self,
        module: usize,
        ty: &Ty,
        key: usize,
        query: bool,
        temporary: bool,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if query {
            let value = self.read_referent(module, key, pos)?.unwrap_or(key);
            if value != key {
                return Ok(value);
            }
        } else {
            self.require_owned_slice(module, key, pos)?;
        }
        if temporary && let Instruction::Literal(Value::I64(n)) = self.steps[key].instruction {
            let value = match ty {
                Ty::RustNumber(crate::value::RustNumber::I32) => {
                    Value::I32(i32::try_from(n).map_err(|_| {
                        Diagnostic::new("OverflowError", pos, "literal outside i32 range")
                    })?)
                }
                t if t.unsigned_bits().is_some() => {
                    super::unsigned_literal(t, &n.to_string(), pos)?
                }
                _ => return Ok(key),
            };
            return self.push(module, Instruction::Literal(value), pos);
        }
        Ok(key)
    }

    // A saved Entry carries the capability to update its map. When inlining
    // a call, carry that storage into the callee and write it back on return.
    pub(super) fn entry_arguments(
        &mut self,
        module: usize,
        ids: &[usize],
        names: &Locals,
        locals: &mut Locals,
        pos: Position,
    ) -> Result<Vec<(String, LocalReference, usize)>, Diagnostic> {
        let mut writes = self.forward_callback_sources(module, ids, names, locals, pos)?;
        let mut origins = BTreeSet::new();
        for &id in ids {
            if self.steps[id].ty.carries_entry() {
                origins.extend(
                    self.loans_for(id, &self.reachable_predecessors().1)
                        .into_iter()
                        .map(|(root, _)| root),
                );
            }
        }
        for origin in origins {
            if locals
                .maps
                .parameters
                .values()
                .any(|source| source == &origin)
            {
                continue;
            }
            let Some((name, suffix)) = Self::local_source(&origin, names) else {
                continue;
            };
            let mut place = names.location(name).expect("live map root");
            place.paths[0].path.extend(
                suffix
                    .split('$')
                    .skip(1)
                    .map(|field| Projection::Field(field.into())),
            );
            let map = self.read_reference(module, &place, names, pos)?;
            let local = format!("#entry-source:{origin}");
            locals.maps.parameters.insert(local.clone(), origin);
            locals.values.insert(local.clone(), map);
            writes.push((local, place, map));
        }
        Ok(writes)
    }

    pub(super) fn include_entry_writes(&self, names: &Locals, written: &mut BTreeSet<String>) {
        if self.map_borrows.loans.is_empty() {
            return;
        }
        let mut owners = vec![];
        for name in written.iter() {
            if let Some(id) = names.values.get(name)
                && self.steps[*id].ty.carries_entry()
            {
                for (root, _) in self.loans_for(*id, &self.reachable_predecessors().1) {
                    if let Some((local, _)) = Self::local_source(&root, names) {
                        owners.push(local.to_owned());
                    }
                }
            }
        }
        written.extend(owners);
    }

    pub(super) fn check_exclusive_map_args(
        &mut self,
        module: usize,
        ids: &[usize],
        index: usize,
        input: &BorrowInput,
        names: &Locals,
        pos: Position,
    ) {
        for (i, &id) in ids.iter().enumerate() {
            if i != index && self.steps[id].ty.carries_borrow() {
                for path in input.place.candidates() {
                    if let Some(root) = path_source(path, names) {
                        self.map_borrows
                            .exclusive
                            .push((id, root, module, pos, self.current));
                    }
                }
            }
        }
    }

    pub(super) fn note_mutex_write(&self, place: &LocalReference, names: &Locals, pos: Position) {
        if !self.map_borrows.has_mutex_loans {
            return;
        }
        let mut writes = self.map_borrows.guard_writes.borrow_mut();
        for path in place.candidates() {
            let Some(root) = path_source(path, names) else {
                continue;
            };
            for (name, &guard) in &names.values {
                if self.steps[guard].ty.contains_guard() {
                    writes.push(GuardWrite {
                        guard,
                        live: names.values.get(&super::ownership::flag(name)).copied(),
                        binding: name.clone(),
                        root: root.clone(),
                        block: self.current,
                        pos,
                    });
                }
            }
        }
    }

    fn local_source<'n, 'o>(origin: &'o str, names: &'n Locals) -> Option<(&'n str, &'o str)> {
        names
            .values
            .keys()
            .filter_map(|name| {
                let qualified = names.maps.root(name);
                let suffix = origin.strip_prefix(&qualified)?;
                (suffix.is_empty() || suffix.starts_with('$')).then_some((name.as_str(), suffix))
            })
            .min_by_key(|(_, suffix)| suffix.len())
    }
    fn map_versions(&self, names: &Locals) -> HashMap<String, usize> {
        let mut versions = names.maps.outer.clone();
        versions.extend(
            names
                .values
                .iter()
                .filter(|(name, id)| {
                    // A suspended call can also hold a reference to a scalar.
                    self.map_borrows.has_borrowing_futures
                        || name.starts_with("#live:")
                        || matches!(
                            self.steps[**id].ty,
                            Ty::Hash(_) | Ty::Struct(_) | Ty::String | Ty::Vector(_) | Ty::RustObject(_)
                        )
                })
                .map(|(name, &id)| {
                    let name = match name.strip_prefix("#live:") {
                        Some(owner) => super::ownership::flag(&names.maps.root(owner)),
                        None => names.maps.root(name),
                    };
                    (name, id)
                }),
        );
        versions.extend(names.maps.temporaries.iter().cloned());
        for name in names.maps.string_parameters.keys() {
            if let Some(&value) = names.values.get(name) {
                versions.insert(names.maps.parameter_guard(name), value);
            }
        }
        versions
    }

    pub(super) fn call_map_scope(&mut self, names: &Locals) -> MapScope {
        self.map_borrows.next_frame += 1;
        MapScope {
            frame: self.map_borrows.next_frame,
            parameters: Default::default(),
            string_parameters: Default::default(),
            temporaries: vec![],
            outer: if self.map_borrows.loans.is_empty() {
                HashMap::new()
            } else {
                self.map_versions(names)
            },
        }
    }

    pub(super) fn map_parameter(
        &mut self,
        locals: &mut Locals,
        name: &str,
        value: usize,
        input: Option<&BorrowInput>,
        names: &mut Locals,
        site: (usize, Position),
    ) -> Result<(), Diagnostic> {
        if let (Some(region), Some(actual)) = (self.scopes.last(), input)
            && let Some(origin) = self.scoped_source(region, &actual.place, names)
        {
            locals.scoped_sources.insert(name.into(), origin);
        }
        if let Some(key) = input.and_then(|p| source(p, names)) {
            locals.maps.parameters.insert(name.into(), key);
        } else if input.is_none()
            && !self.steps[value].static_text
            && matches!(
                self.steps[value].ty,
                Ty::Struct(_) | Ty::Vector(_) | Ty::String
            )
        {
            // A temporary owner lives through the caller's statement.
            let origin = format!("#temporary:{value}");
            names.maps.temporaries.push((origin.clone(), value));
            locals.maps.parameters.insert(name.into(), origin);
        }
        // A projected string may itself borrow several caller locations. Keep
        // those origins when a borrowed formal is used to make a record or Future.
        if self.steps[value].ty == Ty::String {
            let derived = match input {
                None => self.steps[value].static_text,
                Some(input) => {
                    input.place.candidates().all(|p| {
                        p.path.iter().all(|v| {
                            matches!(v, Projection::Field(_) | Projection::BorrowedStr { .. })
                        })
                    }) && (input.place.candidates().count() > 1
                        || input.place.candidates().any(|p| {
                            names.maps.string_parameters.contains_key(&p.root)
                                || p.root.starts_with("#static:")
                                || self.steps[names.values[&p.root]].ty.carries_borrow()
                                || p.path
                                    .iter()
                                    .any(|v| matches!(v, Projection::BorrowedStr { .. }))
                        }))
                }
            };
            if derived {
                let mut origins = NativeOrigins::default();
                if let Some(input) = input {
                    self.string_origins(site.0, input, names, site.1, &mut origins)?;
                    locals.maps.outer.extend(self.map_versions(names));
                }
                self.map_borrows
                    .parameter_guards
                    .insert(locals.maps.parameter_guard(name));
                locals.maps.string_parameters.insert(name.into(), origins);
            }
        }
        Ok(())
    }

    fn may_borrow(&self, id: usize) -> bool {
        fn carries_capture(ty: &Ty) -> bool {
            match ty {
                Ty::Closure(_) => true,
                Ty::Struct(r) => {
                    r.0.name == "Iter" || r.0.fields.iter().any(|f| carries_capture(&f.ty))
                }
                _ => false,
            }
        }
        let ty = &self.steps[id].ty;
        ty.carries_borrow()
            || self.steps[id].receiver_view
            || self.map_borrows.loans.contains_key(&id)
            || (self.has_native_loans() && carries_capture(ty))
    }

    pub(super) fn note_map_use(&mut self, module: usize, id: usize, names: &Locals, pos: Position) {
        if self.may_borrow(id) {
            let versions = self.map_versions(names);
            self.map_borrows.uses.push(MapUse {
                value: id,
                module,
                pos,
                block: self.current,
                versions,
            });
        }
    }

    pub(super) fn has_native_loans(&self) -> bool {
        !self.map_borrows.native_sources.is_empty()
    }

    // Check the implementation against the public contract before replacing
    // the concrete loans with every candidate promised to the caller.
    pub(super) fn object_loans(
        &mut self,
        module: usize,
        value: usize,
        result: usize,
        sources: &[(usize, Option<&BorrowInput>, bool)],
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        self.track_native_loans(module, result, sources, names, pos)?;
        let incoming = self.all_predecessors();
        let allowed = self.loans_for(result, &incoming);
        for (root, _) in self.loans_for(value, &incoming) {
            if !self.map_borrows.parameter_guards.contains(&root)
                && !allowed.iter().any(|(name, _)| {
                    root == *name || root.strip_prefix(name).is_some_and(|s| s.starts_with('$'))
                })
            {
                let source = root.rsplit(':').next().unwrap_or(&root);
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    format!("boxed trait object borrows {source} outside its declared sources"),
                )
                .in_file(&self.project.modules[module].source));
            }
        }
        Ok(())
    }

    pub(super) fn track_native_loans(
        &mut self,
        module: usize,
        result: usize,
        sources: &[(usize, Option<&BorrowInput>, bool)],
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if matches!(self.steps[result].ty, Ty::Future(_)) {
            self.map_borrows.has_borrowing_futures = true;
        }
        if matches!(
            self.steps[result].instruction,
            Instruction::Apply(Operator::MutexLock(_), _)
        ) {
            self.map_borrows.has_mutex_loans = true;
        }
        let mut origins = NativeOrigins::default();
        for &(value, input, borrows_carrier) in sources {
            if matches!(&self.steps[value].ty, Ty::Struct(r) if r.rust_path().is_some() || r.arena_element().is_some()) {
                origins.inherited.push(value);
                if borrows_carrier {
                    let input = input.ok_or_else(|| {
                        Diagnostic::new(
                            "BorrowError",
                            pos,
                            "the native result borrows the record binding",
                        )
                    })?;
                    if !self.current_argument(input, names) {
                        return Err(Diagnostic::new(
                            "BorrowError",
                            pos,
                            "record changed during argument evaluation",
                        ));
                    }
                    self.validate_place(module, &input.place, names, pos)?;
                    for path in input.place.candidates() {
                        let source = path_source(path, names).ok_or_else(|| {
                            Diagnostic::new(
                                "BorrowError",
                                pos,
                                "cannot track this borrowed record binding",
                            )
                        })?;
                        let witness = self.storage_witness(
                            module,
                            names.values[&path.root],
                            &path.path,
                            pos,
                        )?;
                        origins.owners.push((source, witness));
                    }
                }
                continue;
            }
            let Some(input) = input else {
                if self.steps[value].static_text {
                    continue;
                }
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "storing a borrow requires a live source",
                ));
            };
            if !self.current_argument(input, names) {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "borrowed source changed during argument evaluation",
                ));
            }
            self.validate_place(module, &input.place, names, pos)?;
            self.string_origins(module, input, names, pos, &mut origins)?;
        }
        self.map_borrows.loans.insert(result, origins.owners);
        self.map_borrows
            .native_sources
            .insert(result, origins.inherited);
        Ok(())
    }

    fn string_origins(
        &mut self,
        module: usize,
        input: &BorrowInput,
        names: &Locals,
        pos: Position,
        origins: &mut NativeOrigins,
    ) -> Result<(), Diagnostic> {
        for path in input.place.candidates() {
            if path.root.starts_with("#static:") {
                continue;
            }
            if let Some(actual) = names.maps.string_parameters.get(&path.root) {
                origins.owners.extend(actual.owners.iter().cloned());
                origins.inherited.extend(actual.inherited.iter().copied());
                origins.owners.push((
                    names.maps.parameter_guard(&path.root),
                    names.values[&path.root],
                ));
                continue;
            }
            let mut root = names.maps.root(&path.root);
            let mut witness = names.values[&path.root];
            for part in &path.path {
                if matches!(&self.steps[witness].ty, Ty::Struct(r) if r.rust_path().is_some()) {
                    break;
                }
                match part {
                    Projection::Field(field) => {
                        root.push('$');
                        root.push_str(field);
                        witness =
                            self.storage_witness(module, witness, std::slice::from_ref(part), pos)?;
                    }
                    // Previous native string views already point into this storage.
                    Projection::BorrowedStr { .. } => break,
                    _ => {
                        return Err(Diagnostic::new(
                            "BorrowError",
                            pos,
                            "cannot track this borrowed string source",
                        ));
                    }
                }
            }
            if matches!(&self.steps[witness].ty, Ty::Struct(r) if r.rust_path().is_some()) {
                origins.inherited.push(witness);
            } else {
                origins.owners.push((root, witness));
            }
        }
        Ok(())
    }

    pub(super) fn option_of(&self, ty: Ty, pos: Position) -> Result<EnumType, Diagnostic> {
        let Item::Enum(owner, index) = self.project.std_item(&["option", "Option"], pos)? else {
            return Err(Diagnostic::compiler("missing std::option::Option"));
        };
        self.project.enum_type(owner, index, vec![ty], &mut vec![])
    }

    pub(super) fn hash_method(
        &mut self,
        module: usize,
        receiver: usize,
        place: Option<&BorrowInput>,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<Option<usize>, Diagnostic> {
        if matches!(&self.steps[receiver].ty, Ty::Struct(s) if s.is_entry()) {
            return self.entry_method(module, receiver, call, ids, names);
        }
        let Ty::Hash(t) = &self.steps[receiver].ty else {
            return Ok(None);
        };
        let Some(value) = t.value().cloned() else {
            return Ok(None);
        };
        let labels: &[&str] = match call.name {
            "get" | "entry" | "remove" => &["key"],
            "insert" => &["key", "value"],
            _ => return Ok(None),
        };
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                "unexpected map method type arguments",
            ));
        }
        call.check_read_arguments()?;
        let ids = bind_arguments(call.name, labels, call.arguments, ids, call.pos)?;
        let pos = call.pos;
        let operands = vec![receiver, ids[0]];
        if place.is_some_and(|p| !self.current_argument(p, names)) {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "map changed while evaluating the method arguments",
            ));
        }
        if matches!(call.name, "get" | "entry") {
            let t = t.clone();
            let option = self.option_of(Ty::Struct(RecordType::borrowed(value)), pos)?;
            let mut origins = vec![];
            if let Some(input) = place {
                if call.name == "entry" {
                    self.check_place_writable(&input.place, pos)?;
                }
                for path in input.place.candidates() {
                    let origin = path_source(path, names).ok_or_else(|| {
                        Diagnostic::new("BorrowError", pos, "cannot track this map projection")
                    })?;
                    let witness =
                        self.storage_witness(module, names.values[&path.root], &path.path, pos)?;
                    origins.push((origin, witness));
                }
            } else if call.name == "get" {
                let origin = format!("#temporary:{receiver}");
                names.maps.temporaries.push((origin.clone(), receiver));
                origins.push((origin, receiver));
            } else {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "entry requires a writable map binding",
                ));
            }
            let emit = |this: &mut Self, i: usize| {
                let origin = origins[i].0.clone();
                let op = if call.name == "get" {
                    HashOp::Get(option.clone(), origin)
                } else {
                    HashOp::Entry(RecordType::entry(&t), origin)
                };
                this.push(
                    module,
                    Instruction::Apply(Operator::Hash(op), operands.clone()),
                    pos,
                )
            };
            let id = if let Some(p) = place
                && let Some(tag) = p.place.tag
            {
                self.choose(module, tag, p.place.paths.len(), pos, |this, i| {
                    Ok(vec![emit(this, i)?])
                })?[0]
            } else {
                emit(self, 0)?
            };
            self.map_borrows.loans.insert(id, origins);
            return Ok(Some(id));
        }
        let place = place.ok_or_else(|| {
            Diagnostic::new("TypeError", pos, "map update requires a writable binding")
        })?;
        self.check_place_writable(&place.place, pos)?;
        let option = self.option_of(value, pos)?;
        let old = self.push(
            module,
            Instruction::Apply(Operator::Hash(HashOp::Previous(option)), operands.clone()),
            pos,
        )?;
        let mut operands = operands;
        let op = if call.name == "insert" {
            self.require_owner(ids[1], pos, module);
            self.bind_owners(module, std::iter::once(ids[1]), pos)?;
            operands.push(ids[1]);
            HashOp::Put
        } else {
            HashOp::Remove
        };
        let new = self.push(
            module,
            Instruction::Apply(Operator::Hash(op), operands),
            pos,
        )?;
        self.write_reference(module, &place.place, new, names, pos)?;
        if self.steps[old].ty.owns_resources() {
            self.note_owners();
            self.push(
                module,
                Instruction::Apply(
                    Operator::Owners(crate::value::OwnerAction::Transfer(self.owner_scope())),
                    vec![old],
                ),
                pos,
            )?;
        }
        Ok(Some(old))
    }

    fn entry_method(
        &mut self,
        module: usize,
        entry: usize,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<Option<usize>, Diagnostic> {
        if call.name != "or_insert" {
            return Ok(None);
        }
        let pos = call.pos;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "unexpected entry method type arguments",
            ));
        }
        call.check_read_arguments()?;
        let default = bind_arguments(call.name, &["default"], call.arguments, ids, pos)?[0];
        let key = match &self.steps[entry].instruction {
            Instruction::Apply(Operator::Hash(HashOp::Entry(..)), args) => args[1],
            _ => self.push(
                module,
                Instruction::Apply(Operator::Field("#key".into()), vec![entry]),
                pos,
            )?,
        };
        let mut place = self.entry_place(module, entry, names, pos)?;
        self.check_place_writable(&place, pos)?;
        let map = self.read_reference(module, &place, names, pos)?;
        self.require_owner(default, pos, module);
        if self.steps[default].ty.owns_resources() {
            // or_insert evaluates its argument even when the key is occupied.
            let present = self.push(
                module,
                Instruction::Apply(Operator::Hash(HashOp::Contains), vec![map, key]),
                pos,
            )?;
            self.bind_owners(module, std::iter::once(default), pos)?;
            self.push(
                module,
                Instruction::Apply(
                    Operator::Owners(crate::value::OwnerAction::Release),
                    vec![present, default],
                ),
                pos,
            )?;
        }
        let updated = self.push(
            module,
            Instruction::Apply(Operator::Hash(HashOp::Ensure), vec![map, key, default]),
            pos,
        )?;
        self.write_reference(module, &place, updated, names, pos)?;
        for path in &mut place.paths {
            let witness =
                self.storage_witness(module, names.values[&path.root], &path.path, pos)?;
            path.path.push(Projection::MapValue { key, map: witness });
        }
        let value = self.push(
            module,
            Instruction::Apply(Operator::Hash(HashOp::SlotValue), vec![updated, key]),
            pos,
        )?;
        Ok(Some(self.reference_result(module, value, place, pos)?))
    }

    fn entry_place(
        &mut self,
        module: usize,
        entry: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<LocalReference, Diagnostic> {
        let origins = self
            .loans_for(entry, &self.reachable_predecessors().1)
            .into_iter()
            .map(|(root, _)| root)
            .collect::<BTreeSet<_>>();
        let mut paths = Vec::new();
        for origin in &origins {
            let (name, suffix) = Self::local_source(origin, names).ok_or_else(|| {
                Diagnostic::new(
                    "BorrowError",
                    pos,
                    format!("entry source {origin} is out of scope"),
                )
            })?;
            paths.push(StoragePath {
                root: name.into(),
                readonly: names.readonly.contains(name),
                path: suffix
                    .split('$')
                    .skip(1)
                    .map(|field| Projection::Field(field.into()))
                    .collect(),
            });
        }
        if paths.is_empty() {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "entry has no live map source",
            ));
        }
        let tag = if paths.len() == 1 {
            None
        } else {
            let source = self.push(
                module,
                Instruction::Apply(Operator::Field("#source".into()), vec![entry]),
                pos,
            )?;
            let join = self.new_block();
            for (i, origin) in origins.iter().enumerate() {
                let value = self.push(module, Instruction::Literal(Value::I64(i as i64)), pos)?;
                let next = if i + 1 == origins.len() {
                    None
                } else {
                    let name = self.push(
                        module,
                        Instruction::Literal(Value::String(origin.clone().into())),
                        pos,
                    )?;
                    let condition = self.push(
                        module,
                        Instruction::Apply(Operator::Eq, vec![source, name]),
                        pos,
                    )?;
                    let yes = self.new_block();
                    let no = self.new_block();
                    self.blocks[self.current].end = Some(Terminator::Branch { condition, yes, no });
                    self.current = yes;
                    Some(no)
                };
                self.blocks[self.current].end = Some(Terminator::Jump {
                    to: join,
                    args: vec![value],
                });
                if let Some(next) = next {
                    self.current = next;
                }
            }
            self.current = join;
            Some(self.parameter(module, Ty::I64, pos))
        };
        Ok(LocalReference {
            paths,
            tag,
            guards: vec![],
        })
    }

    pub(super) fn verify_map_borrows(&self) -> Result<(), Diagnostic> {
        let writes = self.map_borrows.guard_writes.borrow();
        if writes.is_empty()
            && self.map_borrows.uses.is_empty()
            && self.map_borrows.exclusive.is_empty()
        {
            return Ok(());
        }
        let (reachable, preds) = self.reachable_predecessors();
        // A guard may arrive through a loop backedge. Check its origin and
        // live flag after the complete control-flow graph is available.
        for write in writes.iter() {
            if !reachable[write.block]
                || write
                    .live
                    .is_some_and(|flag| !self.flag_can_be(flag, true, &preds))
            {
                continue;
            }
            let overlaps =
                self.loans_for(write.guard, &preds)
                    .into_iter()
                    .any(|(source, witness)| {
                        matches!(&self.steps[witness].ty, Ty::Struct(s) if s.mutex_item().is_some())
                            && (source == write.root
                                || source
                                    .strip_prefix(&write.root)
                                    .is_some_and(|tail| tail.starts_with('$')))
                    });
            if overlaps {
                return Err(Diagnostic::new(
                    "BorrowError",
                    write.pos,
                    format!(
                        "cannot move or replace {} while {} holds its mutex guard",
                        write.root, write.binding
                    ),
                )
                .in_file(&self.steps[write.guard].source));
            }
        }
        for (id, root, module, pos, block) in &self.map_borrows.exclusive {
            if reachable[*block]
                && self.loans_for(*id, &preds).iter().any(|(source, _)| {
                    source == root
                        || source
                            .strip_prefix(root)
                            .is_some_and(|s| s.starts_with('$'))
                        || root
                            .strip_prefix(source)
                            .is_some_and(|s| s.starts_with('$'))
                })
            {
                return Err(Diagnostic::new(
                    "BorrowError",
                    *pos,
                    format!("overlapping borrow of {root}"),
                )
                .in_file(&self.project.modules[*module].source));
            }
        }
        for use_site in &self.map_borrows.uses {
            if !reachable[use_site.block] {
                continue;
            }
            let versions = &use_site.versions;
            for (root, witness) in self.loans_for(use_site.value, &preds) {
                // This guard checks a formal binding inside its call. The separately
                // recorded caller origins continue to apply after the call returns.
                if self.map_borrows.parameter_guards.contains(&root)
                    && !versions.contains_key(&root)
                {
                    continue;
                }
                let mut parts = root.as_str();
                let mut fields = Vec::new();
                let current = loop {
                    if let Some(&id) = versions.get(parts) {
                        break Some(id);
                    }
                    if let Some((head, f)) = parts.rsplit_once('$') {
                        fields.push(f.to_string());
                        parts = head;
                    } else {
                        break None;
                    }
                };
                fields.reverse();
                let moved = root
                    .split('$')
                    .scan(String::new(), |prefix, field| {
                        if !prefix.is_empty() {
                            prefix.push('$');
                        }
                        prefix.push_str(field);
                        Some(super::ownership::flag(prefix))
                    })
                    .filter_map(|key| versions.get(&key))
                    .any(|&id| self.flag_can_be(id, false, &preds));
                if moved || !current.is_some_and(|id| self.same_map(id, &fields, witness, &preds)) {
                    let message = if root.starts_with("#temporary:")
                        && self.steps[witness].ty == Ty::String
                    {
                        "borrow from a temporary String escaped its statement. Bind the String to a name before borrowing it".to_owned()
                    } else {
                        format!(
                            "borrow from {root} may have been invalidated or escaped its source"
                        )
                    };
                    return Err(Diagnostic::new("BorrowError", use_site.pos, message)
                        .in_file(&self.project.modules[use_site.module].source));
                }
            }
        }
        Ok(())
    }

    fn flag_can_be(&self, flag: usize, value: bool, preds: &[Vec<&[usize]>]) -> bool {
        let mut work = vec![flag];
        let mut seen = HashSet::new();
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            match self.steps[id].instruction {
                Instruction::Literal(Value::Bool(found)) if found == value => return true,
                Instruction::Alias(input) => work.push(input),
                Instruction::BlockArgument(slot) => {
                    work.extend(preds[self.steps[id].block].iter().map(|args| args[slot]))
                }
                _ => {}
            }
        }
        false
    }

    fn loans_for(&self, value: usize, preds: &[Vec<&[usize]>]) -> BTreeSet<(String, usize)> {
        let mut found = BTreeSet::new();
        let mut work = vec![value];
        let mut seen = HashSet::new();
        while let Some(id) = work.pop() {
            if !seen.insert(id) || !self.may_borrow(id) {
                continue;
            }
            if let Some(loans) = self.map_borrows.loans.get(&id) {
                found.extend(loans.iter().cloned());
                if let Some(sources) = self.map_borrows.native_sources.get(&id) {
                    work.extend(sources);
                }
                continue;
            }
            let step = &self.steps[id];
            match &step.instruction {
                Instruction::Alias(input) => work.push(*input),
                Instruction::Apply(Operator::Field(_), args)
                    if matches!(&step.ty, Ty::Struct(t) if t.is_borrow()) =>
                {
                    // Trace only the selected Ref field through constructors
                    // and joins. Unknown layouts retain all carrier loans.
                    let mut paths = vec![self.field_origin(id, &[])];
                    let mut visited = HashSet::new();
                    while let Some((root, path)) = paths.pop() {
                        if path.is_empty() {
                            work.push(root);
                            continue;
                        }
                        if !visited.insert((root, path.clone())) {
                            continue;
                        }
                        let input = &self.steps[root];
                        if let Instruction::BlockArgument(slot) = input.instruction
                            && !preds[input.block].is_empty()
                        {
                            paths.extend(preds[input.block].iter().map(|edge| {
                                self.projection_origin(edge[slot], path.clone())
                            }));
                        } else {
                            work.extend(args);
                        }
                    }
                }
                Instruction::Apply(_, args) | Instruction::RustCall(_, args) => work.extend(args),
                Instruction::BlockArgument(slot) => {
                    work.extend(preds[step.block].iter().map(|args| args[*slot]))
                }
                _ => {}
            }
        }
        found
    }

    fn same_map(
        &self,
        current: usize,
        fields: &[String],
        witness: usize,
        preds: &[Vec<&[usize]>],
    ) -> bool {
        let expected = self.field_origin(witness, &[]);
        let mut work = vec![self.field_origin(current, fields)];
        let mut seen = HashSet::new();
        while let Some(origin) = work.pop() {
            if origin == expected || !seen.insert(origin.clone()) {
                continue;
            }
            let (id, fields) = origin;
            let step = &self.steps[id];
            if let Instruction::BlockArgument(slot) = step.instruction
                && !preds[step.block].is_empty()
            {
                work.extend(
                    preds[step.block]
                        .iter()
                        .map(|args| self.projection_origin(args[slot], fields.clone())),
                );
            } else {
                return false;
            }
        }
        true
    }
}
