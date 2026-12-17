use super::{Compiler, Diagnostic, Expr, Instruction, Operator, Position, Value};
use crate::parser::Statement;
use crate::value::{HashOp, Ty};
use std::collections::{BTreeSet, HashMap, HashSet};

/// A borrow identifies caller-visible storage, independently of its current SSA value.
/// Indices are evaluated once, at borrow creation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LocalReference {
    // The tag selects one path at run time. Every candidate must stay valid.
    pub tag: Option<usize>,
    pub paths: Vec<StoragePath>,
    pub guards: Vec<StoragePath>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct StoragePath {
    pub root: String,
    pub readonly: bool,
    pub path: Vec<Projection>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Projection {
    Version(usize),
    Field(String),
    BorrowedStr {
        source: usize,
        value: usize,
    },
    BoxValue {
        owner: usize,
        ty: Ty,
        writable: bool,
    },
    MapValue {
        key: usize,
        map: usize,
    },
    Element {
        writable: bool,
        index: usize,
        vector: usize,
    },
    Range {
        lo: usize,
        hi: usize,
        vector: usize,
    },
}

impl LocalReference {
    pub(super) fn binding(name: &str) -> Self {
        Self {
            tag: None,
            paths: vec![StoragePath {
                root: name.into(),
                readonly: false,
                path: vec![],
            }],
            guards: vec![],
        }
    }
    pub fn candidates(&self) -> impl Iterator<Item = &StoragePath> {
        self.paths.iter().chain(&self.guards)
    }
}

pub(super) struct StorageBorrow {
    current: usize,
    original: usize,
    frozen: bool,
    block: usize,
    module: usize,
    pos: Position,
}

#[derive(Default)]
pub(super) struct FutureReturns {
    // Absent for an owned output, empty for an exclusively static view.
    pub calls: HashMap<usize, Vec<StoragePath>>,
    in_loops: Vec<(usize, usize, Vec<StoragePath>)>,
}

#[derive(Clone)]
pub(super) struct BorrowInput {
    pub place: LocalReference,
    roots: Vec<usize>,
}

#[derive(Clone, PartialEq)]
pub(super) struct BorrowingClosure {
    pub value: usize,
    pub captures: Vec<(String, LocalReference, Ty)>,
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct Locals {
    // A successful decision binds the predicate and the exact SSA value tested.
    pub proven: Vec<((usize, usize), usize)>,
    pub conditions: Vec<usize>,
    // Keep both the SSA source and the specialized length. Pattern
    // bindings can use a different storage name from the source spelling.
    pub indices: HashMap<String, (usize, i64)>,
    pub const_args: indexmap::IndexMap<String, Value>,
    // A runtime binding still hides any module constant of the same name.
    pub runtime_names: HashSet<String>,
    pub pending_constants: HashSet<String>,
    pub readonly: HashSet<String>,
    pub maps: super::hash::MapScope,
    pub marker_bindings: HashMap<String, usize>,
    pub marker_regions: std::collections::BTreeMap<std::collections::BTreeSet<usize>, usize>,
    pub callback_sources: HashMap<String, LocalReference>,
    pub borrowing_closures: HashMap<String, BorrowingClosure>,
    pub scoped_sources: HashMap<String, (LocalReference, Ty)>,
    pub values: HashMap<String, usize>,
    pub aliases: HashMap<String, LocalReference>,
}

impl Locals {
    pub fn is_const_arg(&self, id: usize) -> bool {
        self.const_args
            .keys()
            .any(|n| self.values.get(n) == Some(&id))
    }

    pub fn merge_branch(&mut self, mut surviving: Self) {
        surviving
            .values
            .retain(|name, _| self.values.contains_key(name));
        surviving
            .aliases
            .retain(|name, _| self.aliases.contains_key(name));
        surviving
            .borrowing_closures
            .retain(|name, _| self.borrowing_closures.contains_key(name));
        surviving.readonly = std::mem::take(&mut self.readonly);
        surviving.const_args = std::mem::take(&mut self.const_args);
        surviving.indices = std::mem::take(&mut self.indices);
        *self = surviving;
    }

    pub fn borrow_input(&self, place: LocalReference) -> Option<BorrowInput> {
        let roots = place
            .candidates()
            .map(|p| self.values.get(&p.root).copied())
            .collect::<Option<_>>()?;
        Some(BorrowInput { roots, place })
    }

    pub fn location(&self, name: &str) -> Option<LocalReference> {
        self.aliases.get(name).cloned().or_else(|| {
            self.values.get(name)?;
            let mut place = LocalReference::binding(name);
            place.paths[0].readonly = self.readonly.contains(name);
            Some(place)
        })
    }

    /// Pattern and loop variables use storage local to this scope.
    pub fn bind_scoped(&mut self, name: &str, value: usize) {
        self.borrowing_closures.remove(name);
        let root = format!("#{value}:{name}");
        self.values.insert(root.clone(), value);
        self.aliases
            .insert(name.into(), LocalReference::binding(&root));
    }

    pub fn storage_roots(&self, written: &mut BTreeSet<String>) {
        if !self.aliases.is_empty() {
            for name in std::mem::take(written) {
                if let Some(place) = name
                    .strip_prefix("#live:")
                    .and_then(|owner| self.aliases.get(owner))
                {
                    written.extend(place.paths.iter().map(|p| super::ownership::flag(&p.root)));
                } else if let Some(place) = self.aliases.get(&name) {
                    written.extend(place.paths.iter().map(|p| p.root.clone()));
                } else {
                    written.insert(name);
                }
            }
        }
        for place in self.callback_sources.values() {
            written.extend(place.paths.iter().map(|p| p.root.clone()));
        }
        for (name, closure) in &self.borrowing_closures {
            if written.remove(&format!("#call:{name}")) {
                for (_, place, _) in &closure.captures {
                    written.extend(place.paths.iter().map(|p| p.root.clone()));
                }
            }
        }
    }
}

impl Compiler<'_, '_> {
    pub(super) fn current_argument(&self, input: &BorrowInput, names: &Locals) -> bool {
        input
            .place
            .candidates()
            .zip(&input.roots)
            .all(|(p, &original)| {
                let Some(&root) = names.values.get(&p.root) else {
                    return false;
                };
                if root == original {
                    return true;
                }
                let fields: Vec<_> = p
                    .path
                    .iter()
                    .map_while(|projection| match projection {
                        Projection::Field(name) => Some(name.clone()),
                        _ => None,
                    })
                    .collect();
                self.same_projection(
                    self.field_origin(root, &fields),
                    &self.field_origin(original, &fields),
                    &mut HashMap::new(),
                )
            })
    }

    // Dotted names can also be module paths. Only project a field once the
    // first segment resolves to a local, before evaluating method arguments.
    pub(super) fn dotted_receiver(
        &mut self,
        module: usize,
        path: &str,
        names: &mut Locals,
        pos: Position,
    ) -> Result<Option<(usize, Option<LocalReference>)>, Diagnostic> {
        if !path.contains("::") {
            if let Some(value) = self.local_value(module, path, names, pos)? {
                return Ok(Some((value, names.location(path))));
            }
            if let Ok(Some(super::Item::Constant(owner, index))) =
                self.project.resolve_item(module, path, pos, self.imports())
            {
                let value = super::constants::named(self.project, owner, index)?;
                let id = self.push_constant(module, value, pos)?;
                return Ok(Some((id, None)));
            }
            return Ok(None);
        }
        let mut parts = path.split("::");
        let root = parts.next().unwrap();
        let Some(location) = names.location(root) else {
            return Ok(None);
        };
        let mut place = Some(location);
        let mut value = if !names.aliases.contains_key(root) {
            // Validate the selected field's loans, independently of siblings.
            self.read_owner(module, names.values[root], root, names, pos)?
        } else {
            let Some(id) = self.local_value(module, root, names, pos)? else {
                return Ok(None);
            };
            id
        };
        for field in parts {
            if let Some(target) = self.read_referent(module, value, pos)? {
                self.note_map_use(module, value, names, pos);
                value = target;
                place = None;
            }
            self.project
                .check_field(module, &self.steps[value].ty, field, pos)?;
            value = self.push(
                module,
                Instruction::Apply(Operator::Field(field.into()), vec![value]),
                pos,
            )?;
            if let Some(place) = &mut place {
                for candidate in &mut place.paths {
                    candidate.path.push(Projection::Field(field.into()));
                }
            }
        }
        self.note_map_use(module, value, names, pos);
        if let Some(place) = &place {
            self.scope_access(place, false, names, pos)?;
        }
        Ok(Some((value, place)))
    }

    pub(super) fn expression_place(
        &self,
        nodes: &[(Expr<'_>, Position)],
        id: usize,
        names: &Locals,
    ) -> Option<LocalReference> {
        let ((node, _), before) = nodes.split_last()?;
        match node {
            Expr::Name(name) if super::named_constant(name).is_none() => names.location(name),
            Expr::DottedName { projection, .. } => self.expression_place(projection, id, names),
            Expr::Field(field) => {
                let Instruction::Apply(Operator::Field(_), args) = &self.steps[id].instruction
                else {
                    return None;
                };
                let mut place = self.expression_place(before, args[0], names)?;
                for p in &mut place.paths {
                    p.path.push(Projection::Field((*field).into()));
                }
                Some(place)
            }
            Expr::Index { .. }
            | Expr::Await
            | Expr::Call { .. }
            | Expr::Method { .. }
            | Expr::Invoke(_)
            | Expr::Propagate
            | Expr::If { .. }
            | Expr::Match(_) => self.returned_references.get(&id).cloned(),
            _ => None,
        }
    }

    pub(super) fn statement_place(
        &self,
        stmt: &Statement<'_>,
        result: usize,
        names: &Locals,
    ) -> Option<LocalReference> {
        if stmt.binding.is_some() {
            return None;
        }
        self.expression_place(&stmt.expression, result, names)
    }

    pub(super) fn branch_place(
        &mut self,
        module: usize,
        statements: &[Statement<'_>],
        value: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<Option<LocalReference>, Diagnostic> {
        if !self.want_place || self.blocks[self.current].end.is_some() {
            return Ok(None);
        }
        let place = statements
            .last()
            .and_then(|stmt| self.statement_place(stmt, value, names));
        if let Some(place) = &place {
            self.validate_place(module, place, names, pos)?;
        }
        Ok(place)
    }

    pub(super) fn static_reference(&mut self, value: usize, names: &mut Locals) -> usize {
        let root = format!("#static:{value}");
        names.values.insert(root.clone(), value);
        let mut place = LocalReference::binding(&root);
        place.paths[0].readonly = true;
        self.steps[value].static_text = true;
        self.returned_references.insert(value, place);
        value
    }

    fn future_sources(&self, future: usize) -> Option<Vec<StoragePath>> {
        if self.future_returns.calls.is_empty() {
            return None;
        }
        // A stored Future may have been moved or selected by a branch.
        // All its possible producers have the same opaque Future type.
        let mut incoming = None;
        let mut work = vec![future];
        let mut seen = HashSet::new();
        let mut paths = None;
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(sources) = self.future_returns.calls.get(&id) {
                paths
                    .get_or_insert_with(Vec::new)
                    .extend_from_slice(sources);
                continue;
            }
            let step = &self.steps[id];
            match step.instruction {
                Instruction::Alias(input) => work.push(input),
                Instruction::BlockArgument(slot) => {
                    let preds = incoming.get_or_insert_with(|| self.all_predecessors());
                    work.extend(preds[step.block].iter().map(|edge| edge[slot]));
                }
                _ => {}
            }
        }
        paths
    }

    pub(super) fn await_reference(
        &mut self,
        module: usize,
        future: usize,
        value: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let Some(mut paths) = self.future_sources(future) else {
            return Ok(());
        };
        if !self.loops.is_empty() {
            self.future_returns
                .in_loops
                .push((future, value, paths.clone()));
        }
        if paths.is_empty() {
            self.static_reference(value, names);
            return Ok(());
        }
        // The awaited value already identifies the selected str. The remaining
        // paths guard its lifetime and never need a second runtime selection.
        for path in &mut paths {
            let Some(&root) = names.values.get(&path.root) else {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "reference source is out of scope",
                ));
            };
            let source = self.storage_witness(module, root, &path.path, pos)?;
            path.path.push(Projection::BorrowedStr { source, value });
            path.readonly = true;
        }
        let guards = paths.split_off(1);
        self.returned_references.insert(
            value,
            LocalReference {
                tag: None,
                paths,
                guards,
            },
        );
        Ok(())
    }

    pub(super) fn reference_result(
        &mut self,
        module: usize,
        value: usize,
        place: LocalReference,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        // Each call result has a distinct value category, even if an identity
        // function returns exactly the same SSA value as its argument.
        let id = self.push(module, Instruction::Alias(value), pos)?;
        self.returned_references.insert(id, place);
        Ok(id)
    }

    pub(super) fn value_result(
        &mut self,
        module: usize,
        id: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if self.returned_references.contains_key(&id) {
            let value = self.push(module, Instruction::Alias(id), pos)?;
            self.steps[value].static_text = self.steps[id].static_text;
            Ok(value)
        } else {
            Ok(id)
        }
    }

    pub(super) fn read_reference(
        &mut self,
        module: usize,
        place: &LocalReference,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        self.validate_place(module, place, names, pos)?;
        self.read_choice(module, place, names, pos)
    }

    pub(super) fn read_path(
        &mut self,
        module: usize,
        mut value: usize,
        path: &[Projection],
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        for projection in path {
            value = match projection {
                Projection::Version(witness) => { self.check_storage_source(module, value, *witness, pos); value }
                Projection::BorrowedStr {
                    source,
                    value: view,
                } => {
                    self.check_borrow(module, value, *source, pos, true);
                    *view
                }
                Projection::BoxValue { owner, ty, .. } => {
                    self.check_storage_source(module, value, *owner, pos);
                    self.push(
                        module,
                        Instruction::Apply(if matches!(&self.steps[value].ty, Ty::Struct(s) if s.is_mutex_guard()) { Operator::GuardRead } else { Operator::BoxRead(ty.clone()) }, vec![value]),
                        pos,
                    )?
                }
                Projection::Field(field) => self.push(
                    module,
                    Instruction::Apply(Operator::Field(field.clone()), vec![value]),
                    pos,
                )?,
                Projection::MapValue { key, map } => {
                    self.check_storage_source(module, value, *map, pos);
                    self.push(
                        module,
                        Instruction::Apply(Operator::Hash(HashOp::SlotValue), vec![value, *key]),
                        pos,
                    )?
                }
                Projection::Range { lo, hi, vector } => {
                    self.check_storage_source(module, value, *vector, pos);
                    let slice = self.push(
                        module,
                        Instruction::Apply(Operator::Slice, vec![value, *lo, *hi]),
                        pos,
                    )?;
                    self.steps[slice].proven_safe = true;
                    slice
                }
                Projection::Element { index, vector, .. } => {
                    self.check_storage_source(module, value, *vector, pos);
                    let item = self.push(
                        module,
                        Instruction::Apply(Operator::Index, vec![value, *index]),
                        pos,
                    )?;
                    // The subscript was checked on creation and the column is still valid.
                    self.steps[item].proven_safe = true;
                    item
                }
            };
        }
        Ok(value)
    }

    // A witness describes storage for the borrow checker. An inactive branch
    // can name an empty vector, so its projections must never execute.
    pub(super) fn storage_witness(
        &mut self,
        module: usize,
        root: usize,
        path: &[Projection],
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let start = self.steps.len();
        let value = self.read_path(module, root, path, pos)?;
        for step in &mut self.steps[start..] {
            step.analysis_only = true;
        }
        Ok(value)
    }

    fn check_storage_source(
        &mut self,
        module: usize,
        current: usize,
        original: usize,
        pos: Position,
    ) {
        self.check_borrow(module, current, original, pos, false);
    }

    fn check_borrow(
        &mut self,
        module: usize,
        current: usize,
        original: usize,
        pos: Position,
        frozen: bool,
    ) {
        // A fixed array has no backing buffer to reallocate. Its root, index
        // and any enclosing vector projection are validated separately.
        if !frozen
            && self.steps[current].ty.array_parts().is_some()
            && self.steps[current].ty == self.steps[original].ty
        {
            return;
        }
        if current != original {
            self.storage_borrows.push(StorageBorrow {
                current,
                original,
                frozen,
                block: self.current,
                module,
                pos,
            });
        }
    }

    // Inside a loop the header initially describes only the first iteration.
    // Recheck the entire chain once all jumps exist, including unselected arms.
    fn verify_static_borrows(&self) -> Result<(), Diagnostic> {
        if self.static_borrows.is_empty() {
            return Ok(());
        }
        let mut incoming = vec![Vec::new(); self.blocks.len()];
        for block in &self.blocks {
            if let Some(super::Terminator::Jump { to, args }) = &block.end {
                incoming[*to].push(args);
            }
        }
        let mut visited = HashSet::new();
        for &(value, module, pos) in &self.static_borrows {
            let mut work = vec![value];
            while let Some(id) = work.pop() {
                if !visited.insert(id) {
                    continue;
                }
                let step = &self.steps[id];
                if !step.static_text {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        "ref[static] requires a static borrow on every loop iteration",
                    ).in_file(&self.project.modules[module].source));
                }
                match &step.instruction {
                    Instruction::Alias(input) => work.push(*input),
                    Instruction::BlockArgument(slot) => {
                        work.extend(incoming[step.block].iter().map(|args| args[*slot]));
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// Check after closing loop backedges. Traverse the incoming SSA values of
    /// the projected field. An element write preserves the logical vector,
    /// but can invalidate a str that the callee selected from that vector.
    pub(super) fn verify_storage_borrows(&self) -> Result<(), Diagnostic> {
        self.verify_static_borrows()?;
        // A loop header initially has only its entry edge. Ensure a later
        // iteration cannot add a source that escaped the return checks.
        for (future, value, known) in &self.future_returns.in_loops {
            if self
                .future_sources(*future)
                .is_some_and(|paths| paths.iter().any(|p| !known.contains(p)))
            {
                let step = &self.steps[*value];
                return Err(Diagnostic::new(
                    "BorrowError",
                    step.pos,
                    "a later loop iteration changes the source of the awaited reference",
                )
                .in_file(&step.source));
            }
        }
        if self.storage_borrows.is_empty() {
            return Ok(());
        }
        let (reachable, predecessors) = self.reachable_predecessors();
        for borrow in &self.storage_borrows {
            if !reachable[borrow.block] {
                continue;
            }
            let target = self.field_origin(borrow.original, &[]);
            let mut work = vec![self.field_origin(borrow.current, &[])];
            let mut visited = HashSet::new();
            while let Some(origin) = work.pop() {
                if origin == target || !visited.insert(origin.clone()) {
                    continue;
                }
                let (id, fields) = origin;
                let step = &self.steps[id];
                match &step.instruction {
                    Instruction::Apply(
                        Operator::SetElement
                        | Operator::SetRange
                        | Operator::Hash(HashOp::Replace)
                        | Operator::BoxWrite | Operator::GuardWrite,
                        args,
                    ) if fields.is_empty() && !borrow.frozen => {
                        work.push(self.field_origin(args[0], &[]));
                    }
                    Instruction::BlockArgument(slot) if !predecessors[step.block].is_empty() => {
                        work.extend(
                            predecessors[step.block]
                                .iter()
                                .map(|args| self.projection_origin(args[*slot], fields.clone())),
                        );
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            "BorrowError",
                            borrow.pos,
                            if matches!(self.steps[borrow.original].ty, Ty::Hash(_)) {
                                "borrowed map entry may have been invalidated"
                            } else if self.steps[borrow.original].ty == Ty::String {
                                "borrowed string may have been invalidated"
                            } else if self.steps[borrow.original].ty == Ty::I64 {
                                "lending window invalidated by advancing or replacing its cursor"
                            } else if matches!(&self.steps[borrow.original].ty, Ty::Struct(s) if s.is_mutex_guard()) {
                                "reference invalidated by replacing its mutex guard"
                            } else if matches!(&self.steps[borrow.original].ty, Ty::Struct(s) if s.is_box()) {
                                "boxed reference may have been invalidated"
                            } else {
                                "borrowed vector element may have been invalidated"
                            },
                        )
                        .related(&self.steps[borrow.original].source, self.steps[borrow.original].pos, "Original borrowed storage")
                        .related(&step.source, step.pos, "Potentially invalidating value")
                        .in_file(&self.project.modules[borrow.module].source));
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn validate_place(
        &mut self,
        module: usize,
        place: &LocalReference,
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for path in place.candidates() {
            if names
                .values
                .get(&path.root)
                .is_some_and(|&id| self.moves_data(&self.steps[id].ty))
                || path
                    .path
                    .iter()
                    .any(|p| matches!(p, Projection::BoxValue { .. }))
            {
                self.check_projection_owner(module, &path.root, names, pos);
            }
            let Some(&root) = names.values.get(&path.root) else {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "reference source is out of scope",
                ));
            };
            if self.has_native_loans() {
                self.note_map_use(module, root, names, pos);
            }
            self.validate_path(module, root, &path.path, pos)?;
        }
        Ok(())
    }

    fn validate_path(
        &mut self,
        module: usize,
        root: usize,
        path: &[Projection],
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !has_element(path) {
            return Ok(());
        }
        match &path[0] {
            Projection::Version(witness) => self.check_storage_source(module, root, *witness, pos),
            Projection::Element { vector, .. }
            | Projection::Range { vector, .. }
            | Projection::BorrowedStr { source: vector, .. }
            | Projection::MapValue { map: vector, .. }
            | Projection::BoxValue { owner: vector, .. } => {
                self.check_borrow(module, root, *vector, pos, matches!(path[0], Projection::BorrowedStr { .. }));
                if has_element(&path[1..]) {
                    let value = self.storage_witness(module, root, &path[..1], pos)?;
                    self.validate_path(module, value, &path[1..], pos)?;
                }
            }
            Projection::Field(_) => {
                let value = self.storage_witness(module, root, &path[..1], pos)?;
                self.validate_path(module, value, &path[1..], pos)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_reference(
        &mut self,
        module: usize,
        place: &LocalReference,
        replacement: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        self.validate_place(module, place, names, pos)?;
        self.scope_access(place, true, names, pos)?;
        self.write_choice(module, place, replacement, names, pos)
    }

    fn replace_owned_slot(
        &mut self,
        module: usize,
        root: usize,
        projection: &Projection,
        replacement: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        self.require_owner(replacement, pos, module);
        let old = self.read_path(module, root, std::slice::from_ref(projection), pos)?;
        let live = self.push(module, Instruction::Literal(Value::Bool(true)), pos)?;
        self.push(
            module,
            Instruction::Apply(
                Operator::Owners(crate::value::OwnerAction::Release),
                vec![live, old],
            ),
            pos,
        )?;
        self.bind_owners(module, std::iter::once(replacement), pos)
    }

    pub(super) fn update_path(
        &mut self,
        module: usize,
        root: usize,
        path: &[Projection],
        replacement: usize,
        names: &super::Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let Some((head, tail)) = path.split_first() else {
            return if self.steps[root].static_text {
                Ok(replacement)
            } else {
                self.own_text(module, replacement, pos)
            };
        };
        match head {
            Projection::Version(_) => Err(Diagnostic::compiler("cannot write a borrow witness")),
            Projection::BorrowedStr { .. } => Err(Diagnostic::new(
                "BorrowError",
                pos,
                "borrowed Rust str is read-only",
            )),
            Projection::BoxValue { owner, .. } => {
                self.check_storage_source(module, root, *owner, pos);
                let new = if tail.is_empty() {
                    replacement
                } else {
                    let old = self.read_path(module, root, &path[..1], pos)?;
                    self.update_path(module, old, tail, replacement, names, pos)?
                };
                self.push(
                    module,
                    Instruction::Apply(if matches!(&self.steps[root].ty, Ty::Struct(s) if s.is_mutex_guard()) { Operator::GuardWrite } else { Operator::BoxWrite }, vec![root, new]),
                    pos,
                )
            }
            Projection::MapValue { key, map } => {
                self.check_storage_source(module, root, *map, pos);
                let new = if tail.is_empty() {
                    if self.steps[replacement].ty.owns_resources() {
                        self.replace_owned_slot(module, root, head, replacement, pos)?;
                    }
                    replacement
                } else {
                    let old = self.read_path(module, root, &path[..1], pos)?;
                    self.update_path(module, old, tail, replacement, names, pos)?
                };
                self.push(
                    module,
                    Instruction::Apply(Operator::Hash(HashOp::Replace), vec![root, *key, new]),
                    pos,
                )
            }
            Projection::Range { lo, hi, vector } => {
                self.check_storage_source(module, root, *vector, pos);
                debug_assert!(tail.is_empty());
                self.push(
                    module,
                    Instruction::Apply(Operator::SetRange, vec![root, *lo, *hi, replacement]),
                    pos,
                )
            }
            Projection::Element { writable: false, .. } => Err(Diagnostic::new(
                "BorrowError", pos, "get gives read-only access. Use get_mut to write",
            )),
            Projection::Element { index, vector, .. } => {
                self.check_storage_source(module, root, *vector, pos);
                let new = if tail.is_empty() {
                    replacement
                } else {
                    let old = self.read_path(module, root, &path[..1], pos)?;
                    self.update_path(module, old, tail, replacement, names, pos)?
                };
                self.push(
                    module,
                    Instruction::Apply(Operator::SetElement, vec![root, *index, new]),
                    pos,
                )
            }
            Projection::Field(field) => {
                let new = if tail.is_empty() {
                    // A fresh native state written through a field belongs to
                    // the caller after writeback. Its next reader only borrows it.
                    let ty = &self.steps[replacement].ty;
                    if matches!(ty, Ty::Struct(s) if s.opaque_path().is_some())
                        || matches!(ty, Ty::RustObject(kind) if !kind.copyable())
                    {
                        self.replace_owned_slot(module, root, head, replacement, pos)?;
                    }
                    replacement
                } else {
                    let old = self.push(
                        module,
                        Instruction::Apply(Operator::Field(field.clone()), vec![root]),
                        pos,
                    )?;
                    self.update_path(module, old, tail, replacement, names, pos)?
                };
                self.replace_field(module, root, std::slice::from_ref(field), new, names, pos)
            }
        }
    }

    pub(super) fn project_region(
        &mut self,
        module: usize,
        path: &mut StoragePath,
        mut lo: usize,
        mut hi: Option<usize>,
        mut vector: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if let Some(Projection::Range {
            lo: base,
            vector: source,
            ..
        }) = path.path.last().cloned()
        {
            path.path.pop();
            vector = source;
            let mut add = |value| {
                if matches!(
                    self.original(base).instruction,
                    Instruction::Literal(Value::I64(0))
                ) {
                    return Ok(value);
                }
                if matches!(
                    self.original(value).instruction,
                    Instruction::Literal(Value::I64(0))
                ) {
                    return Ok(base);
                }
                let sum = self.push(
                    module,
                    Instruction::Apply(Operator::Add, vec![base, value]),
                    pos,
                )?;
                self.steps[sum].proven_safe = true;
                Ok::<_, Diagnostic>(sum)
            };
            lo = add(lo)?;
            hi = hi.map(add).transpose()?;
        }
        path.path.push(match hi {
            Some(hi) => Projection::Range { lo, hi, vector },
            None => Projection::Element { index: lo, vector, writable: true },
        });
        Ok(())
    }

    pub(super) fn split_at_mut(
        &mut self,
        module: usize,
        receiver: usize,
        input: Option<&BorrowInput>,
        call: super::Call<'_>,
        ids: &[usize],
        names: &Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let [mid] = ids else {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "split_at_mut expects one index",
            ));
        };
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "split_at_mut takes no type arguments",
            ));
        }
        let input = input.ok_or_else(|| {
            Diagnostic::new("BorrowError", pos, "split_at_mut requires a writable place")
        })?;
        if !self.current_argument(input, names) {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "slice changed during argument evaluation",
            ));
        }
        let base = &input.place;
        self.check_place_writable(base, pos)?;
        self.scope_access(base, true, names, pos)?;
        self.validate_place(module, base, names, pos)?;
        let mid = if self.steps[*mid].ty == Ty::Usize {
            self.push(
                module,
                Instruction::Apply(Operator::CheckedI64, vec![*mid]),
                pos,
            )?
        } else {
            *mid
        };
        let zero = self.push(module, Instruction::Literal(Value::I64(0)), pos)?;
        let n = self.push(
            module,
            Instruction::Apply(Operator::Length, vec![receiver]),
            pos,
        )?;
        let left = self.push(
            module,
            Instruction::Apply(Operator::Slice, vec![receiver, zero, mid]),
            pos,
        )?;
        let right = self.push(
            module,
            Instruction::Apply(Operator::Slice, vec![receiver, mid, n]),
            pos,
        )?;
        let mut halves = [base.clone(), base.clone()];
        for i in 0..base.paths.len() {
            let mut path = base.paths[i].clone();
            let (lo, split, hi, vector) =
                if let Some(Projection::Range { lo, hi, vector }) = path.path.last().cloned() {
                    path.path.pop();
                    let split = self.push(
                        module,
                        Instruction::Apply(Operator::Add, vec![lo, mid]),
                        pos,
                    )?;
                    // The two checked slices ensure mid is within this subrange.
                    self.steps[split].proven_safe = true;
                    (lo, split, hi, vector)
                } else {
                    let vector =
                        self.storage_witness(module, names.values[&path.root], &path.path, pos)?;
                    (zero, mid, n, vector)
                };
            self.split_bounds
                .extend([(self.current, lo, split), (self.current, split, hi)]);
            for (half, (lo, hi)) in halves.iter_mut().zip([(lo, split), (split, hi)]) {
                half.paths[i] = path.clone();
                half.paths[i]
                    .path
                    .push(Projection::Range { lo, hi, vector });
            }
        }
        let ty = self.steps[receiver].ty.clone();
        let tuple = self.push(
            module,
            Instruction::Apply(
                Operator::Construct(crate::value::RecordType::tuple(vec![ty.clone(), ty])),
                vec![left, right],
            ),
            pos,
        )?;
        self.split_places.insert(tuple, halves);
        Ok(tuple)
    }

    fn dominates_current(&self, block: usize) -> bool {
        if block == 0 || block == self.current {
            return true;
        }
        let mut todo = vec![0];
        let mut seen = HashSet::new();
        while let Some(next) = todo.pop() {
            if next == self.current {
                return false;
            }
            if next == block || !seen.insert(next) {
                continue;
            }
            match self.blocks[next].end {
                Some(super::Terminator::Branch { yes, no, .. }) => todo.extend([yes, no]),
                Some(super::Terminator::Jump { to, .. }) => todo.push(to),
                _ => {}
            }
        }
        true
    }

    fn ordered_indices(&self, a: usize, b: usize, strict: bool) -> bool {
        if self.field_origin(a, &[]) == self.field_origin(b, &[]) {
            return !strict;
        }
        if !strict && !self.split_bounds.is_empty() {
            let target = self.original_id(b);
            let mut todo = vec![self.original_id(a)];
            let mut seen = HashSet::new();
            while let Some(edge) = todo.pop() {
                if edge == target {
                    return true;
                }
                if seen.insert(edge) {
                    todo.extend(
                        self.split_bounds
                            .iter()
                            .filter(|(block, lo, _)| {
                                self.original_id(*lo) == edge && self.dominates_current(*block)
                            })
                            .map(|(_, _, hi)| self.original_id(*hi)),
                    );
                }
            }
        }
        match (&self.original(a).instruction, &self.original(b).instruction) {
            (Instruction::Literal(Value::I64(a)), Instruction::Literal(Value::I64(b))) => {
                if strict { a < b } else { a <= b }
            }
            _ => false,
        }
    }

    pub(super) fn locations_overlap(&self, left: &LocalReference, right: &LocalReference) -> bool {
        left.candidates().any(|a| {
            right
                .candidates()
                .any(|b| a.root == b.root && self.paths_overlap(&a.path, &b.path))
        })
    }

    fn paths_overlap(&self, left: &[Projection], right: &[Projection]) -> bool {
        let (Some((a, x)), Some((b, y))) = (left.split_first(), right.split_first()) else {
            return true;
        };
        match (a, b) {
            (Projection::Field(a), Projection::Field(b)) => a == b && self.paths_overlap(x, y),
            (Projection::MapValue { key: a, .. }, Projection::MapValue { key: b, .. }) => {
                match (
                    &self.original(*a).instruction,
                    &self.original(*b).instruction,
                ) {
                    (Instruction::Literal(a), Instruction::Literal(b))
                        if a.ty() == b.ty() && a != b =>
                    {
                        false
                    }
                    _ => self.paths_overlap(x, y),
                }
            }
            (Projection::Element { index: a, .. }, Projection::Element { index: b, .. }) => {
                !(self.cursor_indices_distinct(*a, *b)
                    || self.ordered_indices(*a, *b, true)
                    || self.ordered_indices(*b, *a, true))
                    && self.paths_overlap(x, y)
            }
            (Projection::Range { lo: a, hi: b, .. }, Projection::Range { lo: c, hi: d, .. }) => {
                !(self.ordered_indices(*b, *c, false) || self.ordered_indices(*d, *a, false))
            }
            (Projection::Element { index, .. }, Projection::Range { lo, hi, .. })
            | (Projection::Range { lo, hi, .. }, Projection::Element { index, .. }) => {
                !(self.ordered_indices(*index, *lo, true)
                    || self.ordered_indices(*hi, *index, false))
            }
            _ => true,
        }
    }
}

fn has_element(path: &[Projection]) -> bool {
    path.iter().any(|p| match p {
        Projection::Version(_) | Projection::Element { .. }
        | Projection::Range { .. }
        | Projection::BorrowedStr { .. }
        | Projection::MapValue { .. }
        | Projection::BoxValue { .. } => true,
        Projection::Field(_) => false,
    })
}
