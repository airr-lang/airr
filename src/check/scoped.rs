use super::{
    Call, Compiler, Diagnostic, Instruction, LocalReference, Locals, Operator, Position, Ty,
    references::Projection,
};
use crate::{
    parser::{Access, Argument},
    value::{ErrorSet, RecordType, RegionStep, RegionWrite, ThreadOp},
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashSet},
};

struct Loan {
    module: usize,
    pos: Position,
    place: LocalReference,
    write: bool,
    block: usize,
    loops: Vec<(usize, Option<usize>)>,
}
pub(super) struct Region {
    pub token: usize,
    pub(super) depth: usize,
    // Captured roots a literal scope body can explicitly lend in a spawn call.
    captures: BTreeMap<String, LocalReference>,
    pub(super) roots: BTreeSet<String>,
    live_borrows: Vec<usize>,
    loans: Vec<Loan>,
    loop_base: usize,
    accesses: RefCell<Vec<(LocalReference, bool, usize, Position)>>,
    errors: BTreeSet<String>,
}

impl Compiler<'_, '_> {
    pub(super) fn thread_scope(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let Some((&f, args)) = ids.split_first() else {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "scope expects a callback",
            ));
        };
        if !call.types.is_empty() || call.arguments[0].access == Access::Mut {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "scope expects a callable followed by its borrowed arguments",
            ));
        }
        let Ty::Closure(c) = self.steps[f].ty.clone() else {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "scope requires a function",
            ));
        };
        let token = self.push(
            module,
            Instruction::Apply(Operator::Thread(ThreadOp::Scope(self.steps.len())), vec![]),
            pos,
        )?;
        let mut captures = BTreeMap::new();
        if let Instruction::Apply(Operator::Closure(_), sources) = &self.steps[f].instruction {
            for (field, &id) in c.0.captures.iter().zip(sources) {
                if let Some(place) = names.location(&field.name)
                    && self.check_place_writable(&place, pos).is_ok()
                    && names.values.get(&field.name).is_some_and(|&bound| {
                        self.field_origin(bound, &[]) == self.field_origin(id, &[])
                    })
                {
                    captures.insert(field.name.clone(), place);
                }
            }
        }
        self.scopes.push(Region {
            token,
            depth: self.calls.len() + 1,
            captures,
            roots: Default::default(),
            live_borrows: vec![],
            loans: vec![],
            loop_base: self.loops.len(),
            accesses: Default::default(),
            errors: Default::default(),
        });
        let mut places = vec![None];
        places.extend(call.places.iter().skip(1).cloned());
        let mut arguments = vec![Argument::default()];
        arguments.extend_from_slice(&call.arguments[1..]);
        let result = self.invoke_closure(
            module,
            f,
            Call {
                name: "scope",
                places: &places,
                arguments: &arguments,
                ..call
            },
            std::iter::once(token).chain(args.iter().copied()).collect(),
            names,
        )?;
        if self.scopes.last().is_some_and(|r| r.token == token) {
            self.close_scope(module, names, pos)?;
        }
        self.check_scope_escape(&self.steps[result].ty, &mut HashSet::new(), pos)?;
        Ok(result)
    }

    fn check_scope_escape(
        &self,
        ty: &Ty,
        seen: &mut HashSet<Ty>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !seen.insert(ty.clone()) {
            return Ok(());
        }
        match ty {
            Ty::Struct(s) if s.is_thread_scope() || s.is_scoped_handle() => {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "a scope or scoped thread handle cannot leave thread.scope",
                ));
            }
            Ty::Struct(s) if s.is_box() => self.check_scope_escape(
                &self.project.expand_box_key(&s.0.arguments[0], pos)?,
                seen,
                pos,
            )?,
            Ty::Enum(e) => {
                for ty in e.0.variants.iter().flat_map(|v| &v.fields) {
                    self.check_scope_escape(ty, seen, pos)?;
                }
            }
            Ty::Vector(el) => self.check_scope_escape(&el.ty(), seen, pos)?,
            Ty::Hash(t) => {
                for ty in &t.0 {
                    self.check_scope_escape(ty, seen, pos)?;
                }
            }
            _ => {
                if let Some(fields) = ty.fields() {
                    for f in fields {
                        self.check_scope_escape(&f.ty, seen, pos)?;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn scope_body(&self, ids: &[usize]) -> bool {
        self.scopes
            .last()
            .is_some_and(|r| r.depth == self.calls.len() + 1 && ids.first() == Some(&r.token))
    }

    pub(super) fn close_scope(
        &mut self,
        module: usize,
        locals: &mut Locals,
        pos: Position,
    ) -> Result<Vec<(String, LocalReference, usize)>, Diagnostic> {
        let region = self.scopes.pop().expect("scope body");
        for &id in &region.live_borrows {
            self.note_map_use(module, id, locals, pos);
        }
        for loan in &region.loans {
            for &(header, index) in &loan.loops {
                if !self.block_reaches(loan.block, header) {
                    continue;
                }
                for (other, write, block, at) in region.accesses.borrow().iter() {
                    if !(loan.write || *write)
                        || !self.block_reaches(header, *block)
                        || !self.locations_overlap(&loan.place, other)
                    {
                        continue;
                    }
                    // Each iteration of a Range has a distinct scalar index.
                    // Identical element projections indexed by it cannot overlap.
                    let distinct = index.is_some_and(|item| {
                        if loan.place != *other {
                            return false;
                        }
                        let origin = self.field_origin(item, &[]);
                        loan.place.paths.iter().all(|p| {
                            p.path.iter().any(|part| match part {
                                Projection::Element { index, .. } => {
                                    self.field_origin(*index, &[]) == origin
                                }
                                _ => false,
                            })
                        })
                    });
                    if !distinct {
                        return Err(Diagnostic::new(
                            "BorrowError",
                            *at,
                            format!(
                                "overlapping scoped borrow of {} across loop iterations",
                                other.paths[0].root
                            ),
                        ).related(&self.project.modules[loan.module].source, loan.pos, "Borrowed by this scoped task"));
                    }
                }
            }
        }
        self.push(
            module,
            Instruction::Apply(
                Operator::Thread(ThreadOp::ScopeWait(ErrorSet(
                    region.errors.into_iter().collect(),
                ))),
                vec![region.token],
            ),
            pos,
        )?;
        let mut captures = vec![];
        for name in region.roots {
            if let Some(&id) = locals.values.get(&name) {
                let merged = self.push(
                    module,
                    Instruction::Apply(
                        Operator::Thread(ThreadOp::ScopeMerge(name.clone())),
                        vec![region.token, id],
                    ),
                    pos,
                )?;
                locals.values.insert(name.clone(), merged);
                if let Some(place) = region.captures.get(&name) {
                    captures.push((name, place.clone(), id));
                }
            }
        }
        self.push(
            module,
            Instruction::Apply(Operator::Thread(ThreadOp::ScopeEnd), vec![region.token]),
            pos,
        )?;
        Ok(captures)
    }

    pub(super) fn scoped_source(
        &self,
        region: &Region,
        place: &LocalReference,
        names: &Locals,
    ) -> Option<(LocalReference, Ty)> {
        let first = place.paths.first()?;
        if self.calls.len() == region.depth {
            return Some((
                place.clone(),
                self.steps[*names.values.get(&first.root)?].ty.clone(),
            ));
        }
        let translate = |p: &super::references::StoragePath| {
            let (origin, _) = names.scoped_sources.get(&p.root)?;
            let [base] = origin.paths.as_slice() else {
                return None;
            };
            let mut path = base.clone();
            path.path.extend_from_slice(&p.path);
            Some(path)
        };
        let (_, ty) = names.scoped_sources.get(&first.root)?;
        let paths = place.paths.iter().map(translate).collect::<Option<_>>()?;
        let guards = place.guards.iter().map(translate).collect::<Option<_>>()?;
        Some((
            LocalReference {
                tag: place.tag,
                paths,
                guards,
            },
            ty.clone(),
        ))
    }
    pub(super) fn scope_access(
        &self,
        place: &LocalReference,
        write: bool,
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if write {
            self.note_mutex_write(place, names, pos);
        }
        for r in self.scopes.iter().rev().take(1) {
            let Some((place, _)) = self.scoped_source(r, place, names) else {
                continue;
            };
            r.accesses
                .borrow_mut()
                .push((place.clone(), write, self.current, pos));
            for loan in &r.loans {
                if (write || loan.write)
                    && self.locations_overlap(&loan.place, &place)
                    && self.block_reaches(loan.block, self.current)
                {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        format!("overlapping scoped borrow of {}", place.paths[0].root),
                    ).related(&self.project.modules[loan.module].source, loan.pos, "Borrowed by this scoped task"));
                }
            }
        }
        Ok(())
    }

    fn block_reaches(&self, from: usize, to: usize) -> bool {
        let mut seen = HashSet::new();
        let mut todo = vec![from];
        while let Some(b) = todo.pop() {
            if b == to {
                return true;
            }
            if !seen.insert(b) {
                continue;
            }
            match &self.blocks[b].end {
                Some(super::Terminator::Jump { to, .. }) => todo.push(*to),
                Some(super::Terminator::Branch { yes, no, .. }) => todo.extend([*yes, *no]),
                _ => {}
            }
        }
        false
    }

    pub(super) fn scoped_spawn(
        &mut self,
        module: usize,
        scope: usize,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let Some(token) = self.scopes.last().map(|r| r.token) else {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "scoped spawn requires a live thread.scope",
            ));
        };
        let Some((&f, inputs)) = ids.split_first() else {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "spawn expects a callback",
            ));
        };
        let fn_ty = self.steps[f].ty.clone();
        if !matches!(&fn_ty, Ty::Closure(_))
            || !call.types.is_empty()
            || call.arguments[0].access == Access::Mut
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "spawn expects a callable and its arguments",
            ));
        }
        if self.steps[scope].ty != self.steps[token].ty {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "spawn requires the current thread scope",
            ));
        }
        self.check_send(&fn_ty, &mut HashSet::new(), pos)?;
        let mut params = vec![];
        let mut loans = vec![];
        let mut writes = vec![];
        let mut geometry = vec![];
        for (i, &id) in inputs.iter().enumerate() {
            let at = i + 1;
            let access = call.arguments[at].access;
            let mutable = access == Access::Mut;
            let ty = self.steps[id].ty.clone();
            self.check_sync(&ty, pos)?;
            if mutable && ty.owns_resources() {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "lend a mutable payload through as_mut() to keep its owner in the scope",
                ));
            }
            params.push((ty, access));
            let Some(input) = call.places.get(at).and_then(Option::as_ref) else {
                if mutable {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        "mut requires a local binding or subrange",
                    ));
                }
                continue;
            };
            let place = &input.place;
            self.validate_place(module, place, names, pos)?;
            if !self.current_argument(input, names) {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    format!("{} changed during argument evaluation", place.paths[0].root),
                ));
            }
            self.scope_access(place, mutable, names, pos)?;
            let r = self.scopes.last().unwrap();
            let Some((canonical, root_ty)) = self.scoped_source(r, place, names) else {
                if mutable {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        "borrowed storage must outlive the scope. Pass a mut or ref parameter from its caller",
                    ));
                }
                continue;
            };
            if loans
                .iter()
                .any(|(p, m)| (mutable || *m) && self.locations_overlap(p, &canonical))
            {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "overlapping scoped arguments",
                ));
            }
            loans.push((canonical.clone(), mutable));
            if !mutable {
                continue;
            }
            let [path] = canonical.paths.as_slice() else {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "a scoped write needs one provable storage path",
                ));
            };
            if self.calls.len() != r.depth || !r.captures.contains_key(&path.root) {
                self.check_place_writable(place, pos)?;
            }
            let mut ty = root_ty;
            let mut steps = vec![];
            for step in &path.path {
                steps.push(match step {
                    Projection::BoxValue {
                        ty: inner,
                        writable: true,
                        ..
                    } => {
                        ty = inner.clone();
                        RegionStep::Boxed
                    }
                    Projection::BoxValue {
                        writable: false, ..
                    } => {
                        return Err(Diagnostic::new(
                            "BorrowError",
                            pos,
                            "as_ref() gives read-only access",
                        ));
                    }
                    Projection::Field(name) => {
                        let fields = ty.fields().expect("record");
                        let i = fields.iter().position(|f| f.name == *name).unwrap();
                        ty = fields[i].ty.clone();
                        RegionStep::Field(i)
                    }
                    Projection::Element { index, .. } => {
                        geometry.push(*index);
                        if let Ty::Vector(el) = ty {
                            ty = el.ty();
                        }
                        RegionStep::Element
                    }
                    Projection::Range { lo, hi, .. } => {
                        geometry.extend([*lo, *hi]);
                        RegionStep::Range
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            "BorrowError",
                            pos,
                            "scoped writes require a stable field, element or range",
                        ));
                    }
                });
            }
            writes.push(RegionWrite {
                root: path.root.clone(),
                path: steps,
            });
        }
        let (index, output, errors) = self.worker_callback(module, fn_ty, &params, pos)?;
        let region = self.scopes.last_mut().unwrap();
        region.live_borrows.extend(
            inputs
                .iter()
                .copied()
                .filter(|&id| self.steps[id].ty.carries_borrow()),
        );
        region.roots.extend(writes.iter().map(|w| w.root.clone()));
        region.loans.extend(loans.into_iter().map(|(place, write)| {
            Loan {
                module,
                pos,
                place,
                write,
                block: self.current,
                loops: self.loops[region.loop_base..]
                    .iter()
                    .map(|l| (l.header, l.unique_index))
                    .collect(),
            }
        }));
        region.errors.extend(errors.0.iter().cloned());
        if !writes.is_empty() {
            region.errors.insert("ShapeError".into());
        }
        let handle = RecordType::scoped_handle(output, errors);
        let mut args = vec![scope, f];
        args.extend_from_slice(inputs);
        args.extend(geometry);
        self.require_owner(f, pos, module);
        self.push(
            module,
            Instruction::Apply(
                Operator::Thread(ThreadOp::ScopedSpawn(
                    index,
                    inputs.len(),
                    handle,
                    crate::value::RegionWrites(writes),
                )),
                args,
            ),
            pos,
        )
    }
}
