//! Reuse observations only for the next revision of the same editor document.
//! The caller already checked the complete dependency snapshot. Nothing here
//! satisfies a CLI check, proof obligation or Rust preview.
use super::{Facts, Position, concrete_signature};
use crate::{diagnostic::Diagnostic, modules::Project};
use sha2::{Digest, Sha256};
use std::{cell::RefCell, collections::HashMap};

type Hash = [u8; 32];

#[derive(Default)]
pub(crate) struct Memo {
    context: Hash,
    bodies: HashMap<Position, Hash>,
    saved: HashMap<Position, Facts>,
    pub reused: u64,
    pub checked: u64,
}

impl Memo {
    pub(in crate::check) fn prepare(&mut self, project: &Project<'_>) {
        self.reused = 0;
        self.checked = 0;
        let root = &project.modules[0];
        let text = root.source_text.as_bytes();
        let mut context = Sha256::new();
        let mut bodies = HashMap::new();
        let mut start = 0;
        // Only ordinary functions with complete, stable signatures may change
        // independently. Include everything else (inferred signatures, impls,
        // constants, contracts, etc.) verbatim in the enclosing context.
        for f in &root.file.functions {
            let Some(span) = f
                .contract
                .body_span
                .clone()
                .filter(|_| concrete_signature(f))
            else {
                continue;
            };
            if span.start < start || span.end >= text.len() {
                *self = Self::default();
                return;
            }
            context.update((span.start - start).to_le_bytes());
            context.update(&text[start..span.start]);
            // Observations carry source coordinates, including call targets.
            context.update(f.pos.line.to_le_bytes());
            context.update(f.pos.column.to_le_bytes());
            // A later method or inferred declaration might share a line with
            // the closing brace, or move when the body gains a line.
            let body = &text[span.clone()];
            let lines = body
                .iter()
                .enumerate()
                .filter(|&(i, &b)| b == b'\n' || b == b'\r' && body.get(i + 1) != Some(&b'\n'))
                .count();
            context.update(lines.to_le_bytes());
            let suffix = root.source_text[span.end + 1..]
                .split(['\n', '\r'])
                .next()
                .unwrap();
            let width = if suffix.trim().is_empty() {
                0
            } else {
                root.source_text[span.clone()]
                    .rsplit(['\n', '\r'])
                    .next()
                    .unwrap()
                    .chars()
                    .count()
            };
            context.update(width.to_le_bytes());
            bodies.insert(f.pos, Sha256::digest(&text[span.clone()]).into());
            start = span.end;
        }
        context.update(&text[start..]);
        let context = context.finalize().into();
        if self.context != context {
            self.saved.clear();
        } else {
            // Nested signature-only calls never read the body. Expanded calls
            // record transitive reads in the same Facts as their caller.
            self.saved.retain(|pos, facts| {
                bodies.contains_key(pos)
                    && facts
                        .bodies
                        .iter()
                        .all(|p| self.bodies.get(p) == bodies.get(p))
            });
        }
        self.context = context;
        self.bodies = bodies;
    }

    pub(in crate::check) fn check(
        &mut self,
        hints: &RefCell<Facts>,
        pos: Position,
        check: impl FnOnce() -> Result<(), Diagnostic>,
    ) -> Result<(), Diagnostic> {
        if let Some(saved) = self.saved.get(&pos) {
            self.reused += 1;
            hints.borrow_mut().merge(saved);
            return Ok(());
        }
        self.checked += 1;
        if !self.bodies.contains_key(&pos) {
            return check();
        }
        let previous = hints.take();
        let result = check();
        let facts = hints.replace(previous);
        // A later type error must not hide earlier declarations or the
        // observations collected before that error in the current body.
        hints.borrow_mut().merge(&facts);
        result?;
        // Import ordinals are local to the current Project.
        if facts.imported.is_empty() && facts.bodies.contains(&pos) {
            self.saved.insert(pos, facts);
        }
        Ok(())
    }

    pub(crate) fn bytes(&self) -> usize {
        size_of::<Self>()
            + self.bodies.capacity() * 64
            + self.saved.capacity() * (size_of::<Facts>() + 32)
            + self.saved.values().map(Facts::bytes).sum::<usize>()
    }
}

impl Facts {
    fn merge(&mut self, other: &Self) {
        self.writes.extend(&other.writes);
        self.aliases.extend(other.aliases.clone());
        self.launches.extend(other.launches.clone());
        self.targets.extend(&other.targets);
        self.parameters.extend(other.parameters.clone());
        for (&pos, types) in &other.types {
            self.types
                .entry(pos)
                .or_default()
                .extend(types.iter().cloned());
        }
        for (&pos, (prefix, labels)) in &other.labels {
            self.labels
                .entry(pos)
                .or_insert_with(|| (prefix, Default::default()))
                .1
                .extend(labels.iter().cloned());
        }
        for (&pos, entries) in &other.signatures {
            let signatures = self.signatures.entry(pos).or_default();
            for (name, lines) in entries {
                signatures.entry(name.clone()).or_default().extend(lines);
            }
        }
        for (&pos, item) in &other.imported {
            self.imported
                .entry(pos)
                .and_modify(|old| {
                    if old != item {
                        *old = None;
                    }
                })
                .or_insert_with(|| item.clone());
        }
    }

    fn bytes(&self) -> usize {
        let strings = self
            .types
            .values()
            .chain(self.labels.values().map(|(_, set)| set))
            .flatten()
            .chain(self.signatures.values().flat_map(|s| s.keys()))
            .chain(self.launches.values())
            .chain(self.aliases.values().map(|(name, _)| name));
        (self.bodies.capacity() + self.writes.capacity() + self.targets.capacity()) * 64
            + (self.types.capacity()
                + self.labels.capacity()
                + self.signatures.capacity()
                + self.launches.capacity()
                + self.aliases.capacity()
                + self.parameters.capacity())
                * 128
            + strings.map(|s| s.capacity() + 384).sum::<usize>()
            + self
                .parameters
                .values()
                .map(|v| v.capacity() * size_of::<Position>())
                .sum::<usize>()
            + self
                .signatures
                .values()
                .flat_map(|s| s.values())
                .map(|lines| lines.len() * 48)
                .sum::<usize>()
    }
}
