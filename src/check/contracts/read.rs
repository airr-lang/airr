//! A guard and a direct, shared borrow can use the same checked lookup.
//! Keep the request local to one project. Rebuild it on certificate replay.
use super::*;

#[derive(serde::Serialize)]
pub(super) struct EntryRead {
    operation: usize,
    site: Position,
    slice_parameter: usize,
    index_parameter: usize,
    data: V,
    length: V,
    index: V,
    conversion: &'static str,
    requires_fact: usize,
}

impl EntryRead {
    pub(super) fn operation(&self) -> usize {
        self.operation
    }

    // Only the entry path. No earlier statements, branches, loans, or writes
    // can intervene between checking the external arguments and this read.
    fn parameters(f: &Function<'_>) -> Option<(usize, usize, Position)> {
        let [stmt] = f.body.as_slice() else {
            return None;
        };
        let [
            (Expr::Name(xs), _),
            (Expr::IndexBase(_), _),
            (Expr::Name(i), _),
            (Expr::Index { range: false }, site),
        ] = stmt.expression.as_slice()
        else {
            return None;
        };
        let c = &f.contract;
        let (length, base) = c.implicit?;
        let [slice] = f.return_origins.parameters() else {
            return None;
        };
        let p = f.parameters.get(*slice)?;
        let index = f.parameters.iter().position(|q| q.name == i)?;
        let q = &f.parameters[index];
        if f.parameters.len() != 2
            || stmt.binding.is_some()
            || !stmt.destination.is_empty()
            || p.name != xs
            || base != xs
            || !p.reference
            || p.mutable
            || q.reference
            || q.mutable
            || !matches!(&q.ty, Some(TypeName::Named(n)) if n == "i64")
            || c.slices.len() != 1
            || c.requires.len() != 1
            || !matches!(c.slices.get(base)?, TypeName::Named(n) if n == length)
        {
            return None;
        }
        Some((*slice, index, *site))
    }

    pub(super) fn request(v: &Verifier, f: &Function<'_>, s: &State, start: usize) -> Option<Self> {
        let (slice_parameter, index_parameter, site) = Self::parameters(f)?;
        let [goal] = v.solver.conditions.goals.get(start..)? else {
            return None;
        };
        let xs = f.parameters[slice_parameter].name;
        let i = f.parameters[index_parameter].name;
        let Term::Seq(seq) = v.old.get(xs)? else {
            return None;
        };
        let Term::Int(index) = v.old.get(i)? else {
            return None;
        };
        let (requires_fact, _) = s.origins.iter().find(|(_, origin)| {
            matches!(
                origin,
                Origin::Precondition {
                    kind: "requires",
                    slot: 0
                }
            )
        })?;
        // Equivalence is required here. A stronger entry contract must not
        // be weakened just because it also proves the same access safe.
        if (goal.line, goal.column) != (site.line, site.column)
            || goal.kind != "index bounds"
            || goal.operation != start
            || goal.conclusion != index.index(&seq.len)
            || goal.facts.get(*requires_fact)? != &goal.conclusion
            || s.vars.get(xs)? != v.old.get(xs)?
            || s.vars.get(i)? != v.old.get(i)?
            || !matches!(seq.element.as_str(), "i64" | "bool")
        {
            return None;
        }
        Some(Self {
            operation: start,
            site,
            slice_parameter,
            index_parameter,
            data: seq.data.clone(),
            length: seq.len.clone(),
            index: index.clone(),
            conversion: "checked_i64_to_usize",
            requires_fact: *requires_fact,
        })
    }
}

impl ContractSession {
    // Only the matching core proof can populate this field. Do not trust a
    // source position, trace label, or a call's proven_safe flag in isolation.
    pub(crate) fn checked_entry_read(
        &self,
        owner: usize,
        f: &Function<'_>,
    ) -> Option<(usize, usize, Position)> {
        let checked = self.verified(owner, f)?;
        let read = checked.read.as_ref()?;
        let site = EntryRead::parameters(f)?;
        (site == (read.slice_parameter, read.index_parameter, read.site)
            && checked.sites.contains(&(read.site, Operator::Index)))
        .then_some(site)
    }
}
