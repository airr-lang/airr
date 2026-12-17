//! A sufficient compositional rule for stable permutations. Number the
//! occurrences at entry. An adjacent swap changes the relative order of
//! exactly those two occurrences. If their keys differ, no equivalence
//! class changes order. The property composes along both branches, each
//! iteration, and checked calls. Other writes are rejected for this place.
use super::*;
use crate::parser::Access;

#[derive(serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Effect {
    Swap {
        position: Position,
        obligation: usize,
    },
    Call {
        call: usize,
        parameter: String,
    },
}

// Only a whole, unconditional postcondition can request an effect proof.
// Do not expose a weaker logical expansion inside premises or negations.
fn requested<'a>(c: &'a Clause<'a>) -> Result<Option<&'a str>, Diagnostic> {
    let Some(post) = call::direct(&c.goal) else {
        return Ok(None);
    };
    if post.name != "StablePermutation" {
        return Ok(None);
    }
    let bad = || {
        error(
            c.pos,
            "expected StablePermutation(old(xs), xs) on a mutable ordered sequence",
        )
    };
    let [(_, before), (_, [(Expr::Name(name), _)])] = post.args.as_slice() else {
        return Err(bad());
    };
    let old = call::direct(before).ok_or_else(bad)?;
    if old.name != "old"
        || c.quantifier.is_some()
        || !matches!(old.args.as_slice(), [(_, [(Expr::Name(n), _)])] if n == name)
        || post
            .args
            .iter()
            .chain(&old.args)
            .any(|(arg, _)| arg.label.is_some() || arg.access != Access::Read)
    {
        return Err(bad());
    }
    Ok(Some(name))
}

impl Verifier<'_, '_> {
    pub(super) fn track_stability(
        &mut self,
        f: &Function<'_>,
        s: &State,
    ) -> Result<(), Diagnostic> {
        for c in &f.contract.ensures {
            let Some(name) = requested(c)? else { continue };
            let xs = s.get(name, c.pos)?;
            if !f.parameters.iter().any(|p| p.mutable && p.name == name)
                || !self.solver.orders.contains_key(&xs.seq(c.pos)?.element)
                || self
                    .project
                    .resolve_item(self.owner, "StablePermutation", c.pos, None)?
                    .is_some()
                || self
                    .project
                    .resolve_item(self.owner, "old", c.pos, None)?
                    .is_some()
            {
                return Err(error(
                    c.pos,
                    "expected stable permutation of a mutable TotalPreorder sequence",
                ));
            }
            self.checked.stable.insert(name.to_owned());
            self.solver.stability.entry(name.to_owned()).or_default();
        }
        Ok(())
    }

    pub(super) fn stable_swap(
        &mut self,
        name: &str,
        xs: &Seq,
        i: &V,
        j: &V,
        s: &State,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if !self.checked.stable.contains(name) {
            return Ok(());
        }
        let rank = &self.solver.orders[&xs.element];
        let (a, b) = (rank.read(xs.data.read(i)), rank.read(xs.data.read(j)));
        let adjacent = i.plus(1).eqv(j).or(j.plus(1).eqv(i));
        let distinct = a.le(&b).and(b.le(&a)).not();
        let goal = i.eqv(j).or(adjacent.and(distinct));
        let obligation = self.solver.prove(s, pos, "stable exchange", &goal);
        self.solver
            .stability
            .get_mut(name)
            .unwrap()
            .push(Effect::Swap {
                position: pos,
                obligation,
            });
        Ok(())
    }

    pub(super) fn post(&mut self, s: &State, c: &Clause<'_>) -> Result<V, Diagnostic> {
        if let Some(name) = requested(c)? {
            // The effect proof is separate. Only ordinary permutation
            // facts enter the logical context of a caller.
            let a = self.old[name].seq(c.pos)?;
            let b = s.vars[name].seq(c.pos)?;
            return Ok(a.len.eqv(&b.len).and(a.counts.eqv(&b.counts)));
        }
        self.clause(s, c)
    }
}
