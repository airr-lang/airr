use super::{Compiler, Diagnostic, Instruction, Locals, Position};
use crate::{parser::MarkerLifetimes, value::MarkerKind};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

type Sources = BTreeSet<usize>;

#[derive(Default)]
pub(super) struct Markers {
    // Each region starts with the sources required by the signature.
    regions: Vec<Sources>,
    flexible: HashSet<usize>,
    bounds: Vec<(usize, usize)>,
    values: HashMap<usize, usize>,
    conversions: Vec<(usize, usize, MarkerKind)>,
}

impl Markers {
    fn region(&mut self, sources: Sources, flexible: bool) -> usize {
        let id = self.regions.len();
        if flexible {
            self.flexible.insert(id);
        }
        self.regions.push(sources);
        id
    }
}

impl Compiler<'_, '_> {
    // A definition must work for the declared lifetimes. At a call the
    // arguments may be reborrowed for a shorter common lifetime, independently
    // of every other invocation of the same function.
    pub(super) fn marker_regions(
        &mut self,
        contract: &MarkerLifetimes,
        inputs: &[usize],
    ) -> BTreeMap<Sources, usize> {
        let mut regions = BTreeMap::new();
        let nested = !self.calls.is_empty();
        for sources in contract.inputs.values().chain(&contract.output) {
            if regions.contains_key(sources) {
                continue;
            }
            // A literal places no upper bound on the reborrow. The caller
            // can still choose a shorter lifetime for a non-static formal.
            let origins = sources
                .iter()
                .filter(|&&i| !self.steps[inputs[i]].static_text)
                .map(|&i| self.original_id(inputs[i]))
                .collect();
            let id = self.markers.region(origins, nested && !sources.is_empty());
            if nested {
                for (other, &prior) in &regions {
                    if sources.is_subset(other) {
                        self.markers.bounds.push((id, prior));
                    } else if other.is_subset(sources) {
                        self.markers.bounds.push((prior, id));
                    }
                }
            }
            regions.insert(sources.clone(), id);
        }
        regions
    }

    pub(super) fn marker_binding(
        &mut self,
        sources: &[String],
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let params = self
            .calls
            .last()
            .and_then(|call| call.function)
            .map(|id| self.project.function(id).1.parameters.as_slice())
            .unwrap_or_default();
        let indices = MarkerLifetimes::resolve(params, sources)
            .map_err(|message| Diagnostic::new("BorrowError", pos, message))?;
        if let Some(&region) = names.marker_regions.get(&indices) {
            return Ok(region);
        }
        let origins = indices
            .iter()
            .map(|&i| {
                names
                    .values
                    .get(params[i].name)
                    .map(|&id| self.original_id(id))
                    .ok_or_else(|| {
                        Diagnostic::new("BorrowError", pos, "marker source is no longer available")
                    })
            })
            .collect::<Result<_, _>>()?;
        Ok(self.markers.region(origins, false))
    }

    // Keep a conversion on its own SSA value. A shortened marker cannot
    // recover the longer lifetime by passing through an identity function.
    pub(super) fn marker_conversion(
        &mut self,
        module: usize,
        value: usize,
        region: usize,
        pos: Position,
        parameter: bool,
    ) -> Result<usize, Diagnostic> {
        let Some(kind) = self.steps[value].ty.borrowed_marker() else {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "nested ref sources require a PhantomData marker",
            ));
        };
        let alias = self.push(module, Instruction::Alias(value), pos)?;
        self.markers.values.insert(alias, region);
        if !(parameter
            && self.calls.is_empty()
            && matches!(self.steps[value].instruction, Instruction::BlockArgument(_))
            && self.steps[value].block == 0)
        {
            self.markers.conversions.push((value, alias, kind));
        }
        Ok(alias)
    }

    pub(super) fn verify_markers(&self) -> Result<(), Diagnostic> {
        let markers = &self.markers;
        if markers.conversions.is_empty() {
            return Ok(());
        }
        let incoming = self.all_predecessors();
        let mut origins = markers.regions.clone();
        let mut edges = Vec::new();
        for &(value, result, kind) in &markers.conversions {
            let target = markers.values[&result];
            let mut work = vec![value];
            let mut seen = HashSet::new();
            while let Some(id) = work.pop() {
                if !seen.insert(id) {
                    continue;
                }
                let actual = if let Some(&region) = markers.values.get(&id) {
                    region
                } else {
                    let input = &self.steps[id];
                    match input.instruction {
                        Instruction::Alias(source) => {
                            work.push(source);
                            continue;
                        }
                        Instruction::BlockArgument(slot) if !incoming[input.block].is_empty() => {
                            work.extend(incoming[input.block].iter().map(|args| args[slot]));
                            continue;
                        }
                        _ => {
                            // An elided lifetime is independent of every named input.
                            origins.push(BTreeSet::from([id]));
                            origins.len() - 1
                        }
                    }
                };
                if kind != MarkerKind::Contravariant {
                    edges.push((actual, target, result, kind));
                }
                if kind != MarkerKind::Covariant {
                    edges.push((target, actual, result, kind));
                }
            }
        }
        // A shorter lifetime must include every source of the longer one.
        // Propagate these finite sets through calls and loop back edges.
        loop {
            let mut changed = false;
            for (long, short) in markers
                .bounds
                .iter()
                .copied()
                .chain(edges.iter().map(|&(a, b, ..)| (a, b)))
            {
                if markers.flexible.contains(&short) && !origins[long].is_subset(&origins[short]) {
                    let more = origins[long].clone();
                    origins[short].extend(more);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (long, short, result, kind) in edges {
            if !origins[long].is_subset(&origins[short]) {
                let reason = match kind {
                    MarkerKind::Covariant => "covariant marker cannot lengthen a borrow",
                    MarkerKind::Contravariant => "contravariant marker cannot shorten a borrow",
                    MarkerKind::Invariant => "invariant marker requires identical borrow sources",
                };
                let step = &self.steps[result];
                return Err(Diagnostic::new("BorrowError", step.pos, reason).in_file(&step.source));
            }
        }
        Ok(())
    }
}
