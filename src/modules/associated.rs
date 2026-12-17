use super::{Diagnostic, Implementation, Position, Project, TraitId};
use crate::{
    parser::{TraitRef, TypeName},
    value::{ErrorSet, Ty},
};
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

struct Bound {
    id: TraitId,
    receiver: Ty,
    arguments: Vec<Ty>,
    equalities: Vec<(String, Ty)>,
}

#[derive(Default)]
pub(crate) struct Projections {
    pub types: HashMap<String, Ty>,
    pub bounds: HashMap<String, Vec<usize>>,
}

impl Project<'_> {
    fn bound(
        &self,
        owner: usize,
        reference: &TraitRef,
        receiver: Ty,
        scope: &HashMap<String, Ty>,
        pos: Position,
    ) -> Result<Bound, Diagnostic> {
        let id = self.trait_id(owner, reference, pos)?;
        let resolve = |t: &TypeName| self.bound_type(owner, t, scope, None, pos);
        let mut arguments = self
            .explicit_trait_arguments(id, reference)
            .iter()
            .map(resolve)
            .collect::<Result<Vec<_>, _>>()?;
        arguments.resize(self.trait_decl(id).parameters.len(), receiver.clone());
        Ok(Bound {
            id,
            receiver,
            arguments,
            equalities: reference
                .equalities
                .iter()
                .map(|(n, t)| Ok((n.clone(), resolve(t)?)))
                .collect::<Result<_, Diagnostic>>()?,
        })
    }

    fn assumption(&self, bound: Bound, path: &str, next: &mut usize) -> Implementation {
        let tr = self.trait_decl(bound.id);
        let mut types = HashMap::from([("Self".into(), bound.receiver.clone())]);
        for a in &tr.associated {
            let ty = if let Some((_, ty)) = bound.equalities.iter().find(|(n, _)| n == a.name) {
                ty.clone()
            } else if tr.is_effect(a) {
                Ty::Errors(ErrorSet(vec![format!("{path}::{}", a.name)]))
            } else {
                *next += 1;
                Ty::Infer(*next - 1)
            };
            types.insert(format!("Self::{}", a.name), ty);
        }
        Implementation {
            trait_id: bound.id,
            source: None,
            receiver: bound.receiver,
            arguments: bound.arguments,
            types,
            methods: vec![],
            bounds: HashMap::new(),
        }
    }

    // Export only projections guaranteed by the public declaration. The same
    // walk serves generic signatures (assume the bounds) and impls (prove them).
    fn projections(
        &self,
        item: &Implementation,
        prefix: &str,
        pos: Position,
        active: &mut Vec<TraitId>,
        resolve: &mut impl FnMut(Bound, &str) -> Result<Rc<Implementation>, Diagnostic>,
    ) -> Result<HashMap<String, Ty>, Diagnostic> {
        let tr = self.trait_decl(item.trait_id);
        let mut out: HashMap<_, _> = tr
            .associated
            .iter()
            .map(|a| {
                (
                    a.name.to_owned(),
                    item.types[&format!("Self::{}", a.name)].clone(),
                )
            })
            .collect();
        if active.contains(&item.trait_id) {
            return Ok(out);
        }
        active.push(item.trait_id);
        let mut ambiguous = HashSet::new();
        for a in &tr.associated {
            for reference in &a.bounds {
                let path = format!("{prefix}::{}", a.name);
                let bound = self.bound(
                    item.trait_id.owner,
                    reference,
                    out[a.name].clone(),
                    &self.trait_bindings(item),
                    pos,
                )?;
                let proof = resolve(bound, &path)?;
                for (n, ty) in self.projections(&proof, &path, pos, active, resolve)? {
                    let name = format!("{}::{n}", a.name);
                    if out.insert(name.clone(), ty).is_some() {
                        ambiguous.insert(name);
                    }
                }
            }
        }
        active.pop();
        out.retain(|n, _| !ambiguous.contains(n));
        Ok(out)
    }

    pub(crate) fn associated_types(
        &self,
        item: &Implementation,
        prefix: &str,
        pos: Position,
    ) -> Result<Projections, Diagnostic> {
        let mut bounds = HashMap::<_, Vec<usize>>::new();
        let types = self.projections(item, prefix, pos, &mut vec![], &mut |bound, path| {
            let matches =
                self.candidates(bound.id, &bound.receiver, Some(&bound.arguments), pos)?;
            let &index = matches.first().ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!(
                        "{path} ({:?}) does not implement {}",
                        bound.receiver,
                        self.trait_decl(bound.id).name
                    ),
                )
            })?;
            let proof = self.instance(index);
            for (name, expected) in bound.equalities {
                let actual = &proof.types[&format!("Self::{name}")];
                if *actual != expected {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("{path}::{name} expects {expected:?}, received {actual:?}"),
                    ));
                }
            }
            bounds.entry(path.to_owned()).or_default().push(index);
            Ok(proof)
        })?;
        let types: HashMap<_, _> = types
            .into_iter()
            .map(|(n, t)| (format!("{prefix}::{n}"), t))
            .collect();
        bounds.retain(|name, _| types.contains_key(name));
        Ok(Projections { types, bounds })
    }

    pub(super) fn symbolic_trait(&self, id: TraitId) -> Result<HashMap<String, Ty>, Diagnostic> {
        let tr = self.trait_decl(id);
        let arguments = (1..=tr.parameters.len()).map(Ty::Infer).collect();
        let mut next = 1 + tr.parameters.len();
        let root = self.assumption(
            Bound {
                id,
                receiver: Ty::Infer(0),
                arguments,
                equalities: vec![],
            },
            "Self",
            &mut next,
        );
        let mut types = self.trait_bindings(&root);
        let projections =
            self.projections(&root, "Self", tr.pos, &mut vec![], &mut |bound, path| {
                Ok(Rc::new(self.assumption(bound, path, &mut next)))
            })?;
        types.extend(
            projections
                .into_iter()
                .map(|(n, t)| (format!("Self::{n}"), t)),
        );
        Ok(types)
    }

    pub(super) fn symbolic_bounds(
        &self,
        owner: usize,
        bounds: &[(&str, TraitRef)],
        types: &mut HashMap<String, Ty>,
        method_parameters: &[&str],
        pos: Position,
    ) -> Result<(usize, Vec<Rc<Implementation>>), Diagnostic> {
        // Several bounds may constrain the same trait instance. Give each
        // unconstrained associated type one rigid symbol before resolving any
        // bound that refers to it, including bounds on a later parameter.
        let mut clauses = indexmap::IndexMap::new();
        for (p, reference) in bounds {
            let id = self.trait_id(owner, reference, pos)?;
            clauses
                .entry((
                    *p,
                    id,
                    self.trait_arguments(id, reference, &TypeName::Named((*p).into())),
                ))
                .or_insert_with(Vec::new)
                .extend(&reference.equalities);
        }
        let mut next = types.len();
        let mut seen = HashSet::new();
        let mut ambiguous = HashSet::new();
        let mut pending = Vec::new();
        for ((p, id, args), equalities) in clauses {
            let bound = Bound {
                id,
                receiver: types[p].clone(),
                arguments: vec![],
                equalities: vec![],
            };
            // Give method parameters the same identity across renamed overrides.
            // An error projected from Self may refer to a distinct impl parameter
            // with the same spelling as a parameter in the trait method.
            let symbol = method_parameters
                .iter()
                .position(|&name| name == p)
                .map_or_else(|| p.to_owned(), |i| format!("@{i}"));
            let proof = self.assumption(bound, &symbol, &mut next);
            for a in &self.trait_decl(id).associated {
                let key = format!("{p}::{}", a.name);
                if !seen.insert(key.clone()) {
                    types.remove(&key);
                    ambiguous.insert(key);
                } else if !equalities.iter().any(|(n, _)| n == a.name) {
                    types.insert(key, proof.types[&format!("Self::{}", a.name)].clone());
                }
            }
            pending.push((p, symbol, args, equalities, proof));
        }
        let mut evidence = Vec::new();
        while !pending.is_empty() {
            let count = pending.len();
            let mut deferred = Vec::new();
            for (p, symbol, args, equalities, mut proof) in pending {
                let mut dependencies = args.iter().chain(equalities.iter().map(|(_, t)| t));
                if dependencies.any(|t| {
                    t.any_name(&|n| {
                        n.split_once("::")
                            .is_some_and(|(base, _)| types.contains_key(base))
                            && !types.contains_key(n)
                    })
                }) {
                    deferred.push((p, symbol, args, equalities, proof));
                    continue;
                }
                proof.arguments = args
                    .iter()
                    .map(|t| self.bound_type(owner, t, types, None, pos))
                    .collect::<Result<_, _>>()?;
                let mut constraints = HashMap::new();
                for (name, ty) in equalities {
                    let ty = self.bound_type(owner, ty, types, None, pos)?;
                    if constraints
                        .insert(format!("Self::{name}"), ty.clone())
                        .is_some_and(|old| old != ty)
                    {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("conflicting constraints on {name}"),
                        ));
                    }
                }
                proof.types.extend(constraints);
                let values =
                    self.projections(&proof, &symbol, pos, &mut vec![], &mut |bound, path| {
                        let proof = Rc::new(self.assumption(bound, path, &mut next));
                        evidence.push(proof.clone());
                        Ok(proof)
                    })?;
                for (name, ty) in values {
                    let head = name.split("::").next().unwrap();
                    if !ambiguous.contains(&format!("{p}::{head}")) {
                        types.insert(format!("{p}::{name}"), ty);
                    }
                }
                evidence.push(Rc::new(proof));
            }
            if deferred.len() == count {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "ambiguous or cyclic associated type in trait bounds",
                ));
            }
            pending = deferred;
        }
        Ok((next, evidence))
    }
}
