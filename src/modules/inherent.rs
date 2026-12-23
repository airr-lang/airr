use super::{Diagnostic, FunctionId, Item, NativeType, Position, Project, Ty, implementations};
use crate::parser::{InherentImpl, TypeName};
use std::collections::HashMap;

/// Index by method name. The nominal item handles Type::method, while the
/// receiver pattern distinguishes specializations at a call on a value.
pub(super) struct Method {
    item: Item,
    receiver: Ty,
    definition: FunctionId,
}

impl<'a> Project<'a> {
    pub fn inherent_block(&self, id: FunctionId) -> Option<&InherentImpl<'a>> {
        let FunctionId::Inherent(owner, index, _) = id else {
            return None;
        };
        Some(&self.modules[owner].file.inherent[index])
    }

    pub(super) fn collect_inherent(&mut self) -> Result<(), Diagnostic> {
        for (owner, module) in self.modules.iter().enumerate() {
            for (index, block) in module.file.inherent.iter().enumerate() {
                let pos = block.pos;
                let error = |pos, message: String| {
                    Diagnostic::new("TypeError", pos, message).in_file(&module.source)
                };
                let name = match &block.receiver {
                    TypeName::Named(name) => name,
                    TypeName::Applied { constructor, .. } => constructor,
                    _ => return Err(error(pos, "expected a named type in impl".into())),
                };
                let item = match self.type_item(owner, name, pos, None)? {
                    Some(item @ (Item::Struct(m, _) | Item::Enum(m, _)))
                        if self.package(m) == self.package(owner) =>
                    {
                        item
                    }
                    Some(item @ Item::Type(NativeType::Scalar(&Ty::String)))
                        if self.is_standard(owner) =>
                    {
                        item
                    }
                    _ => {
                        return Err(error(
                            pos,
                            format!(
                                "inherent impl of {name} requires a type defined in this package"
                            ),
                        ));
                    }
                };
                let mut types = HashMap::new();
                for (i, &parameter) in block.generics.iter().enumerate() {
                    if !block.receiver.any_name(&|n| n == parameter) {
                        return Err(error(
                            pos,
                            format!("unconstrained impl type parameter {parameter}"),
                        ));
                    }
                    types.insert(parameter.to_string(), Ty::Infer(i));
                }
                let (symbols, _) = self
                    .symbolic_bounds(owner, &block.bounds, &mut types, &[], pos)
                    .map_err(|e| e.in_file(&module.source))?;
                let receiver = self
                    .bound_type(owner, &block.receiver, &types, None, pos)
                    .map_err(|e| e.in_file(&module.source))?;
                types.insert("Self".into(), receiver.clone());
                for (slot, function) in block.methods.iter().enumerate() {
                    self.validate_signature(owner, function, types.clone())
                        .map_err(|e| e.in_file(&module.source))?;
                    let entries = self.inherent.entry(function.name).or_default();
                    if entries.iter().any(|other| {
                        other.item == item
                            && implementations::overlap(&receiver, symbols, &other.receiver)
                    }) {
                        return Err(error(
                            function.pos,
                            format!("duplicate inherent method {} for {name}", function.name),
                        ));
                    }
                    entries.push(Method {
                        item,
                        receiver: receiver.clone(),
                        definition: FunctionId::Inherent(owner, index, slot),
                    });
                }
            }
        }
        Ok(())
    }

    pub fn method_visible(&self, from: usize, id: FunctionId, public_only: bool) -> bool {
        let (owner, function) = self.function(id);
        function.public
            || (!public_only
                && std::iter::successors(Some(from), |&m| self.modules[m].parent)
                    .any(|m| m == owner))
    }

    pub(crate) fn associated_item(
        &self,
        from: usize,
        item: Item,
        name: &str,
        public_only: bool,
    ) -> Result<Option<Item>, String> {
        if let Item::Predicate(owner, i) = item {
            let p = &self.modules[owner].file.predicates[i];
            let ctor = p
                .family
                .constructor(name)
                .ok_or_else(|| format!("unknown proof constructor {name} in {}", p.name))?;
            return Ok(Some(Item::ProofConstructor(owner, i, ctor)));
        }
        if !matches!(item, Item::Struct(..) | Item::Enum(..) | Item::Type(_)) {
            return Ok(None);
        }
        if let Some(id) = self.associated_function(from, item, name, public_only)? {
            return Ok(Some(Item::Inherent(id)));
        }
        if name == "try_from"
            && let Item::Struct(m, i) = item
            && let decl = &self.modules[m].file.structs[i]
            && (decl.refinement.is_some() || decl.nat_bound().is_some())
        {
            return Ok(Some(Item::RefinementCheck(m, i)));
        }
        if let Item::Enum(owner, i) = item {
            let e = &self.modules[owner].file.enums[i];
            let v = e
                .variants
                .iter()
                .position(|(variant, _)| *variant == name)
                .ok_or_else(|| {
                    if name == "pow" && self.is_std_enum(owner, i, "Nat") {
                        "unknown variant pow in Nat. Nat::pow is a proof fn term. In executable contracts or invariants use 256u64 for 2^8 or (1u64 << k) for 2^k with k: u64 and k < 64".into()
                    } else {
                        format!("unknown variant {name} in {}", e.name)
                    }
                })?;
            return Ok(Some(Item::Variant(owner, i, v)));
        }
        Ok(None)
    }

    pub(crate) fn associated_function(
        &self,
        from: usize,
        item: Item,
        name: &str,
        public_only: bool,
    ) -> Result<Option<FunctionId>, String> {
        let Some(methods) = self.inherent.get(name) else {
            return Ok(None);
        };
        let mut found = None;
        let mut private = false;
        for method in methods.iter().filter(|method| method.item == item) {
            if !self.method_visible(from, method.definition, public_only) {
                private = true;
            } else if found.replace(method.definition).is_some() {
                return Err(format!("ambiguous associated function {name}"));
            }
        }
        if found.is_none() && private {
            return Err(format!("private associated function {name}"));
        }
        Ok(found)
    }

    /// Use the same receiver, generic bounds and visibility checks as a dot call.
    #[cfg(feature = "compiler")]
    pub(crate) fn visible_inherent_methods<'p>(
        &'p self,
        from: usize,
        receiver: &'p Ty,
    ) -> impl Iterator<Item = &'a str> + 'p {
        self.inherent.keys().copied().filter(move |name| {
            matches!(
                self.inherent_method(name, receiver, Position::START),
                Ok(Some(id)) if self.method_visible(from, id, false)
            )
        })
    }

    pub fn inherent_method(
        &self,
        name: &str,
        receiver: &Ty,
        pos: Position,
    ) -> Result<Option<FunctionId>, Diagnostic> {
        let Some(methods) = self.inherent.get(name) else {
            return Ok(None);
        };
        for method in methods {
            let (owner, function) = self.function(method.definition);
            if !function
                .parameters
                .first()
                .is_some_and(|p| p.name == "self")
            {
                continue;
            }
            let block = self.inherent_block(method.definition).unwrap();
            let mut args = vec![None; block.generics.len()];
            if !implementations::match_type(&method.receiver, receiver, &mut args) {
                continue;
            }
            if !block.bounds.is_empty() {
                let Some(values) = args.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut types = block
                    .generics
                    .iter()
                    .map(|p| p.to_string())
                    .zip(values)
                    .collect();
                if self
                    .select_bounds(owner, &block.generics, &block.bounds, &mut types, pos, None)?
                    .is_none()
                {
                    continue;
                }
            }
            return Ok(Some(method.definition));
        }
        Ok(None)
    }

    pub(crate) fn nominal_item(&self, ty: &Ty) -> Option<Item> {
        let (module, name) = match ty {
            Ty::Struct(s) => (&s.0.module, &s.0.name),
            Ty::Enum(e) => (&e.0.module, &e.0.name),
            Ty::String => return Some(Item::Type(NativeType::Scalar(&Ty::String))),
            _ => return None,
        };
        let owner = self.modules.iter().position(|m| m.identity == *module)?;
        self.direct(owner, name).map(|(item, _)| item)
    }
}
