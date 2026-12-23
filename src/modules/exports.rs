use super::{Diagnostic, Item, NativeType, Project, module_error};

impl Project<'_> {
    // The parser's child declarations have been consumed by the loader. Use
    // the resolved visibility and aliases, including inline and cfg'd modules.
    #[cfg(any(feature = "cpp", all(feature = "web-packages", target_arch = "wasm32")))]
    pub(crate) fn public_modules(&self, owner: usize) -> std::collections::BTreeMap<&str, usize> {
        let module = &self.modules[owner];
        module
            .items
            .iter()
            .filter_map(|(&name, &(item, public))| public.then_some((name, item)))
            .chain(module.exports.iter().map(|(&name, &item)| (name, item)))
            .filter_map(|(name, item)| match item {
                Item::Module(id) if self.modules[id].owned => Some((name, id)),
                _ => None,
            })
            .collect()
    }

    /// Enumerate proofs using the spelling available to a caller of this module.
    /// Resolve glob members again so an ambiguous or shadowed name cannot leak in.
    #[cfg(feature = "query")]
    pub(crate) fn imported_proofs(
        &self,
        owner: usize,
    ) -> impl Iterator<Item = (usize, usize, String)> {
        self.modules[owner]
            .file
            .imports
            .iter()
            .flat_map(move |import| {
                let path = import.path.strip_suffix(&["*"]).unwrap_or(&import.path);
                let (single, module) = match self.path(owner, path, false) {
                    Ok(Item::Proof(m, i)) => (Some((m, i, import.alias.to_owned())), None),
                    Ok(Item::Module(id)) => (None, Some(&self.modules[id])),
                    _ => (None, None),
                };
                let members = module.into_iter().flat_map(|m| {
                    let local = m
                        .file
                        .proofs
                        .iter()
                        .filter(|d| d.public)
                        .map(|d| d.proof.name());
                    let exported = m.exports.iter().filter_map(|(&name, item)| {
                        matches!(item, Item::Proof(..)).then_some(name)
                    });
                    local.chain(exported)
                });
                single.into_iter().chain(members.filter_map(move |name| {
                    let spelling = if import.alias == "*" {
                        name.to_owned()
                    } else {
                        format!("{}::{name}", import.alias)
                    };
                    match self.resolve_item(owner, &spelling, import.pos, None) {
                        Ok(Some(Item::Proof(m, i))) => Some((m, i, spelling)),
                        _ => None,
                    }
                }))
            })
    }

    // Keep the original item so a re-export of a trait, a type, or a generic
    // function has the same identity and defining scope at every entry point.
    pub(super) fn collect_exports(&mut self) -> Result<(), Diagnostic> {
        let mut pending = Vec::new();
        for (owner, module) in self.modules.iter().enumerate() {
            for (index, import) in module.file.imports.iter().enumerate() {
                if import.public {
                    pending.push((owner, index));
                }
            }
        }
        while !pending.is_empty() {
            let count = pending.len();
            let mut deferred = Vec::new();
            let mut unresolved = None;
            for (owner, index) in pending {
                let module = &self.modules[owner];
                let import = &module.file.imports[index];
                let name = import.alias;
                let diag = |message| module_error(import.pos, message).in_file(&module.source);
                let item = match self.export_target(owner, index) {
                    Ok(item) => item,
                    Err(reason) => {
                        deferred.push((owner, index));
                        unresolved.get_or_insert_with(|| {
                            diag(format!("unresolved re-export {name}: {reason}"))
                        });
                        continue;
                    }
                };
                if !self.item_public(item) {
                    return Err(diag(format!("cannot re-export private item {name}")));
                }
                if self
                    .direct(owner, name)
                    .is_some_and(|(other, _)| other != item)
                {
                    return Err(diag(format!("conflicting name {name}")));
                }
                self.modules[owner].exports.insert(name, item);
            }
            if deferred.len() == count {
                return Err(unresolved.expect("deferred re-export has a diagnostic"));
            }
            pending = deferred;
        }
        Ok(())
    }

    fn export_target(&self, owner: usize, index: usize) -> Result<Item, String> {
        let imports = &self.modules[owner].file.imports;
        let path = &imports[index].path;
        self.path(owner, path, false).or_else(|why| {
            // Bare names can also expose a primitive from the default environment,
            // e.g. 'pub use Vec' in std::vec. An explicit import takes precedence.
            if let &[name] = path.as_slice()
                && !imports.iter().any(|i| i.alias == name && i.path != [name])
            {
                if let Some(ty) = NativeType::named(name) {
                    return Ok(Item::Type(ty));
                }
                if crate::check::builtin(name).is_some() {
                    return Ok(Item::Primitive(owner, index));
                }
                if let Some(item) = self.prelude_item(name) {
                    return Ok(item);
                }
            }
            Err(why)
        })
    }

    fn item_public(&self, item: Item) -> bool {
        match item {
            Item::Module(id) => self.modules[id].parent.is_none_or(|parent| {
                self.modules[parent]
                    .items
                    .values()
                    .any(|&(item, public)| item == Item::Module(id) && public)
            }),
            Item::Function(owner, i) => self.modules[owner].file.functions[i].public,
            Item::Inherent(id) => self.function(id).1.public,
            Item::Constant(owner, i) => self.modules[owner].file.constants[i].public,
            Item::Proof(owner, i) => self.modules[owner].file.proofs[i].public,
            Item::Relation(owner, i) => self.modules[owner].file.relations[i].0.public,
            Item::Lemma(owner, i) => self.modules[owner].file.lemmas[i].public,
            Item::Predicate(owner, i) | Item::ProofConstructor(owner, i, _) => {
                self.modules[owner].file.predicates[i].public
            }
            Item::Struct(owner, i) | Item::RefinementCheck(owner, i) => self.modules[owner].file.structs[i].public,
            Item::TypeAlias(owner, i) => self.modules[owner].file.type_aliases[i].public,
            Item::Enum(owner, i) | Item::Variant(owner, i, _) => {
                self.modules[owner].file.enums[i].public
            }
            Item::Template(owner, i) => self.modules[owner].file.templates[i].public,
            Item::Trait(id) | Item::TraitMethod(id, _) => self.trait_decl(id).public,
            Item::RustDeclaration(_) | Item::ProofImport(_) => true,
            Item::Type(_) | Item::ArenaNew(_) | Item::Primitive(..) | Item::RustCrate(_) | Item::RustFunction(_) => {
                true
            }
        }
    }
}
