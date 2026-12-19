//! Rust types occur in checked instructions even when no Rust loader is linked.
mod signature;
pub(crate) use signature::{
    ArrayLength, Callback, Container, Effects, Guarantee, Permission, RustFunction, RustMap, RustThread,
    RustType, Signature,
};
use crate::modules::Item;
use std::{collections::BTreeMap, rc::Rc};

#[cfg(feature = "compiler")]
include!("rust_crates/host.rs");

#[derive(Default)]
pub(crate) struct RustCrates {
    aliases: Vec<String>,
    pub(crate) local_root: Option<usize>,
    modules: Vec<BTreeMap<String, Item>>,
    pub(crate) opaque_types: Vec<crate::value::RecordType>,
    arena_modules: BTreeMap<usize, usize>,
    // Rust can export a function and a module under the same name.
    function_modules: BTreeMap<usize, usize>,
    items: Vec<Rc<RustFunction>>,
    #[cfg(feature = "compiler")]
    dependencies: Vec<Dependency>,
    #[cfg(feature = "compiler")]
    local_sources: Option<local::Sources>,
    #[cfg(feature = "compiler")]
    package: Option<package::Package>,
    #[cfg(feature = "compiler")]
    cargo_references: BTreeSet<String>,
    #[cfg(feature = "compiler")]
    cargo_alias_start: usize,
    #[cfg(feature = "compiler")]
    standard: Option<standard::Library>,
    #[cfg(feature = "compiler")]
    pub(crate) build: Option<Rc<CargoProject>>,
}

impl RustCrates {
    pub(crate) fn dependency_alias(&self, id: usize) -> Option<&str> {
        self.aliases.get(id).map(String::as_str)
    }

    pub(crate) fn local_item(&self, name: &str) -> Option<Item> {
        self.modules[self.local_root?].get(name).copied()
    }

    pub(crate) fn item(&self, module: usize, name: &str) -> Result<Option<Item>, String> {
        #[cfg(feature = "compiler")]
        if let Some(std) = &self.standard
            && module >= std.root
        {
            return std.item(module, name);
        }
        Ok(self.modules[module].get(name).copied())
    }

    pub(crate) fn module(&self, item: Item) -> Option<usize> {
        match item {
            Item::RustCrate(id) => Some(id),
            Item::Type(crate::value::NativeType::Arena(id)) => self.arena_modules.get(&id).copied(),
            Item::RustFunction(id) => {
                let module = self.function_modules.get(&id).copied();
                #[cfg(feature = "compiler")]
                let module = module.or_else(|| self.standard.as_ref()?.module(id));
                module
            }
            _ => None,
        }
    }

    pub(crate) fn function(&self, index: usize) -> Rc<RustFunction> {
        #[cfg(feature = "compiler")]
        if let Some(std) = &self.standard
            && index >= std.first
        {
            return std.function(index);
        }
        self.items[index].clone()
    }
}
