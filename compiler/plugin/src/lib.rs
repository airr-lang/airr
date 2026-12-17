//! Rust hooks for declarations, checked additions and graph placement. The host
//! parses each function and independently checks every proposed edit.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

pub type Result<T> = std::result::Result<T, String>;
pub type Pass = for<'a> fn(&'a CheckedAdd) -> Option<Edit<'a>>;

/// Classify a declaration by its first token. The host consumes the marker
/// only for a predicate, and requires that function to return Prop.
pub type ItemSyntax = fn(&str) -> Result<Item>;

pub enum Item {
    Function,
    MarkedPredicate,
}

/// IDs 0..inputs are CUDA inputs. Each node creates the next ID.
/// A CUDA result is required even if its producer ran on the host.
pub struct Graph<'a> {
    pub inputs: usize,
    pub nodes: &'a [Node<'a>],
    pub output: usize,
    pub ordinal: i32,
}

pub struct Node<'a> {
    pub name: &'static str,
    pub inputs: &'a [usize],
    pub tensor_ir: bool,
}

pub struct Placement {
    pub inputs: Vec<usize>,
    pub on_gpu: bool,
}

pub struct Plan {
    /// One entry per node, in the original order.
    pub nodes: Vec<Placement>,
    /// Values needed on both devices, including the final result if needed.
    pub copies: Vec<usize>,
}

pub type Planner = fn(&Graph<'_>) -> Result<Plan>;

pub struct CheckedAdd {
    pub result: usize,
    pub lhs: usize,
    pub rhs_literal: Option<i64>,
}

pub struct Edit<'a> {
    pub origin: &'a CheckedAdd,
    pub replacement: usize,
    pub rule: Rule,
}

pub enum Rule {
    CheckedAddZero,
}

impl CheckedAdd {
    pub fn replace_with_lhs(&self, rule: Rule) -> Edit<'_> {
        Edit {
            origin: self,
            replacement: self.lhs,
            rule,
        }
    }
}

#[derive(Default)]
pub struct Registry {
    passes: BTreeMap<String, Pass>,
    syntax: BTreeMap<String, ItemSyntax>,
    planners: BTreeMap<String, Planner>,
}

impl Registry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn function_pass(&mut self, name: &str, pass: Pass) -> Result<()> {
        if name.is_empty() || name.contains('/') || self.passes.contains_key(name) {
            return Err(format!("invalid or duplicate function pass {name}"));
        }
        self.passes.insert(name.to_owned(), pass);
        Ok(())
    }

    pub fn item_syntax(&mut self, name: &str, syntax: ItemSyntax) -> Result<()> {
        if name.is_empty() || name.contains('/') || self.syntax.contains_key(name) {
            return Err(format!("invalid or duplicate item syntax {name}"));
        }
        self.syntax.insert(name.to_owned(), syntax);
        Ok(())
    }

    pub fn offload(&mut self, name: &str, plan: Planner) -> Result<()> {
        if name.is_empty() || name.contains('/') || self.planners.contains_key(name) {
            return Err(format!("invalid or duplicate planner {name}"));
        }
        self.planners.insert(name.to_owned(), plan);
        Ok(())
    }

    pub fn scope(&mut self, alias: &str, register: fn(&mut Registry) -> Result<()>) -> Result<()> {
        let mut local = Self::new();
        register(&mut local)?;
        for (name, pass) in local.passes {
            let key = format!("{alias}/{name}");
            if self.passes.contains_key(&key) {
                return Err(format!("duplicate plugin pass {key}"));
            }
            self.passes.insert(key, pass);
        }
        for (name, syntax) in local.syntax {
            let key = format!("{alias}/{name}");
            if self.syntax.contains_key(&key) {
                return Err(format!("duplicate plugin syntax {key}"));
            }
            self.syntax.insert(key, syntax);
        }
        for (name, planner) in local.planners {
            let key = format!("{alias}/{name}");
            if self.planners.contains_key(&key) {
                return Err(format!("duplicate plugin planner {key}"));
            }
            self.planners.insert(key, planner);
        }
        Ok(())
    }

    pub fn planner(&self, name: &str) -> Option<Planner> {
        self.planners.get(name).copied()
    }

    pub fn planner_names(&self) -> impl Iterator<Item = &str> {
        self.planners.keys().map(String::as_str)
    }

    pub fn syntax(&self, name: &str) -> Option<ItemSyntax> {
        self.syntax.get(name).copied()
    }

    pub fn syntax_names(&self) -> impl Iterator<Item = &str> {
        self.syntax.keys().map(String::as_str)
    }

    pub fn get(&self, name: &str) -> Option<Pass> {
        self.passes.get(name).copied()
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.passes.keys().map(String::as_str)
    }
}

pub mod prelude {
    pub use crate::{CheckedAdd, Edit, Graph, Item, Node, Placement, Plan, Registry, Result, Rule};
}
