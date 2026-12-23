//! Construct each proof environment directly from primitives and AirR source.
use super::*;
use crate::frontend::LibraryLayer;
use BinderInfo::{Default, Implicit, InstImplicit};

mod arithmetic;
mod families;
mod order;
mod primitives;
mod source;

type Slot = (&'static str, ExprId, BinderInfo);

impl Builder {
    fn label(&mut self, label: &str) -> NameId {
        match label {
            "_" => self.hygienic_binder("a"),
            "_ih" => self.hygienic_binder("a_ih"),
            _ => self.name(NameId(0), label),
        }
    }

    pub(super) fn var(&mut self, i: usize) -> ExprId {
        self.node(Expr::BVar(i as u64))
    }

    fn variables(&mut self, count: usize, offset: usize) -> Vec<ExprId> {
        (offset..offset + count)
            .rev()
            .map(|i| self.var(i))
            .collect()
    }

    fn global(&mut self, path: &str, levels: &[LevelId]) -> ExprId {
        let n = self.path(path).expect("fixed Init path");
        self.node(Expr::Const(n, levels.into()))
    }

    fn call(&mut self, path: &str, levels: &[LevelId], args: &[ExprId]) -> ExprId {
        let f = self.global(path, levels);
        self.apply(f, args)
    }

    fn telescope(&mut self, args: &[Slot], mut body: ExprId, lambda: bool) -> ExprId {
        for &(name, domain, info) in args.iter().rev() {
            let name = self.label(name);
            body = self.binder(name, domain, body, info, lambda);
        }
        body
    }

    pub(super) fn lambda(&mut self, label: &'static str, domain: ExprId, body: ExprId) -> ExprId {
        self.telescope(&[(label, domain, Default)], body, true)
    }

    fn arrow_type(&mut self, domain: ExprId, result: ExprId) -> ExprId {
        let name = self.hygienic_binder("a");
        self.pi(name, domain, result)
    }

    pub(super) fn nat_binary_type(&mut self, nat: ExprId) -> ExprId {
        self.telescope(&[("_", nat, Default), ("n", nat, Default)], nat, false)
    }

    fn definition(
        &mut self,
        name: NameId,
        levels: &[NameId],
        ty: ExprId,
        value: ExprId,
        hints: Hints,
    ) -> Result<()> {
        self.declare(
            name,
            levels.to_vec(),
            ty,
            Kind::Definition {
                value,
                hints,
                safety: Safety::Safe,
                all: vec![name],
            },
        )
    }

    fn define(
        &mut self,
        path: &str,
        levels: &[NameId],
        params: &[Slot],
        result: ExprId,
        body: ExprId,
        hints: Hints,
    ) -> Result<()> {
        let name = self.path(path)?;
        let ty = self.telescope(params, result, false);
        let value = self.telescope(params, body, true);
        self.definition(name, levels, ty, value, hints)
    }

    fn foundation(&mut self, layer: LibraryLayer) -> Result<()> {
        let nat = unary(self, "Nat", NAT_CONSTRUCTORS, [])?;
        self.equality()?;
        self.logic()?;
        self.nat_order(nat.data)?;
        let prop = self.node(Expr::Sort(LevelId(0)));
        let arg = self.var(0);
        let bottom = self.global("False", &[]);
        let not = self.arrow_type(arg, bottom);
        self.define(
            "Not",
            &[],
            &[("b", prop, Default)],
            prop,
            not,
            Hints::Regular(1),
        )?;
        let one = self.level(Level::Succ(LevelId(0)));
        if layer >= LibraryLayer::Classical {
            self.bool_family(one)?;
        }
        self.primitives(layer)?;
        if layer >= LibraryLayer::Integers {
            self.int_family(nat.data, one)?;
            self.arithmetic(layer, nat.data, one)?;
            *self = Self::from(source::arithmetic(self.take_pending(), layer)?);
        }
        Ok(())
    }
}

// These declarations are available as syntax in the shared environment.
// Their use at a source root is checked again under that project's policy.
fn expected_axioms(name: &str) -> &'static [&'static str] {
    match name {
        "AirR.Init.pick"
        | "AirR.Init.pick_spec"
        | "AirR.Init.choose_eq"
        | "Classical.choice"
        | "Classical.choose"
        | "Classical.indefiniteDescription"
        | "Classical.choose_spec" => &["Classical.choice"],
        "propext" => &["propext"],
        "Quot.sound" | "funext" => &["Quot.sound"],
        "Set.ext" => &["Quot.sound", "propext"],
        "AirR.Init.collapse" | "Classical.em" | "Classical.byContradiction" => {
            &["Classical.choice", "Quot.sound", "propext"]
        }
        _ => &[],
    }
}

impl Pending {
    /// The same Init environment used by the source frontend for order lemmas.
    pub fn order_library() -> Result<Self> {
        Self::builtins(LibraryLayer::Order)
    }

    /// Closed arithmetic up to Nat.pow, without the division library.
    pub(crate) fn natural_library() -> Result<Self> {
        Self::builtins(LibraryLayer::Naturals)
    }

    /// The complete built-in environment, without importing an external module
    /// or granting authority for any axiom. Callers must still check each root.
    pub fn builtin_library() -> Result<Self> {
        Self::builtins(LibraryLayer::IntegerOrder)
    }

    pub(super) fn builtins(layer: LibraryLayer) -> Result<Self> {
        // Cache only immutable syntax. Every request has its own budget,
        // kernel, authorization policy and mutable source declaration table.
        use std::sync::OnceLock;
        type Cache = OnceLock<Result<Builder, String>>;
        static CACHE: [Cache; LibraryLayer::Real as usize] =
            [const { OnceLock::new() }; LibraryLayer::Real as usize];
        let cached = CACHE
            .get(layer as usize)
            .context("external Real library required")?
            .get_or_init(|| {
                Self::load_layer(layer)
                    .map(Builder::from)
                    .map_err(|e| format!("{e:#}"))
            });
        Ok(cached
            .as_ref()
            .map_err(|why| anyhow::anyhow!("{why}"))?
            .clone()
            .pending())
    }

    fn load_layer(layer: LibraryLayer) -> Result<Self> {
        let mut builder = Builder::new();
        builder.foundation(layer)?;
        let mut env = builder.pending();
        env.check_foundation(layer)?;
        // Drop scratch expressions allocated by elaboration and conversion.
        let roots = env.declarations.keys().copied().collect::<Vec<_>>();
        env.retain_closure(roots);
        env.intern_terms();
        env.check_groups()?;
        Ok(env)
    }

    // Check mandatory interfaces independently of their callers.
    fn require_native(&self, layer: LibraryLayer) -> Result<()> {
        use LibraryLayer::*;
        for g in &self.groups {
            for &id in g.members() {
                ensure!(
                    self.declarations.contains_key(&id),
                    "incomplete inductive group: missing {}",
                    self.display_name(id)
                );
            }
        }
        for &(start, paths) in &[
            (
                Logic,
                "Nat Eq LE LT Nat.le Nat.lt LE.le LT.lt instLENat instLTNat True True.intro False False.elim Not And And.left And.right Or Iff Iff.mp Iff.mpr Exists Set Set.Mem Subtype Subtype.val Prod Prod.fst Prod.snd Sum Except Sigma Sigma.fst Sigma.snd Option",
            ),
            (
                Order,
                "HEq Or.elim Exists.elim Eq.symm Eq.trans Subtype.property Subtype.ext congrArg congrFun Nat.lt_trans Nat.lt_of_lt_of_le Nat.le_trans Nat.le_refl",
            ),
            (Classical, "Bool PUnit Ne DecidableEq Decidable"),
            (
                Integers,
                "Nat.add Nat.mul Nat.pred Nat.sub Nat.lt_of_succ_le Nat.succ_le_of_lt Nat.add_assoc Nat.mul_comm Nat.mul_assoc Nat.mul_add Int Int.mul Int.add PProd OfNat NatCast",
            ),
            (
                Distributivity,
                "Nat.beq Nat.ble Nat.decEq Nat.ne_of_beq_eq_false Int.ofNat.inj Int.negSucc_ne_zero",
            ),
            (
                Naturals,
                "Nat.pow Nat.pow_zero Nat.pow_succ Nat.sum_from_zero Nat.sum_from_zero_step",
            ),
            (
                Counting,
                "dite ite Nat.skipAt Nat.pos_of_ne_zero ite_eq_left ite_eq_right",
            ),
            (
                IntegerOrder,
                "Nat.div Nat.div.go Nat.modCore Nat.modCore.go Nat.mod Nat.modCore_lt Nat.mod_lt Nat.div_add_mod Nat.mod_two_eq_zero_or_one Int.pow Int.pow_succ Int.le_total Int.le_of_mul_le_mul_right WellFounded.Nat.fix",
            ),
        ] {
            if layer >= start {
                for path in paths.split_whitespace() {
                    ensure!(
                        self.find(path).is_some_and(|d| d.line == 0),
                        "missing native declaration {path}"
                    );
                }
            }
        }
        Ok(())
    }

    fn check_foundation(&self, layer: LibraryLayer) -> Result<()> {
        self.require_native(layer)?;
        self.check_groups()?;
        for d in self.declarations() {
            ensure!(
                d.line == 0,
                "unexpected imported declaration {}",
                self.display_name(d.name)
            );
            for id in d.roots().flat_map(|x| self.constants(x)) {
                ensure!(
                    self.declarations.contains_key(&id),
                    "{}: missing native dependency {}",
                    self.display_name(d.name),
                    self.display_name(id)
                );
            }
        }
        let mut kernel = self.library_with_policy(
            LibraryBudget {
                depth: LibraryBudget::MAX_DEPTH,
                ..LibraryBudget::default()
            },
            AxiomPolicy::LeanCompatible,
        );
        for d in self.declarations() {
            // Admission of a family checks all constructors and computation
            // rules. The scheduler rejects cycles outside an inductive group.
            if !matches!(d.kind, Kind::Constructor { .. } | Kind::Recursor { .. }) {
                let checked = kernel.check(d.name)?;
                let name = self.display_name(d.name);
                let actual = checked
                    .axiom_report()
                    .used
                    .context("missing axiom report")?;
                ensure!(
                    actual == expected_axioms(&name),
                    "unexpected axioms for {name}: {actual:?}"
                );
            }
        }
        Ok(())
    }
}
