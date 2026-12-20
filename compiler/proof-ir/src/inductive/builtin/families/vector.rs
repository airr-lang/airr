//! Lean's Vector has two parameters and stores an array and its size proof.
//! This is separate from the user's recursive, executable Vector enum.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    pub(in crate::inductive) fn sized_vector(&mut self, nat: ExprId, one: LevelId) -> Result<()> {
        self.index_operation("AirR.Array.size")?;
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let params = [("α", ty, Default), ("n", nat, Default)];
        let bound = |b: &mut Self, a, n, xs| {
            let size = b.call("AirR.Array.size", &[level], &[a, xs]);
            b.call("Eq", &[one], &[nat, size, n])
        };
        self.family(
            "Vector",
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                let a = b.var(extra + 1);
                let array = b.call("Array", &[level], &[a]);
                let (a, n, xs) = (b.var(extra + 2), b.var(extra + 1), b.var(0));
                vec![
                    ("toArray", array, Default),
                    ("size_toArray", bound(b, a, n, xs), Default),
                ]
            },
        )?;
        let (a, n, data) = (self.var(2), self.var(1), self.var(0));
        let array = self.call("Array", &[level], &[a]);
        self.projection("Vector", "toArray", &[u], &params, array, 0, Default)?;
        let xs = self.call("Vector.toArray", &[level], &[a, n, data]);
        let proof = bound(self, a, n, xs);
        self.projection("Vector", "size_toArray", &[u], &params, proof, 1, Default)
    }

    pub(in crate::inductive) fn vector_operation(&mut self, path: &str) -> Result<()> {
        let name = self.path(path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let nat = self.global("Nat", &[]);
        let mut params = vec![("α", ty, Implicit)];
        let (v0, v1, v2, v3, v4) = (
            self.var(0),
            self.var(1),
            self.var(2),
            self.var(3),
            self.var(4),
        );
        if matches!(path, "AirR.Array.toVector" | "AirR.Vector.pack") {
            let array = self.call("Array", &[level], &[v0]);
            params.push(("xs", array, Default));
            // α, xs. Use the actual size as the index and reflexivity as evidence.
            let (result, value) = self.with_terms(|m| {
                let [xs, alpha] = m.vars();
                let len = term!(m, ("AirR.Array.size" [u] alpha xs));
                let family = term!(m, ("Vector" [u] alpha));
                let value = term!(m, ("Vector.mk" [u] alpha len xs ("Eq.refl" [1] "Nat" len)));
                if path == "AirR.Array.toVector" {
                    (term!(m, (family len)), value)
                } else {
                    (
                        term!(m, ("Sigma" [0 u] "Nat" family)),
                        term!(m, ("Sigma.mk" [0 u] "Nat" family len value)),
                    )
                }
            });
            return self.define(path, &[u], &params, result, value, Hints::Abbrev);
        }

        params.push(("n", nat, Implicit));
        let vector = self.call("Vector", &[level], &[v1, v0]);
        let (result, value) = match path {
            "AirR.Vector.size" => {
                params.push(("xs", vector, Default));
                (nat, v1)
            }
            "AirR.Vector.get" => {
                self.index_operation("AirR.Array.getElem")?;
                let fin = self.call("Fin", &[], &[v1]);
                params.extend([("xs", vector, Default), ("i", fin, Default)]);
                // α, n, xs, i. Transport i.isLt along xs.size_toArray.symm.
                let value = self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4] = m.vars();
                    let data = term!(m, ("Vector.toArray" [u] v3 v2 v1));
                    let size = term!(m, ("AirR.Array.size" [u] v3 data));
                    let eq = term!(m, ("Eq.symm" [1] "Nat" size v2 ("Vector.size_toArray" [u] v3 v2 v1)));
                    let motive = term!(m, (fun ["Nat" ("Eq" [1] "Nat" v3 v0)]
                        ("LT.lt" [0] "Nat" "instLTNat" ("Fin.val" v4 v2) v1)));
                    let bound = term!(m, ("Eq.rec" [0 1] "Nat" v2 motive ("Fin.isLt" v2 v0) size eq));
                    term!(m, ("AirR.Array.getElem" [u] v3 data ("Fin.val" v2 v0) bound))
                });
                (v3, value)
            }
            "AirR.Vector.getElem" => {
                self.vector_operation("AirR.Vector.get")?;
                let lt = self.order_relation(nat, true)?;
                let proof = self.apply(lt, &[v0, v2]);
                params.extend([
                    ("xs", vector, Default),
                    ("i", nat, Default),
                    ("h", proof, Default),
                ]);
                let fin = self.call("Fin.mk", &[], &[v3, v1, v0]);
                (
                    v4,
                    self.call("AirR.Vector.get", &[level], &[v4, v3, v2, fin]),
                )
            }
            "AirR.Vector.getElemOpt" => {
                self.index_operation("AirR.Array.getElemOpt")?;
                params.extend([("xs", vector, Default), ("i", nat, Default)]);
                let data = self.call("Vector.toArray", &[level], &[v3, v2, v1]);
                let result = self.call("Option", &[level], &[v3]);
                (
                    result,
                    self.call("AirR.Array.getElemOpt", &[level], &[v3, data, v0]),
                )
            }
            "AirR.Vector.cast" => {
                params.push(("m", nat, Implicit));
                let equality = self.with_terms(|m| term!(m, ("Eq" [1] "Nat" v1 v0)));
                let source = self.call("Vector", &[level], &[v3, v2]);
                params.extend([("h", equality, Default), ("xs", source, Default)]);
                // α, n, m, h, xs. Transport only the size proof. The
                // underlying array stays definitionally equal even for open h.
                let result = self.call("Vector", &[level], &[v4, v2]);
                let value = self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
                    let data = term!(m, ("Vector.toArray" [u] v4 v3 v0));
                    let size = term!(m, ("AirR.Array.size" [u] v6 ("Vector.toArray" [u] v6 v5 v2)));
                    let motive = term!(m, (fun ["Nat" ("Eq" [1] "Nat" v4 v0)] ("Eq" [1] "Nat" size v1)));
                    let proof = term!(m, ("Eq.rec" [0 1] "Nat" v3 motive ("Vector.size_toArray" [u] v4 v3 v0) v2 v1));
                    term!(m, ("Vector.mk" [u] v4 v2 data proof))
                });
                (result, value)
            }
            "AirR.Vector.filter" => {
                self.index_operation("AirR.Array.filter")?;
                self.vector_operation("AirR.Vector.pack")?;
                let marker = self.label(ProofPath::FUNCTION);
                let boolean = self.global("Bool", &[]);
                let pred = self.pi(marker, v1, boolean);
                let data = self.call("Vector", &[level], &[v2, v1]);
                params.extend([("p", pred, Default), ("xs", data, Default)]);
                let family = self.call("Vector", &[level], &[v3]);
                let result = self.call("Sigma", &[LevelId(0), level], &[nat, family]);
                let array = self.call("Vector.toArray", &[level], &[v3, v2, v0]);
                let filtered = self.call("AirR.Array.filter", &[level], &[v3, v1, array]);
                (
                    result,
                    self.call("AirR.Vector.pack", &[level], &[v3, filtered]),
                )
            }
            _ => anyhow::bail!("unknown vector operation {path}"),
        };
        self.define(path, &[u], &params, result, value, Hints::Abbrev)
    }
}
