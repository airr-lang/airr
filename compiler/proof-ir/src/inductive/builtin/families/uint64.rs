//! Lean's UInt64 wraps a BitVec 64, whose payload is a Fin (2 ^ 64).
//! Keep the wrappers in the kernel, including when a hash is only a parameter.
use super::*;

impl Builder {
    // Transport the equality of the payloads through the bounded constructor.
    // The target supplies its own bound. At the reflexive case, structure eta
    // and proof irrelevance identify the reconstructed word with x.
    fn word_ext(&mut self, word: ExprId, width: ExprId, size: ExprId) -> Result<()> {
        use crate::primitive::{level, term};
        let name = self.path("AirR.UInt64.eq_of_toNat_eq")?;
        let (ty, value) = self.with_terms(|m| {
            let [v0, v1, v2, v3, _, v5] = m.vars();
            let val = term!(m, "AirR.UInt64.toNat");
            let eq = term!(m, ("Eq" [1] "Nat"));
            let hyp = term!(m, (eq (val v1) (val v0)));
            let ty = term!(m, (pi [word word hyp] ("Eq" [1] word v2 v1)));
            // x, y, h, k, hk, bound
            let motive = term!(m, (fun ["Nat" (eq (val v3) v0)]
                (pi [("Nat.lt" v1 size)] ("Eq" [1] word v5
                    ("UInt64.ofBitVec" ("BitVec.ofFin" width ("Fin.mk" size v2 v0)))))));
            let base = term!(m, (fun [("Nat.lt" (val v2) size)] ("Eq.refl" [1] word v3)));
            let bound = term!(m, ("Fin.isLt" size ("BitVec.toFin" width ("UInt64.toBitVec" v1))));
            let value = term!(m, (fun [word word hyp]
                ("Eq.rec" [0 1] "Nat" (val v2) motive base (val v1) v0 bound)));
            (ty, value)
        });
        self.declare(
            name,
            vec![],
            ty,
            Kind::Theorem {
                value,
                all: vec![name],
            },
        )
    }

    // Prove 0 < 2^w by induction without evaluating the power. The step
    // uses n * 2 = (n * 1) + n. If n is a successor, so is that sum.
    fn word_size_positive(&mut self, width: ExprId) -> ExprId {
        use crate::primitive::{level, term};
        self.with_terms(|m| {
            let [v0, v1] = m.vars();
            let nat = term!(m, "Nat");
            let z = term!(m, "Nat.zero");
            let one = term!(m, ("Nat.succ" z));
            let two = term!(m, ("Nat.succ" one));
            let pos = term!(m, ("Nat.lt" z));
            let pow = term!(m, ("Nat.pow" two));
            let double = term!(m, (fun [nat] (pi [(pos v0)] (pos ("Nat.mul" v1 two)))));
            let zero = term!(m, (fun [(pos z)] v0));
            let succ = term!(m, (fun [nat (pos ("Nat.succ" v0))]
                ("Nat.zero_lt_succ" ("Nat.add" ("Nat.mul" ("Nat.succ" v1) one) v1))));
            term!(m, ("Nat.rec" [0] (fun [nat] (pos (pow v0))) ("Nat.zero_lt_succ" z)
                (fun [nat (pos (pow v0))] ("Nat.casesOn" [0] double (pow v1) zero succ v0))
                width))
        })
    }

    pub(in crate::inductive) fn uint64(
        &mut self,
        nat: ExprId,
        one: LevelId,
        convert: bool,
    ) -> Result<ExprId> {
        self.fin_family(nat, one)?;
        let sort = self.node(Expr::Sort(one));
        let two = self.nat_literal("2")?;
        let width = self.nat_literal("64")?;
        let size = self.call("Nat.pow", &[], &[two, width]);
        let params = [("w", nat, Default)];
        let bits = self.path("BitVec")?;
        if !self.declarations.contains_key(&bits) {
            let payload = |b: &mut Self, offset| {
                let w = b.var(offset);
                let bound = b.call("Nat.pow", &[], &[two, w]);
                b.call("Fin", &[], &[bound])
            };
            self.family(
                "BitVec",
                &[],
                &params,
                sort,
                Some("u"),
                ["ofFin"],
                |b, _, n| vec![("toFin", payload(b, n), Default)],
            )?;
            let result = payload(self, 1);
            self.projection("BitVec", "toFin", &[], &params, result, 0, Default)?;
        }
        let bv = self.call("BitVec", &[], &[width]);
        let word = self.path("UInt64")?;
        if !self.declarations.contains_key(&word) {
            self.family(
                "UInt64",
                &[],
                &[],
                sort,
                Some("u"),
                ["ofBitVec"],
                |_, _, _| vec![("toBitVec", bv, Default)],
            )?;
            self.projection("UInt64", "toBitVec", &[], &[], bv, 0, Default)?;
        }
        let word = self.global("UInt64", &[]);
        let x = self.var(0);
        let bits = self.call("UInt64.toBitVec", &[], &[x]);
        let fin = self.call("BitVec.toFin", &[], &[width, bits]);
        let val = self.call("Fin.val", &[], &[size, fin]);
        self.define(
            "AirR.UInt64.toNat",
            &[],
            &[("x", word, Default)],
            nat,
            val,
            Hints::Abbrev,
        )?;
        self.define(
            "AirR.UInt64.hash",
            &[],
            &[("x", word, Default)],
            word,
            x,
            Hints::Abbrev,
        )?;
        let boolean = self.global("Bool", &[]);
        let y = self.var(1);
        let left = self.call("AirR.UInt64.toNat", &[], &[y]);
        let right = self.call("AirR.UInt64.toNat", &[], &[x]);
        let test = self.call("Nat.beq", &[], &[left, right]);
        self.define(
            "AirR.UInt64.beq",
            &[],
            &[("a", word, Default), ("b", word, Default)],
            boolean,
            test,
            Hints::Abbrev,
        )?;
        self.word_ext(word, width, size)?;
        if convert {
            let rem = self.call("Nat.mod", &[], &[x, size]);
            let positive = self.word_size_positive(width);
            let bound = self.call("Nat.mod_lt", &[], &[x, size, positive]);
            let fin = self.call("Fin.mk", &[], &[size, rem, bound]);
            let bits = self.call("BitVec.ofFin", &[], &[width, fin]);
            let value = self.call("UInt64.ofBitVec", &[], &[bits]);
            self.define(
                "AirR.UInt64.ofNat",
                &[],
                &[("n", nat, Default)],
                word,
                value,
                Hints::Abbrev,
            )?;

            let motive = self.lambda("_", boolean, word);
            let mut numeral = |n| {
                let literal = self.nat_literal(n)?;
                Ok::<_, anyhow::Error>(self.call("AirR.UInt64.ofNat", &[], &[literal]))
            };
            let (f, t) = (numeral("13")?, numeral("11")?);
            let result = self.call("Bool.rec", &[one], &[motive, f, t, x]);
            self.define(
                "AirR.Bool.hash",
                &[],
                &[("b", boolean, Default)],
                word,
                result,
                Hints::Abbrev,
            )?;
        }
        Ok(word)
    }
}
