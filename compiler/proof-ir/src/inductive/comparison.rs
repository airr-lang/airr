//! Comparisons on elements induce comparisons on containers and pairs.
//! No laws about the element operations are required for these definitions.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    // The impossible branches of container comparisons reduce to false = true.
    // Specialize the checked eliminator for the two different constructors.
    pub(super) fn bool_false_ne_true(&mut self) -> Result<()> {
        let name = self.path("AirR.Bool.false_ne_true")?;
        let (ty, value) = self.with_terms(|m| {
            let f = term!(m, "Bool.false");
            let t = term!(m, "Bool.true");
            let ty = term!(m, (pi [("Eq" [1] "Bool" f t)] "False"));
            let value = term!(m, ("Bool.noConfusion" [0] "False" f t));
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

    pub(super) fn bool_and(&mut self) -> Result<()> {
        let name = self.path("Bool.and")?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let (ty, value) = self.with_terms(|m| {
            let [y, x] = m.vars();
            let ty = term!(m, (pi ["Bool" "Bool"] "Bool"));
            let value = term!(m, (fun ["Bool" "Bool"]
                ("Bool.rec" [1] (fun ["Bool"] "Bool") "Bool.false" y x)));
            (ty, value)
        });
        self.polymorphic_definition(name, &[], ty, value)
    }

    pub(super) fn product_comparison(&mut self) -> Result<()> {
        let name = self.path("AirR.Prod.beq")?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        self.bool_and()?;
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let (boolean, first, second) = self.with_terms(|m| {
            let [_, _, b, a, next] = m.vars();
            let pair = term!(m, ("Prod" [u v]));
            (
                term!(m, "Bool"),
                term!(m, (pair a b)),
                term!(m, (pair next a)),
            )
        });
        // After α, β the first comparison consumes α. After binding it,
        // β occupies the same relative position in the second signature.
        let a = self.var(1);
        let b = self.var(2);
        let test = self.pi(marker, b, boolean);
        let test = self.pi(marker, a, test);
        let ty = self.pi(marker, second, boolean);
        let ty = self.pi(marker, first, ty);
        let ty = self.pi(marker, test, ty);
        let ty = self.pi(marker, test, ty);
        let value = self.with_terms(|m| {
            let [y, x, right, left, b, a] = m.vars();
            let fst = term!(m, ("Prod.fst" [u v] a b));
            let snd = term!(m, ("Prod.snd" [u v] a b));
            term!(m, (fun [test test first second]
                ("Bool.and" (left (fst x) (fst y)) (right (snd x) (snd y)))))
        });
        self.polymorphic_definition(name, &[("α", "u"), ("β", "v")], ty, value)
    }

    pub(super) fn comparison(&mut self, name: NameId, family: &str) -> Result<()> {
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let boolean = self.with_terms(|m| term!(m, "Bool"));
        let [a, b, c] = [0, 1, 2].map(|i| self.var(i));
        let test = self.pi(marker, b, boolean);
        let test = self.pi(marker, a, test);
        let u = self.name(NameId(0), "u");
        let level = self.level(Level::Param(u));
        let first = self.container(family, level, b)?;
        let second = self.container(family, level, c)?;
        let result = self.pi(marker, second, boolean);
        let result = self.pi(marker, first, result);
        let ty = self.pi(marker, test, result);
        let value = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] = m.vars();
            let yes = term!(m, "Bool.true");
            let no = term!(m, "Bool.false");
            let bool_ty = term!(m, "Bool");
            if family == "Option" {
                let opt = term!(m, ("Option"[u]));
                // α, cmp, left, right. The outer recursor returns a function
                // of the right argument. Compare elements only for two somes.
                term!(m, (fun [test first second]
                    ("Option.rec" [(succ u) u] v3
                        (fun [(opt v3)] (pi [(opt v4)] bool_ty))
                        (fun [(opt v3)] ("Option.rec" [1 u] v4
                            (fun [(opt v4)] bool_ty) yes (fun [v4] no) v0))
                        (fun [v3 (opt v4)] ("Option.rec" [1 u] v5
                            (fun [(opt v5)] bool_ty) no (fun [v5] (v5 v2 v0)) v0))
                        v1 v0)))
            } else {
                let list = term!(m, ("List"[u]));
                // α, cmp, left, right, x, xs, ih, other, y, ys, unused.
                // ih compares xs with any list. Mismatched lengths are false.
                term!(m, (fun [test first second]
                    ("List.rec" [(succ u) u] v3
                        (fun [(list v3)] (pi [(list v4)] bool_ty))
                        (fun [(list v3)] ("List.rec" [1 u] v4
                            (fun [(list v4)] bool_ty) yes
                            (fun [v4 (list v5) bool_ty] no) v0))
                        (fun [v3 (list v4) (pi [(list v5)] bool_ty) (list v6)]
                            ("List.rec" [1 u] v7 (fun [(list v7)] bool_ty) no
                                (fun [v7 (list v8) bool_ty]
                                    ("Bool.rec" [1] (fun [bool_ty] bool_ty)
                                        no (v4 v1) (v9 v6 v2))) v0))
                        v1 v0)))
            }
        });
        self.polymorphic_definition(name, &[("α", "u")], ty, value)
    }
}
