//! Nat indexing. The optional lookup never requires a bound. The total
//! lookup eliminates the empty case using the proof for this very list.
use super::*;

impl Builder {
    // Keep xs and i as named dependent binders. Refinement substitutes
    // the actual container and index in the last argument's proposition.
    fn indexed_type(&mut self, family: &str, size: &str) -> ExprId {
        let (xs, nat, bound, element) = self.with_terms(|m| {
            let [v0, v1, v2, v3] = m.vars();
            let xs = term!(m, (family [u] v0));
            let bound = term!(m, ("LT.lt" [0] "Nat" "instLTNat" v0 (size [u] v2 v1)));
            (xs, term!(m, "Nat"), bound, v3)
        });
        let i = self.name(NameId(0), "i");
        let data = self.name(NameId(0), "xs");
        let result = self.pi(NameId(0), bound, element);
        let at = self.pi(i, nat, result);
        self.pi(data, xs, at)
    }

    pub(in crate::inductive) fn index_operation(&mut self, op: &str) -> Result<()> {
        let name = self.path(op)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let (ty, value) = match op {
            "AirR.List.getElemOpt" => self.with_terms(|m| {
                let [v0, v1, v2, v3, v4, v5] = m.vars();
                let list = term!(m, ("List"[u]));
                let opt = term!(m, ("Option"[u]));
                let ty = term!(m, (pi [(list v0) "Nat"] (opt v2)));
                // Fold to Nat → Option α. At a successor, ask the tail
                // for the predecessor, ignoring the inner Nat hypothesis.
                let value = term!(m, ("List.rec" [(succ u) u] v0
                    (fun [(list v0)] (pi ["Nat"] (opt v2)))
                    (fun ["Nat"] ("Option.none" [u] v1))
                    (fun [v0 (list v1) (pi ["Nat"] (opt v3)) "Nat"]
                        ("Nat.rec" [(succ u)] (fun ["Nat"] (opt v5))
                            ("Option.some" [u] v4 v3)
                            (fun ["Nat" (opt v5)] (v3 v1)) v0))));
                (ty, value)
            }),
            "AirR.List.getElem" => {
                self.list_length()?;
                let ty = self.indexed_type("List", "List.length");
                self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4, v5, v6, v7] = m.vars();
                    let list = term!(m, ("List"[u]));
                    let len = term!(m, ("List.length"[u]));
                    let lt = term!(m, ("LT.lt" [0] "Nat" "instLTNat"));
                    let zero = term!(m, "Nat.zero");
                    let succ = term!(m, "Nat.succ");
                    // α, x, tail, ih, i [, k, unused, h]. The proof at i=k+1
                    // gives k < tail.length by cancelling one successor.
                    let step = term!(m, (fun [v0 (list v1) (pi ["Nat" (lt v0 (len v3 v1))] v4) "Nat"]
                        ("Nat.rec" [(succ u)]
                            (fun ["Nat"] (pi [(lt v0 (succ (len v5 v3)))] v6))
                            (fun [(lt zero (succ (len v4 v2)))] v4)
                            (fun ["Nat" (pi [(lt v0 (succ (len v5 v3)))] v6)
                                (lt (succ v1) (succ (len v6 v4)))]
                                (v4 v2 ("Nat.le_of_succ_le_succ" (succ v2) (len v7 v5) v0)))
                            v0)));
                    let value = term!(m, ("List.rec" [(succ u) u] v0
                        (fun [(list v0)] (pi ["Nat" (lt v0 (len v2 v1))] v3))
                        (fun ["Nat" (lt v0 zero)] ("False.elim" [(succ u)] v2 ("Nat.not_lt_zero" v1 v0)))
                        step));
                    (ty, value)
                })
            }
            "AirR.List.set" => self.with_terms(|m| {
                let [v0, v1, v2, v3, v4, v5, v6, v7] = m.vars();
                let list = term!(m, ("List"[u]));
                let cons = term!(m, ("List.cons"[u]));
                let ty = term!(m, (pi [(list v0) "Nat" v2] (list v3)));
                // α, x, tail, ih, i [, k, unused, y]. Keep the head when
                // descending to a successor index, or replace it at zero.
                let value = term!(m, ("List.rec" [(succ u) u] v0
                    (fun [(list v0)] (pi ["Nat" v2] (list v3)))
                    (fun ["Nat" v1] ("List.nil" [u] v2))
                    (fun [v0 (list v1) (pi ["Nat" v3] (list v4)) "Nat"]
                        ("Nat.rec" [(succ u)] (fun ["Nat"] (pi [v5] (list v6)))
                            (fun [v4] (cons v5 v0 v3))
                            (fun ["Nat" (pi [v5] (list v6)) v6] (cons v7 v6 (v4 v2 v0))) v0))));
                (ty, value)
            }),
            "AirR.Array.size" => {
                self.list_length()?;
                self.with_terms(|m| {
                    let [v0, v1] = m.vars();
                    let ty = term!(m, (pi [("Array" [u] v0)] "Nat"));
                    let value = term!(m, (fun [("Array" [u] v0)]
                        ("List.length" [u] v1 ("Array.toList" [u] v1 v0))));
                    (ty, value)
                })
            }
            "AirR.Array.getElemOpt" => {
                self.index_operation("AirR.List.getElemOpt")?;
                self.with_terms(|m| {
                    let [v0, v1, v2] = m.vars();
                    let ty = term!(m, (pi [("Array" [u] v0) "Nat"] ("Option" [u] v2)));
                    let value = term!(m, (fun [("Array" [u] v0)]
                        ("AirR.List.getElemOpt" [u] v1 ("Array.toList" [u] v1 v0))));
                    (ty, value)
                })
            }
            "AirR.Array.getElem" => {
                self.index_operation("AirR.Array.size")?;
                self.index_operation("AirR.List.getElem")?;
                let ty = self.indexed_type("Array", "AirR.Array.size");
                self.with_terms(|m| {
                    let [v0, v1] = m.vars();
                    let value = term!(m, (fun [("Array" [u] v0)]
                        ("AirR.List.getElem" [u] v1 ("Array.toList" [u] v1 v0))));
                    (ty, value)
                })
            }
            "AirR.Array.set" => {
                self.index_operation("AirR.Array.size")?;
                self.index_operation("AirR.List.set")?;
                let (xs, nat, elem, result, value) = self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4] = m.vars();
                    let array = term!(m, ("Array"[u]));
                    let xs = term!(m, (array v0));
                    // α, xs, i, x, h. Retain the bound in the public type.
                    let bound = term!(m, ("LT.lt" [0] "Nat" "instLTNat" v1 ("AirR.Array.size" [u] v3 v2)));
                    let result = term!(m, (pi [bound] (array v4)));
                    let value = term!(m, (fun [xs "Nat" v2 bound]
                        ("Array.mk" [u] v4 ("AirR.List.set" [u] v4 ("Array.toList" [u] v4 v3) v2 v1))));
                    (xs, term!(m, "Nat"), v2, result, value)
                });
                let [a, i, x] = ["xs", "i", "x"].map(|s| self.name(NameId(0), s));
                let result = self.pi(x, elem, result);
                let result = self.pi(i, nat, result);
                (self.pi(a, xs, result), value)
            }
            "AirR.Array.filter" => {
                self.list_operation("AirR.List.filter")?;
                let marker = self.name(NameId(0), ProofPath::FUNCTION);
                let a = self.var(0);
                let boolean = self.with_terms(|m| term!(m, "Bool"));
                let pred = self.pi(marker, a, boolean);
                self.with_terms(|m| {
                    let [v0, v1, v2] = m.vars();
                    let array = term!(m, ("Array"[u]));
                    let ty = term!(m, (pi [pred (array v1)] (array v2)));
                    let value = term!(m, (fun [pred (array v1)]
                        ("Array.mk" [u] v2 ("AirR.List.filter" [u] v2 v1 ("Array.toList" [u] v2 v0)))));
                    (ty, value)
                })
            }
            "AirR.Array.extract" => {
                self.list_operation("AirR.List.take")?;
                self.list_operation("AirR.List.drop")?;
                self.with_terms(|m| {
                    let [v0, v1, v2, v3] = m.vars();
                    let array = term!(m, ("Array"[u]));
                    let ty = term!(m, (pi [(array v0) "Nat" "Nat"] (array v3)));
                    // α, xs, start, stop. Clipping the prefix first also
                    // handles reversed intervals and starts past the end.
                    let value = term!(m, (fun [(array v0) "Nat" "Nat"]
                        ("Array.mk" [u] v3 ("AirR.List.drop" [u] v3 v1
                            ("AirR.List.take" [u] v3 v0 ("Array.toList" [u] v3 v2))))));
                    (ty, value)
                })
            }
            "AirR.Array.push" => {
                self.list_append()?;
                self.with_terms(|m| {
                    let [v0, v1, v2] = m.vars();
                    let ty = term!(m, (pi [("Array" [u] v0) v1] ("Array" [u] v2)));
                    let value = term!(m, (fun [("Array" [u] v0) v1]
                        ("Array.mk" [u] v2 ("List.append" [u] v2 ("Array.toList" [u] v2 v1)
                            ("List.cons" [u] v2 v0 ("List.nil" [u] v2))))));
                    (ty, value)
                })
            }
            _ => anyhow::bail!("unknown indexing operation {op}"),
        };
        self.polymorphic_definition(name, &[("α", "u")], ty, value)
    }
}
