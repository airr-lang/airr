//! Finite traces use List (Option α). Each entry consumes one input.
//! Only the end of the list terminates iteration, so a skip cannot hide
//! a later yield. These are pure proof definitions, independent of IterM.
use super::*;

impl Builder {
    pub(super) fn stream_operation(&mut self, name: NameId, op: &str) -> Result<()> {
        let marker = self.name(NameId(0), crate::frontend::ProofPath::FUNCTION);
        let one = &[("α", "u")][..];
        let two = &[("α", "u"), ("β", "v")][..];
        let (parameters, ty, value) = match op {
            "AirR.ToStream.toStream" => self.with_terms(|m| {
                let [v0, v1] = m.vars();
                let ty = term!(m, (pi [("List" [u] v0)] ("List" [u] v1)));
                let value = term!(m, (fun [("List" [u] v0)] v0));
                (one, ty, value)
            }),
            "AirR.Stream.nextOpt" => self.with_terms(|m| {
                let [v0, v1, v2, v3] = m.vars();
                let list = term!(m, ("List"[u]));
                let pair = term!(m, ("Prod" [u u]));
                let opt = term!(m, ("Option"[u]));
                let ty = term!(m, (pi [(list v0)] (opt (pair v1 (list v1)))));
                // α, head, tail, unused. Return the original tail.
                let value = term!(m, ("List.rec" [(succ u) u] v0
                    (fun [(list v0)] (opt (pair v1 (list v1))))
                    ("Option.none" [u] (pair v0 (list v0)))
                    (fun [v0 (list v1) (opt (pair v2 (list v2)))]
                        ("Option.some" [u] (pair v3 (list v3))
                            ("Prod.mk" [u u] v3 (list v3) v2 v1)))));
                (one, ty, value)
            }),
            "AirR.Iter.step" => {
                self.list_operation("AirR.Stream.nextOpt")?;
                self.with_terms(|m| {
                    let [v0, v1] = m.vars();
                    let entry = term!(m, ("Option" [u] v1));
                    let ty = term!(m, (pi [("List" [u] ("Option" [u] v0))]
                        ("Option" [u] ("Prod" [u u] entry ("List" [u] entry)))));
                    let value = term!(m, ("AirR.Stream.nextOpt" [u] ("Option" [u] v0)));
                    (one, ty, value)
                })
            }
            "AirR.Iter.select" => self.with_terms(|m| {
                let [v0, v1, v2, v3] = m.vars();
                let ty = term!(m, (pi ["Bool" v1] ("Option" [u] v2)));
                let value = term!(m, (fun ["Bool" v1]
                    ("Bool.rec" [(succ u)] (fun ["Bool"] ("Option" [u] v3))
                        ("Option.none" [u] v2) ("Option.some" [u] v2 v0) v1)));
                (one, ty, value)
            }),
            "AirR.Iter.filter" => {
                self.list_operation("AirR.Iter.select")?;
                self.list_map()?;
                let a = self.var(0);
                let boolean = self.with_terms(|m| term!(m, "Bool"));
                let pred = self.pi(marker, a, boolean);
                self.with_terms(|m| {
                    let [v0, v1, v2, v3] = m.vars();
                    let ty = term!(m, (pi [pred ("List" [u] v1)] ("List" [u] ("Option" [u] v2))));
                    let value = term!(m, (fun [pred ("List" [u] v1)]
                        ("List.map" [u u] v2 ("Option" [u] v2)
                            (fun [v2] ("AirR.Iter.select" [u] v3 (v2 v0) v0)) v0)));
                    (one, ty, value)
                })
            }
            "AirR.Iter.map" => {
                self.list_map()?;
                self.option_operation("Option.map")?;
                let a = self.var(1);
                let f = self.pi(marker, a, a);
                self.with_terms(|m| {
                    let [v0, v1, v2, v3] = m.vars();
                    let input = term!(m, ("List" [u] ("Option" [u] v2)));
                    let output = term!(m, ("List" [v] ("Option" [v] v2)));
                    let ty = term!(m, (pi [f input] output));
                    let value = term!(m, (fun [f input]
                        ("List.map" [u v] ("Option" [u] v3) ("Option" [v] v2)
                            ("Option.map" [u v] v3 v2 v1) v0)));
                    (two, ty, value)
                })
            }
            "AirR.Iter.fold" | "AirR.Iter.foldWhile" => {
                let total = op == "AirR.Iter.fold";
                if total {
                    self.list_operation("AirR.Iter.foldWhile")?;
                } else {
                    self.option_operation("Option.map")?;
                    self.option_operation("Option.getD")?;
                }
                let b = self.var(0);
                let a = self.var(2);
                let result = if total {
                    a
                } else {
                    self.with_terms(|m| term!(m, ("Option" [v] a)))
                };
                let inner = self.pi(marker, a, result);
                let f = self.pi(marker, b, inner);
                self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
                    let entry = term!(m, ("Option"[u]));
                    let list = term!(m, ("List"[u]));
                    let xs = term!(m, (list (entry v3)));
                    let ty = term!(m, (pi [f v1 xs] v3));
                    let value = if total {
                        term!(m, (fun [f v1 xs]
                            ("AirR.Iter.foldWhile" [u v] v4 v3
                                (fun [v3 v5] ("Option.some" [v] v5 (v4 v1 v0))) v1 v0)))
                    } else {
                        // α, β, callback, initial, xs, entry, tail, resume, acc [, x].
                        // A skip resumes immediately. For a yield, map calls
                        // resume only on some newAcc. None returns acc directly.
                        term!(m, (fun [f v1 xs]
                            ("List.rec" [(succ v) u] (entry v4)
                                (fun [(list (entry v4))] (pi [v4] v5))
                                (fun [v3] v0)
                                (fun [(entry v4) (list (entry v5)) (pi [v5] v6) v6]
                                    ("Option.rec" [(succ v) u] v8 (fun [(entry v8)] v8)
                                        (v1 v0)
                                        (fun [v8] ("Option.getD" [v] v8
                                            ("Option.map" [v v] v8 v8 v2 (v7 v1 v0)) v1))
                                        v3))
                                v0 v1)))
                    };
                    (two, ty, value)
                })
            }
            _ => anyhow::bail!("unknown list operation {op}"),
        };
        self.polymorphic_definition(name, parameters, ty, value)
    }
}
