//! Operations on two-branch families. The checked recursors compute both
//! alternatives, even when each input and output has a different universe.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    pub(super) fn branch_operation(&mut self, path: &str) -> Result<()> {
        let name = self.path(path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let parameters = [("α", "u"), ("β", "v"), ("γ", "w"), ("δ", "z")];
        let (arity, ty, value) = match path {
            "AirR.Sum.isLeft" | "AirR.Except.toBool" | "AirR.Except.toOption" => {
                let (family, rec) = if path == "AirR.Sum.isLeft" {
                    ("Sum", "Sum.rec")
                } else {
                    ("Except", "Except.rec")
                };
                self.with_terms(|m| {
                    let [v0, v1, v2] = m.vars();
                    let input = term!(m, (family [u v]));
                    // α, β, value. Only a successful result becomes some.
                    let (result, body) = if path == "AirR.Except.toOption" {
                        let opt = term!(m, ("Option"[v]));
                        (
                            term!(m, (opt v1)),
                            term!(m, (rec [(succ v) u v] v2 v1 (fun [(input v2 v1)] (opt v2))
                            (fun [v2] ("Option.none" [v] v2))
                            (fun [v1] ("Option.some" [v] v2 v0)) v0)),
                        )
                    } else {
                        let (left, right) = if family == "Sum" {
                            ("Bool.true", "Bool.false")
                        } else {
                            ("Bool.false", "Bool.true")
                        };
                        (
                            term!(m, "Bool"),
                            term!(m, (rec [1 u v] v2 v1 (fun [(input v2 v1)] "Bool")
                            (fun [v2] (left [])) (fun [v1] (right [])) v0)),
                        )
                    };
                    (
                        2,
                        term!(m, (pi [(input v1 v0)] result)),
                        term!(m, (fun [(input v1 v0)] body)),
                    )
                })
            }
            "AirR.Sum.elim" => {
                let a = self.var(2);
                let out = self.var(1);
                let left = self.pi(marker, a, out);
                let right = self.pi(marker, a, a);
                self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4, v5] = m.vars();
                    let sum = term!(m, ("Sum" [u v]));
                    // α, β, γ, left, right, value.
                    let ty = term!(m, (pi [left right (sum v4 v3)] v3));
                    let value = term!(m, (fun [left right (sum v4 v3)]
                        ("Sum.rec" [(succ w) u v] v5 v4 (fun [(sum v5 v4)] v4) v2 v1 v0)));
                    (3, ty, value)
                })
            }
            "AirR.Sum.map" => {
                let a = self.var(3);
                let out = self.var(2);
                let map = self.pi(marker, a, out);
                self.with_terms(|m| {
                    let [v0, _, v2, v3, v4, v5, v6] = m.vars();
                    let input = term!(m, ("Sum" [u v]));
                    let output = term!(m, ("Sum" [w z]));
                    // α, β, γ, δ, f, g, value.
                    let ty = term!(m, (pi [map map (input v5 v4)] (output v4 v3)));
                    let value = term!(m, (fun [map map (input v5 v4)]
                        ("Sum.rec" [(succ (Max w z)) u v] v6 v5
                            (fun [(input v6 v5)] (output v5 v4))
                            (fun [v6] ("Sum.inl" [w z] v5 v4 (v3 v0)))
                            (fun [v5] ("Sum.inr" [w z] v5 v4 (v2 v0))) v0)));
                    (4, ty, value)
                })
            }
            "AirR.Except.map" | "AirR.Except.mapError" => {
                let error = path == "AirR.Except.mapError";
                let from = self.var(if error { 2 } else { 1 });
                let to = self.var(1);
                let f = self.pi(marker, from, to);
                self.with_terms(|m| {
                    let [v0, _, v2, v3, v4, v5] = m.vars();
                    let input = term!(m, ("Except" [u v]));
                    // α, β, γ, f, value. Map just one side.
                    let (result, body) = if error {
                        let output = term!(m, ("Except" [w v]));
                        (
                            term!(m, (output v2 v3)),
                            term!(m, ("Except.rec" [(succ (Max w v)) u v] v4 v3
                            (fun [(input v4 v3)] (output v3 v4))
                            (fun [v4] ("Except.error" [w v] v3 v4 (v2 v0)))
                            (fun [v3] ("Except.ok" [w v] v3 v4 v0)) v0)),
                        )
                    } else {
                        let output = term!(m, ("Except" [u w]));
                        (
                            term!(m, (output v4 v2)),
                            term!(m, ("Except.rec" [(succ (Max u w)) u v] v4 v3
                            (fun [(input v4 v3)] (output v5 v3))
                            (fun [v4] ("Except.error" [u w] v5 v3 v0))
                            (fun [v3] ("Except.ok" [u w] v5 v3 (v2 v0))) v0)),
                        )
                    };
                    (
                        3,
                        term!(m, (pi [f (input v3 v2)] result)),
                        term!(m, (fun [f (input v3 v2)] body)),
                    )
                })
            }
            "AirR.Except.bind" => {
                let a = self.var(2);
                let result = self.with_terms(|m| {
                    let [_, _, v2, _, v4] = m.vars();
                    term!(m, ("Except" [u w] v4 v2))
                });
                let f = self.pi(marker, a, result);
                self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4, v5] = m.vars();
                    let input = term!(m, ("Except" [u v]));
                    let output = term!(m, ("Except" [u w]));
                    // α, β, γ, value, f. An error never runs f.
                    let ty = term!(m, (pi [(input v2 v1) f] (output v4 v2)));
                    let value = term!(m, (fun [(input v2 v1) f]
                        ("Except.rec" [(succ (Max u w)) u v] v4 v3
                            (fun [(input v4 v3)] (output v5 v3))
                            (fun [v4] ("Except.error" [u w] v5 v3 v0)) v0 v1)));
                    (3, ty, value)
                })
            }
            _ => anyhow::bail!("unknown branch operation {path}"),
        };
        self.polymorphic_definition(name, &parameters[..arity], ty, value)
    }
}
