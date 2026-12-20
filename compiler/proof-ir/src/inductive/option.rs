//! Option operations are definitions over the checked recursor. The kernel
//! computes both branches, including for different input and output levels.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    pub(super) fn option_operation(&mut self, path: &str) -> Result<()> {
        let name = self.path(path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        if path == "AirR.Option.beq" {
            return self.comparison(name, "Option");
        }
        if path == "Option.getD" {
            let (ty, value) = self.with_terms(|m| {
                let [v0, v1, v2, v3] = m.vars();
                let opt = term!(m, ("Option"[u]));
                let ty = term!(m, (pi [(opt v0) v1] v2));
                // α, opt, default. The some branch is the identity.
                let value = term!(m, (fun [(opt v0) v1]
                    ("Option.rec" [(succ u) u] v2 (fun [(opt v2)] v3)
                        v0 (fun [v2] v0) v1)));
                (ty, value)
            });
            return self.polymorphic_definition(name, &[("α", "u")], ty, value);
        }
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let (ty, value) = match path {
            "Option.elim" => {
                let a = self.var(3);
                let f = self.pi(marker, a, a);
                let (ty, value) = self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4] = m.vars();
                    let input = term!(m, ("Option"[u]));
                    let ty = term!(m, (pi [(input v1) v1 f] v3));
                    // α, β, opt, default, f. The motive is constantly β.
                    let value = term!(m, (fun [(input v1) v1 f]
                        ("Option.rec" [v u] v4 (fun [(input v4)] v4) v1 v0 v2)));
                    (ty, value)
                });
                // Unlike map and bind, elim may return any Sort v.
                return self.definition_with_sorts(
                    name,
                    &[("α", "u"), ("β", "v")],
                    ParameterSort::Mixed { types: vec![0] },
                    ty,
                    value,
                );
            }
            "Option.map" => {
                let a = self.var(1);
                let f = self.pi(marker, a, a);
                self.with_terms(|m| {
                    let [v0, _, v2, v3] = m.vars();
                    let input = term!(m, ("Option"[u]));
                    let output = term!(m, ("Option"[v]));
                    let ty = term!(m, (pi [f (input v2)] (output v2)));
                    // α, β, f, opt. Return some (f x) on the some branch.
                    let value = term!(m, (fun [f (input v2)]
                        ("Option.rec" [(succ v) u] v3 (fun [(input v3)] (output v3))
                            ("Option.none" [v] v2)
                            (fun [v3] ("Option.some" [v] v3 (v2 v0))) v0)));
                    (ty, value)
                })
            }
            "Option.bind" => {
                let a = self.var(2);
                let output = self.with_terms(|m| term!(m, ("Option" [v] a)));
                let f = self.pi(marker, a, output);
                self.with_terms(|m| {
                    let [v0, v1, v2, v3] = m.vars();
                    let input = term!(m, ("Option"[u]));
                    let output = term!(m, ("Option"[v]));
                    let ty = term!(m, (pi [(input v1) f] (output v2)));
                    // α, β, opt, f. The some branch is f itself.
                    let value = term!(m, (fun [(input v1) f]
                        ("Option.rec" [(succ v) u] v3 (fun [(input v3)] (output v3))
                            ("Option.none" [v] v2) v0 v1)));
                    (ty, value)
                })
            }
            _ => anyhow::bail!("unknown Option operation {path}"),
        };
        self.polymorphic_definition(name, &[("α", "u"), ("β", "v")], ty, value)
    }
}
