//! These proof definitions compute via the checked List, Nat and Bool recursors.
use super::*;

const ONE_TYPE: &[(&str, &str)] = &[("α", "u")];
const TWO_TYPES: &[(&str, &str)] = &[("α", "u"), ("β", "v")];

impl Builder {
    pub(in crate::inductive) fn list_operation(&mut self, op: &str) -> Result<()> {
        let name = self.path(op)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let marker = self.name(NameId(0), crate::frontend::ProofPath::FUNCTION);
        let (parameters, ty, value) = match op {
            "AirR.List.beq" => return self.comparison(name, "List"),
            "AirR.List.tail" => self.with_terms(|m| {
                let [v0, v1, v2] = m.vars();
                let list = term!(m, ("List"[u]));
                let ty = term!(m, (pi [(list v0)] (list v1)));
                let value = term!(m, ("List.rec" [(succ u) u] v0 (fun [(list v0)] (list v1))
                    ("List.nil" [u] v0) (fun [v0 (list v1) (list v2)] v1)));
                (ONE_TYPE, ty, value)
            }),
            "AirR.List.reverse" => {
                self.list_append()?;
                self.with_terms(|m| {
                    let [v0,v1,v2,v3,v4] = m.vars();
                    let list = term!(m, ("List"[u]));
                    let ty = term!(m, (pi [(list v0)] (list v1)));
                    // α, xs, x, tail, reversedTail.
                    let value = term!(m, (fun [(list v0)]
                        ("List.rec" [(succ u) u] v1 (fun [(list v1)] (list v2))
                            ("List.nil" [u] v1)
                            (fun [v1 (list v2) (list v3)]
                                ("List.append" [u] v4 v0 ("List.cons" [u] v4 v2 ("List.nil" [u] v4)))) v0)));
                    (ONE_TYPE,ty,value)
                })
            }
            "AirR.List.sum" => self.with_terms(|m| {
                let [v0, _, v2] = m.vars();
                let xs = term!(m, ("List" [0] "Nat"));
                let zero = m.node(Expr::Nat("0".into()));
                let ty = term!(m, (pi [xs] "Nat"));
                let value = term!(m, (fun [xs]
                    ("List.rec" [1 0] "Nat" (fun [xs] "Nat") zero
                        (fun ["Nat" xs "Nat"] ("Nat.add" v2 v0)) v0)));
                (&[][..], ty, value)
            }),
            "AirR.List.take" | "AirR.List.drop" => self.with_terms(|m| {
                let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
                let list = term!(m, ("List"[u]));
                let ty = term!(m, (pi ["Nat" (list v1)] (list v2)));
                // Fold to Nat → List α, so the tail can consume one fewer
                // element. At n = 0 take returns [] and drop keeps x :: tail.
                // α, n, xs, x, tail, ih, k [, pred, unused].
                let (base, step) = if op == "AirR.List.take" {
                    (
                        term!(m, ("List.nil" [u] v6)),
                        term!(m, ("List.cons" [u] v8 v5 (v3 v1))),
                    )
                } else {
                    (term!(m, ("List.cons" [u] v6 v3 v2)), term!(m, (v3 v1)))
                };
                let value = term!(m, (fun ["Nat" (list v1)]
                    ("List.rec" [(succ u) u] v2
                        (fun [(list v2)] (pi ["Nat"] (list v4)))
                        (fun ["Nat"] ("List.nil" [u] v3))
                        (fun [v2 (list v3) (pi ["Nat"] (list v5)) "Nat"]
                            ("Nat.rec" [(succ u)] (fun ["Nat"] (list v7)) base
                                (fun ["Nat" (list v7)] step) v0))
                        v0 v1)));
                (ONE_TYPE, ty, value)
            }),
            "AirR.List.foldl" => {
                // α, β. The step consumes an accumulator and a list element.
                let b = self.var(0);
                let a = self.var(2);
                let inner = self.pi(marker, a, a);
                let f = self.pi(marker, b, inner);
                self.with_terms(|m| {
                    let [v0, v1, _, v3, v4, v5, v6] = m.vars();
                    let list = term!(m, ("List"[u]));
                    let ty = term!(m, (pi [f v1 (list v3)] v3));
                    // α, β, f, init, xs, x, tail, ih, acc.
                    let value = term!(m, (fun [f v1 (list v3)]
                        ("List.rec" [(succ v) u] v4
                            (fun [(list v4)] (pi [v4] v5))
                            (fun [v3] v0)
                            (fun [v4 (list v5) (pi [v5] v6) v6] (v1 (v6 v0 v3)))
                            v0 v1)));
                    (TWO_TYPES, ty, value)
                })
            }
            "AirR.List.keepIf" => self.with_terms(|m| {
                let [v0, v1, v2, v3, v4] = m.vars();
                let list = term!(m, ("List"[u]));
                let ty = term!(m, (pi ["Bool" v1 (list v2)] (list v3)));
                let value = term!(m, (fun ["Bool" v1 (list v2)]
                    ("Bool.rec" [(succ u)] (fun ["Bool"] (list v4)) v0
                        ("List.cons" [u] v3 v1 v0) v2)));
                (ONE_TYPE, ty, value)
            }),
            "AirR.List.filter" => {
                self.list_operation("AirR.List.keepIf")?;
                let a = self.var(0);
                let b = self.path("Bool")?;
                let b = self.node(Expr::Const(b, Box::new([])));
                let p = self.pi(marker, a, b);
                self.with_terms(|m| {
                    let [v0, v1, v2, v3, v4, v5] = m.vars();
                    let list = term!(m, ("List"[u]));
                    let ty = term!(m, (pi [p (list v1)] (list v2)));
                    // α, p, xs, x, tail, filteredTail.
                    let value = term!(m, (fun [p (list v1)]
                        ("List.rec" [(succ u) u] v2 (fun [(list v2)] (list v3))
                            ("List.nil" [u] v2) (fun [v2 (list v3) (list v4)]
                                ("AirR.List.keepIf" [u] v5 (v4 v2) v2 v0)) v0)));
                    (ONE_TYPE, ty, value)
                })
            }
            "AirR.List.zip" => self.with_terms(|m| {
                let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] = m.vars();
                let left = term!(m, ("List"[u]));
                let right = term!(m, ("List"[v]));
                let pairs = term!(m, ("List"[(Max u v)]));
                let pair = term!(m, ("Prod"[u v]));
                let ty = term!(m, (pi [(left v1) (right v1)] (pairs (pair v3 v2))));
                // α, β, xs, ys, x, tail, ih, zs, y, rest, unused.
                // The inner recursor only distinguishes [] from y :: rest.
                let value = term!(m, (fun [(left v1) (right v1)]
                    ("List.rec" [(succ (Max u v)) u] v3
                        (fun [(left v3)] (pi [(right v3)] (pairs (pair v5 v4))))
                        (fun [(right v2)] ("List.nil" [(Max u v)] (pair v4 v3)))
                        (fun [v3 (left v4) (pi [(right v4)] (pairs (pair v6 v5))) (right v5)]
                            ("List.rec" [(succ (Max u v)) v] v6
                                (fun [(right v6)] (pairs (pair v8 v7)))
                                ("List.nil" [(Max u v)] (pair v7 v6))
                                (fun [v6 (right v7) (pairs (pair v9 v8))]
                                    ("List.cons" [(Max u v)] (pair v10 v9)
                                        ("Prod.mk" [u v] v10 v9 v6 v2) (v4 v1))) v0))
                        v1 v0)));
                (TWO_TYPES, ty, value)
            }),
            _ => return self.stream_operation(name, op),
        };
        self.polymorphic_definition(name, parameters, ty, value)
    }

    pub(in crate::inductive) fn bool_dichotomy(&mut self) -> Result<()> {
        let name = self.path("AirR.Bool.dichotomy")?;
        let (ty, value) = self.with_terms(|m| {
            let [v0] = m.vars();
            let eq = term!(m, ("Eq" [1] "Bool"));
            let t = term!(m, "Bool.true");
            let f = term!(m, "Bool.false");
            let cases = term!(m, ("Or" (eq v0 f) (eq v0 t)));
            let ty = term!(m, (pi ["Bool"] cases));
            let value = term!(m, (fun ["Bool"]
                ("Bool.rec" [0] (fun ["Bool"] cases)
                    ("Or.inl" (eq f f) (eq f t) ("Eq.refl" [1] "Bool" f))
                    ("Or.inr" (eq t f) (eq t t) ("Eq.refl" [1] "Bool" t)) v0)));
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
}
