//! A List.Cursor is indexed by the original list. Its third field is a
//! checked equality, including for cursors produced by at and tail.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    pub(in crate::inductive) fn cursor_family(&mut self) -> Result<()> {
        self.list_append()?;
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let a = self.var(0);
        let list = self.call("List", &[level], &[a]);
        let params = [("α", ty, Implicit), ("l", list, Default)];
        let property = |b: &mut Self, a, l, p, s| {
            let list = b.call("List", &[level], &[a]);
            let joined = b.call("List.append", &[level], &[a, p, s]);
            b.call("Eq", &[sort], &[list, joined, l])
        };
        self.family(
            "List.Cursor",
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                let a = b.var(extra + 1);
                let p = b.call("List", &[level], &[a]);
                let a = b.var(extra + 2);
                let s = b.call("List", &[level], &[a]);
                let (a, l, left, right) = (b.var(extra + 3), b.var(extra + 2), b.var(1), b.var(0));
                vec![
                    ("prefix", p, Default),
                    ("suffix", s, Default),
                    ("property", property(b, a, l, left, right), Default),
                ]
            },
        )?;
        let args = [self.var(2), self.var(1), self.var(0)];
        let list = self.call("List", &[level], &args[..1]);
        self.projection("List.Cursor", "prefix", &[u], &params, list, 0, Default)?;
        self.projection("List.Cursor", "suffix", &[u], &params, list, 1, Default)?;
        let p = self.call("List.Cursor.prefix", &[level], &args);
        let s = self.call("List.Cursor.suffix", &[level], &args);
        let proof = property(self, args[0], args[1], p, s);
        self.projection("List.Cursor", "property", &[u], &params, proof, 2, Default)
    }

    pub(in crate::inductive) fn cursor_operation(&mut self, path: &str) -> Result<()> {
        let name = self.path(path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let nat = self.global("Nat", &[]);
        let (v0, v1, v2, v3) = (self.var(0), self.var(1), self.var(2), self.var(3));
        let list = self.call("List", &[level], &[v0]);
        if path == "AirR.Cursor.at" {
            self.list_operation("AirR.List.take")?;
            self.list_operation("AirR.List.drop")?;
            let proof = self.cursor_split();
            let p = self.call("AirR.List.take", &[level], &[v2, v0, v1]);
            let s = self.call("AirR.List.drop", &[level], &[v2, v0, v1]);
            let result = self.call("List.Cursor", &[level], &[v2, v1]);
            let value = self.call("List.Cursor.mk", &[level], &[v2, v1, p, s, proof]);
            let params = [
                ("α", ty, Implicit),
                ("l", list, Default),
                ("n", nat, Default),
            ];
            return self.define(path, &[u], &params, result, value, Hints::Abbrev);
        }

        self.list_length()?;
        let cursor = self.call("List.Cursor", &[level], &[v1, v0]);
        let mut params = vec![
            ("α", ty, Implicit),
            ("l", list, Implicit),
            ("c", cursor, Default),
        ];
        if path == "AirR.Cursor.pos" {
            let p = self.call("List.Cursor.prefix", &[level], &[v2, v1, v0]);
            let value = self.call("List.length", &[level], &[v2, p]);
            return self.define(path, &[u], &params, nat, value, Hints::Abbrev);
        }
        self.index_operation("AirR.List.getElem")?;
        let h = self.with_terms(|m| {
            term!(m, ("LT.lt" [0] "Nat" "instLTNat" "Nat.zero"
            ("List.length" [u] v2 ("List.Cursor.suffix" [u] v2 v1 v0))))
        });
        params.push(("h", h, Default));
        let s = self.call("List.Cursor.suffix", &[level], &[v3, v2, v1]);
        let zero = self.global("Nat.zero", &[]);
        let x = self.call("AirR.List.getElem", &[level], &[v3, s, zero, v0]);
        if path == "AirR.Cursor.current" {
            return self.define(path, &[u], &params, v3, x, Hints::Abbrev);
        }
        ensure!(
            path == "AirR.Cursor.tail",
            "unknown cursor operation {path}"
        );
        self.list_operation("AirR.List.tail")?;
        self.cursor_advance()?;
        let result = self.call("List.Cursor", &[level], &[v3, v2]);
        let value = self.with_terms(|m| {
            let p = term!(m, ("List.Cursor.prefix" [u] v3 v2 v1));
            let left =
                term!(m, ("List.append" [u] v3 p ("List.cons" [u] v3 x ("List.nil" [u] v3))));
            let right = term!(m, ("AirR.List.tail" [u] v3 s));
            let proof = term!(m, ("Eq.trans" [(succ u)] ("List" [u] v3)
                ("List.append" [u] v3 left right) ("List.append" [u] v3 p s) v2
                ("AirR.Cursor.advance" [u] v3 s v0 p) ("List.Cursor.property" [u] v3 v2 v1)));
            term!(m, ("List.Cursor.mk" [u] v3 v2 left right proof))
        });
        self.define(path, &[u], &params, result, value, Hints::Abbrev)
    }

    // In α, xs, n, prove take n xs ++ drop n xs = xs by induction on xs
    // with n generalized. The successor case lifts the IH through cons.
    fn cursor_split(&mut self) -> ExprId {
        self.with_terms(|m| {
            let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
            let list = term!(m, ("List" [u]));
            let cons = term!(m, ("List.cons" [u]));
            let join = term!(m, (fun [(sort (succ u)) (list v0) "Nat"]
                ("List.append" [u] v2 ("AirR.List.take" [u] v2 v0 v1) ("AirR.List.drop" [u] v2 v0 v1))));
            let eq = term!(m, (fun [(sort (succ u)) (list v0) "Nat"]
                ("Eq" [(succ u)] (list v2) (join v2 v1 v0) v1)));
            // α, xs, n, x, tail, ih, k, pred, unused
            let succ = term!(m, ("congrArg" [(succ u) (succ u)] (list v8) (list v8)
                (join v8 v4 v1) v4 (cons v8 v5) (v3 v1)));
            let step = term!(m, (fun [v2 (list v3) (pi ["Nat"] (eq v5 v1 v0)) "Nat"]
                ("Nat.rec" [0] (fun ["Nat"] (eq v7 (cons v7 v4 v3) v0))
                    ("Eq.refl" [(succ u)] (list v6) (cons v6 v3 v2))
                    (fun ["Nat" (eq v7 (cons v7 v4 v3) v0)] succ) v0)));
            term!(m, ("List.rec" [0 u] v2 (fun [(list v2)] (pi ["Nat"] (eq v4 v1 v0)))
                (fun ["Nat"] ("Eq.refl" [(succ u)] (list v3) ("List.nil" [u] v3)))
                step v1 v0))
        })
    }

    // Moving the head of s to the end of p preserves p ++ s. Induct on
    // p. For p = [], split s and discharge the empty case with the bound.
    fn cursor_advance(&mut self) -> Result<()> {
        let name = self.path("AirR.Cursor.advance")?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let (ty, value) = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
            let list = term!(m, ("List"[u]));
            let cons = term!(m, ("List.cons"[u]));
            let nil = term!(m, ("List.nil"[u]));
            let app = term!(m, ("List.append"[u]));
            let bound = term!(m, (fun [(sort (succ u)) (list v0)]
                ("LT.lt" [0] "Nat" "instLTNat" "Nat.zero" ("List.length" [u] v1 v0))));
            let joined = term!(m, (fun [(sort (succ u)) (list v0) (bound v1 v0) (list v2)]
                (app v3 (app v3 v0 (cons v3 ("AirR.List.getElem" [u] v3 v2 "Nat.zero" v1) (nil v3)))
                    ("AirR.List.tail" [u] v3 v2))));
            let eq = term!(m, (fun [(sort (succ u)) (list v0) (bound v1 v0) (list v2)]
                ("Eq" [(succ u)] (list v3) (joined v3 v2 v1 v0) (app v3 v0 v2))));
            let ty = term!(m, (pi [(list v0) (bound v1 v0) (list v2)] (eq v3 v2 v1 v0)));
            // α, s, h. Establish the base case for all nonempty suffixes.
            let base = term!(m, ("List.rec" [0 u] v2
                (fun [(list v2)] (pi [(bound v3 v0)] (eq v4 v1 v0 (nil v4))))
                (fun [(bound v2 (nil v2))] ("False.elim" [0] (eq v3 (nil v3) v0 (nil v3))
                    ("Nat.not_lt_zero" "Nat.zero" v0)))
                (fun [v2 (list v3) (pi [(bound v4 v0)] (eq v5 v1 v0 (nil v5)))
                    (bound v5 (cons v5 v2 v1))]
                    ("Eq.refl" [(succ u)] (list v6) (cons v6 v3 v2)))
                v1 v0));
            // α, s, h, x, p, ih.
            let step = term!(m, (fun [v2 (list v3) (eq v4 v3 v2 v0)]
                ("congrArg" [(succ u) (succ u)] (list v5) (list v5)
                    (joined v5 v4 v3 v1) (app v5 v1 v4) (cons v5 v2) v0)));
            let value = term!(m, (fun [(list v0) (bound v1 v0)]
                ("List.rec" [0 u] v2 (fun [(list v2)] (eq v3 v2 v1 v0)) base step)));
            (ty, value)
        });
        self.polymorphic_definition(name, &[("α", "u")], ty, value)
    }
}
