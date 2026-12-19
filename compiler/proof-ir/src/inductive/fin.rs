//! Fin n is a structure with a natural value and a proof that it is below n.
//! Emit the family, eliminator and projections for independent kernel checking.
use super::*;

impl Builder {
    pub(super) fn fin_family(&mut self, nat: ExprId, one: LevelId) -> Result<()> {
        use BinderInfo::{Default, Implicit};
        let family = self.path("Fin")?;
        if self.declarations.contains_key(&family) {
            return Ok(());
        }
        let ctor = self.name(family, "mk");
        let rec = self.name(family, "rec");
        let [n, val, lt, motive, mk, t, u, this] =
            ["n", "val", "isLt", "motive", "mk", "t", "u", "self"].map(|s| self.name(NameId(0), s));
        let [v0, v1, v2, v3] = [0, 1, 2, 3].map(|i| self.node(Expr::BVar(i)));
        let fin = self.node(Expr::Const(family, Box::new([])));
        let fin0 = self.apply(fin, &[v0]);
        let fin2 = self.apply(fin, &[v2]);
        let less = self.order_relation(nat, true)?;
        let sort = self.node(Expr::Sort(one));
        let ty = self.pi(n, nat, sort);
        let bound = self.apply(less, &[v0, v1]);
        let fields = self.pi(lt, bound, fin2);
        let fields = self.pi(val, nat, fields);
        let ctor_ty = self.binder(n, nat, fields, Implicit, false);

        // Fin.rec {n} {motive : Fin n → Sort u}
        //   (mk : ∀ i h, motive ⟨i, h⟩) (t : Fin n) : motive t
        let level = self.level(Level::Param(u));
        let sort = self.node(Expr::Sort(level));
        let motive_ty = self.pi(t, fin0, sort);
        let constructor = self.node(Expr::Const(ctor, Box::new([])));
        let pair = self.apply(constructor, &[v3, v1, v0]);
        let conclusion = self.apply(v2, &[pair]);
        let bound = self.apply(less, &[v0, v2]);
        let branch = self.pi(lt, bound, conclusion);
        let branch = self.pi(val, nat, branch);
        let result = self.apply(v2, &[v0]);
        let rec_ty = self.pi(t, fin2, result);
        let rec_ty = self.pi(mk, branch, rec_ty);
        let rec_ty = self.binder(motive, motive_ty, rec_ty, Implicit, false);
        let rec_ty = self.binder(n, nat, rec_ty, Implicit, false);
        let rhs = self.apply(v2, &[v1, v0]);
        let bound = self.apply(less, &[v0, v3]);
        let rhs = self.binder(lt, bound, rhs, Default, true);
        let rhs = self.binder(val, nat, rhs, Default, true);
        let rhs = self.binder(mk, branch, rhs, Default, true);
        let rhs = self.binder(motive, motive_ty, rhs, Default, true);
        let rhs = self.binder(n, nat, rhs, Default, true);
        self.group(Signature {
            family,
            rec,
            universes: vec![],
            num_params: 1,
            num_indices: 0,
            is_rec: false,
            k: false,
            ty,
            ctor_types: [ctor_ty],
            motive_universe: Some(u),
            rec_ty,
            rules: [Rule {
                ctor,
                num_fields: 2,
                rhs,
            }],
        })?;

        let value = self.name(family, "val");
        let proof = self.name(family, "isLt");
        let projection = self.node(Expr::Const(value, Box::new([])));
        let i = self.apply(projection, &[v1, v0]);
        let property = self.apply(less, &[i, v1]);
        for (index, name, result) in [(0, value, nat), (1, proof, property)] {
            let ty = self.pi(this, fin0, result);
            let ty = self.binder(n, nat, ty, Implicit, false);
            let body = self.node(Expr::Proj {
                type_name: family,
                index,
                value: v0,
            });
            let body = self.binder(this, fin0, body, Default, true);
            let value = self.binder(n, nat, body, Default, true);
            let all = vec![name];
            let kind = if index == 0 {
                Kind::Definition {
                    value,
                    hints: Hints::Abbrev,
                    safety: Safety::Safe,
                    all,
                }
            } else {
                Kind::Theorem { value, all }
            };
            self.declare(name, vec![], ty, kind)?;
        }
        // Init.Data.Fin.Lemmas exposes the projection as Fin.is_lt.
        let lemma = self.name(family, "is_lt");
        let ty = self.declarations[&proof].ty;
        let field = self.node(Expr::Const(proof, Box::new([])));
        let body = self.apply(field, &[v1, v0]);
        let arg = self.name(NameId(0), "a");
        let body = self.binder(arg, fin0, body, Default, true);
        let value = self.binder(n, nat, body, Implicit, true);
        self.declare(
            lemma,
            vec![],
            ty,
            Kind::Theorem {
                value,
                all: vec![lemma],
            },
        )
    }
}
