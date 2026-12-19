//! Nonrecursive families with parameters and no indices. Derive the
//! recursor, minor premises and computation rules from the same fields.
use super::*;

impl Builder {
    // At a constructor field the context is parameters, extra binders, fields.
    // The extra binders are the motive and the preceding minor premises.
    fn family<const N: usize>(
        &mut self,
        path: &str,
        levels: &[NameId],
        params: &[Slot],
        sort: ExprId,
        eliminate_into: Option<&str>,
        labels: [&'static str; N],
        fields: impl Fn(&mut Self, usize, usize) -> Vec<Slot>,
    ) -> Result<()> {
        let family = self.path(path)?;
        let rec = self.name(family, "rec");
        let universes = levels.to_vec();
        let us = levels
            .iter()
            .map(|&u| self.level(Level::Param(u)))
            .collect::<Vec<_>>();
        let data = self.node(Expr::Const(family, us.clone().into()));
        let ctors = labels.map(|label| self.name(family, label));
        let intro = ctors.map(|n| self.node(Expr::Const(n, us.clone().into())));
        let ty = self.telescope(params, sort, false);
        let implicit = params
            .iter()
            .map(|&(n, t, _)| (n, t, Implicit))
            .collect::<Vec<_>>();
        let applied = |b: &mut Self, head, offset| {
            let args = b.variables(params.len(), offset);
            b.apply(head, &args)
        };
        let ctor_types: [_; N] = std::array::from_fn(|i| {
            let args = fields(self, i, 0);
            let result = applied(self, data, args.len());
            let ty = self.telescope(&args, result, false);
            self.telescope(&implicit, ty, false)
        });

        let motive_universe = eliminate_into.map(|s| self.label(s));
        let level = motive_universe.map_or(LevelId(0), |u| self.level(Level::Param(u)));
        let target = self.node(Expr::Sort(level));
        let t = self.label("t");
        let domain = applied(self, data, 0);
        let motive = self.pi(t, domain, target);
        let mut minors = vec![];
        for i in 0..N {
            let args = fields(self, i, 1 + i);
            let offset = i + args.len();
            let ctor = applied(self, intro[i], offset + 1);
            let locals = self.variables(args.len(), 0);
            let value = self.apply(ctor, &locals);
            let m = self.var(offset);
            let result = self.apply(m, &[value]);
            minors.push((labels[i], self.telescope(&args, result, false), Default));
        }
        let major = applied(self, data, 1 + N);
        let m = self.var(N + 1);
        let x = self.var(0);
        let result = self.apply(m, &[x]);
        let result = self.pi(t, major, result);
        let result = self.telescope(&minors, result, false);
        let info = if N == 0 { Default } else { Implicit };
        let result = self.telescope(&[("motive", motive, info)], result, false);
        let rec_ty = self.telescope(&implicit, result, false);
        let rules = std::array::from_fn(|i| {
            let args = fields(self, i, 1 + N);
            let minor = self.var(args.len() + N - i - 1);
            let locals = self.variables(args.len(), 0);
            let rhs = self.apply(minor, &locals);
            let rhs = self.telescope(&args, rhs, true);
            let rhs = self.telescope(&minors, rhs, true);
            let rhs = self.telescope(&[("motive", motive, Default)], rhs, true);
            Rule {
                ctor: ctors[i],
                num_fields: args.len() as u64,
                rhs: self.telescope(params, rhs, true),
            }
        });
        self.group(Signature {
            family,
            rec,
            universes,
            num_params: params.len() as u64,
            num_indices: 0,
            is_rec: false,
            k: false,
            ty,
            ctor_types,
            motive_universe,
            rec_ty,
            rules,
        })
    }

    pub(super) fn logic(&mut self) -> Result<()> {
        let prop = self.node(Expr::Sort(LevelId(0)));
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.node(Expr::Sort(level));
        self.family("False", &[], &[], prop, Some("u"), [], |_, _, _| vec![])?;
        let bottom = self.global("False", &[]);
        let c = self.var(1);
        let pred = self.var(2);
        let motive = self.lambda("x", bottom, pred);
        let proof = self.var(0);
        let body = self.call("False.rec", &[level], &[motive, proof]);
        self.define(
            "False.elim",
            &[u],
            &[("C", sort, Implicit), ("h", bottom, Default)],
            c,
            body,
            Hints::Regular(1),
        )?;

        let params = [("a", prop, Default), ("b", prop, Default)];
        self.family(
            "And",
            &[],
            &params,
            prop,
            Some("u"),
            ["intro"],
            |b, _, n| {
                let a = b.var(n + 1);
                vec![("left", a, Default), ("right", a, Default)]
            },
        )?;
        self.family("Or", &[], &params, prop, None, ["inl", "inr"], |b, i, n| {
            vec![("h", b.var(n + 1 - i), Default)]
        })?;
        self.family(
            "Iff",
            &[],
            &params,
            prop,
            Some("u"),
            ["intro"],
            |b, _, n| {
                let a = b.var(n + 1);
                let back = b.var(n + 3);
                // Init names the input of mp only in the recursor's minor premise.
                let mp = b.telescope(&[(if n == 1 { "a" } else { "_" }, a, Default)], a, false);
                let mpr = b.arrow_type(a, back);
                vec![("mp", mp, Default), ("mpr", mpr, Default)]
            },
        )?;

        let x = self.var(0);
        let pred = self.arrow_type(x, prop);
        let params = [("α", sort, Implicit), ("p", pred, Default)];
        let pair = |b: &mut Self, n, value, evidence| {
            let a = b.var(n + 1);
            let proof = b.apply(a, &[x]);
            vec![(value, a, Default), (evidence, proof, Default)]
        };
        self.family("Exists", &[u], &params, prop, None, ["intro"], |b, _, n| {
            pair(b, n, "w", "h")
        })?;
        let one = self.level(Level::Succ(LevelId(0)));
        let output = self.level(Level::Max(one, level));
        let output = self.node(Expr::Sort(output));
        self.family(
            "Subtype",
            &[u],
            &params,
            output,
            Some("u_1"),
            ["mk"],
            |b, _, n| pair(b, n, "val", "property"),
        )?;
        let carrier = self.var(2);
        self.projection("Subtype", "val", &[u], &params, carrier, 0, Default)?;

        let type_u = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(type_u));
        let v = self.label("v");
        let level_v = self.level(Level::Param(v));
        let type_v = self.level(Level::Succ(level_v));
        let ty_v = self.node(Expr::Sort(type_v));
        let output = self.level(Level::Max(type_u, type_v));
        let output = self.node(Expr::Sort(output));
        let params = [("α", ty, Default), ("β", ty_v, Default)];
        self.family(
            "Prod",
            &[u, v],
            &params,
            output,
            Some("u_1"),
            ["mk"],
            |b, _, n| {
                let first = b.var(n + 1);
                vec![("fst", first, Default), ("snd", first, Default)]
            },
        )?;
        let second = self.var(1);
        self.projection("Prod", "fst", &[u, v], &params, carrier, 0, Default)?;
        self.projection("Prod", "snd", &[u, v], &params, second, 1, Default)?;

        for (family, ctor, field, arity) in [
            ("Set", "ofPred", "Mem", 1),
            ("LE", "mk", "le", 2),
            ("LT", "mk", "lt", 2),
        ] {
            let params = [("α", ty, Default)];
            let relation = |b: &mut Self, n| {
                let mut domain = prop;
                for i in (0..arity).rev() {
                    let a = b.var(n + i);
                    domain = b.arrow_type(a, domain);
                }
                domain
            };
            self.family(family, &[u], &params, ty, Some("u_1"), [ctor], |b, _, n| {
                vec![(field, relation(b, n), Default)]
            })?;
            let result = relation(self, 1);
            let info = if arity == 1 { Default } else { InstImplicit };
            self.projection(family, field, &[u], &params, result, 0, info)?;
        }
        Ok(())
    }

    fn projection(
        &mut self,
        family: &str,
        field: &str,
        levels: &[NameId],
        params: &[Slot],
        result: ExprId,
        index: u64,
        binder: BinderInfo,
    ) -> Result<()> {
        let type_name = self.path(family)?;
        let us = levels
            .iter()
            .map(|&u| self.level(Level::Param(u)))
            .collect::<Vec<_>>();
        let args = self.variables(params.len(), 0);
        let major = self.call(family, &us, &args);
        let x = self.var(0);
        let body = self.node(Expr::Proj {
            type_name,
            index,
            value: x,
        });
        let mut binders = params
            .iter()
            .map(|&(n, t, _)| (n, t, Implicit))
            .collect::<Vec<_>>();
        binders.push(("self", major, binder));
        let ty = self.telescope(&binders, result, false);
        for p in &mut binders[..params.len()] {
            p.2 = Default;
        }
        let value = self.telescope(&binders, body, true);
        let name = self.name(type_name, field);
        self.definition(name, levels, ty, value, Hints::Abbrev)
    }

    pub(super) fn bool_family(&mut self, one: LevelId) -> Result<()> {
        let sort = self.node(Expr::Sort(one));
        self.family(
            "Bool",
            &[],
            &[],
            sort,
            Some("u"),
            ["false", "true"],
            |_, _, _| vec![],
        )
    }

    pub(super) fn int_family(&mut self, nat: ExprId, one: LevelId) -> Result<()> {
        let sort = self.node(Expr::Sort(one));
        self.family(
            "Int",
            &[],
            &[],
            sort,
            Some("u"),
            ["ofNat", "negSucc"],
            |_, _, _| vec![("_", nat, Default)],
        )
    }
}
