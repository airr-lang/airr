//! Range constructors and fields match the pinned Lean declarations.
use super::*;
use crate::frontend::ranges::{Bound, Interval};

impl Builder {
    pub(in crate::inductive) fn interval_family(&mut self, r: &Interval) -> Result<()> {
        let name = self.path(r.path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let params = [("α", ty, Default)];
        let fields = [("lower", r.lower), ("upper", r.upper)]
            .into_iter()
            .filter(|(_, bound)| *bound != Bound::Unbounded)
            .map(|(field, _)| field)
            .collect::<Vec<_>>();
        self.family(
            r.path,
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                fields
                    .iter()
                    .enumerate()
                    .map(|(i, &field)| (field, b.var(extra + i), Default))
                    .collect()
            },
        )?;
        let alpha = self.var(1);
        for (i, field) in fields.into_iter().enumerate() {
            self.projection(r.path, field, &[u], &params, alpha, i as u64, Default)?;
        }
        Ok(())
    }

    pub(in crate::inductive) fn slice_family(&mut self) -> Result<()> {
        let path = "Std.Slice";
        let name = self.path(path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let params = [("γ", ty, Default)];
        let field = "internalRepresentation";
        self.family(
            path,
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| vec![(field, b.var(extra), Default)],
        )?;
        let gamma = self.var(1);
        self.projection(path, field, &[u], &params, gamma, 0, Default)
    }

    pub(in crate::inductive) fn legacy_range(
        &mut self,
        nat: ExprId,
        one: LevelId,
        size: bool,
        mem: bool,
    ) -> Result<()> {
        let path = "Std.Legacy.Range";
        let name = self.path(path)?;
        let lt = self.order_relation(nat, true)?;
        let zero = self.global("Nat.zero", &[]);
        let r = self.var(0);
        if !self.declarations.contains_key(&name) {
            let ty = self.node(Expr::Sort(one));
            let positive = self.apply(lt, &[zero, r]);
            self.family(path, &[], &[], ty, Some("u"), ["mk"], |_, _, _| {
                vec![
                    ("start", nat, Default),
                    ("stop", nat, Default),
                    ("step", nat, Default),
                    ("step_pos", positive, Default),
                ]
            })?;
            for (i, field) in ["start", "stop", "step"].into_iter().enumerate() {
                self.projection(path, field, &[], &[], nat, i as u64, Default)?;
            }
            let step = self.call("Std.Legacy.Range.step", &[], &[r]);
            let proof = self.apply(lt, &[zero, step]);
            self.projection(path, "step_pos", &[], &[], proof, 3, Default)?;
        }
        let range = self.global(path, &[]);
        let fields = |b: &mut Self, r| {
            [
                "Std.Legacy.Range.start",
                "Std.Legacy.Range.stop",
                "Std.Legacy.Range.step",
            ]
            .map(|field| b.call(field, &[], &[r]))
        };
        if size {
            let [start, stop, step] = fields(self, r);
            let len = self.call("Nat.sub", &[], &[stop, start]);
            let sum = self.call("Nat.add", &[], &[len, step]);
            let unit = self.call("Nat.succ", &[], &[zero]);
            let num = self.call("Nat.sub", &[], &[sum, unit]);
            let result = self.call("Nat.div", &[], &[num, step]);
            self.define(
                "Std.Legacy.Range.size",
                &[],
                &[("r", range, Default)],
                nat,
                result,
                Hints::Abbrev,
            )?;
        }
        if mem {
            let data = self.var(1);
            let [start, stop, step] = fields(self, data);
            let i = self.var(0);
            let le = self.order_relation(nat, false)?;
            let lower = self.apply(le, &[start, i]);
            let upper = self.apply(lt, &[i, stop]);
            let offset = self.call("Nat.sub", &[], &[i, start]);
            let rem = self.call("Nat.mod", &[], &[offset, step]);
            let aligned = self.call("Eq", &[one], &[nat, rem, zero]);
            let rest = self.call("And", &[], &[upper, aligned]);
            let result = self.call("And", &[], &[lower, rest]);
            let prop = self.node(Expr::Sort(LevelId(0)));
            self.define(
                "AirR.Range.mem",
                &[],
                &[("r", range, Default), ("i", nat, Default)],
                prop,
                result,
                Hints::Abbrev,
            )?;
        }
        Ok(())
    }
}
