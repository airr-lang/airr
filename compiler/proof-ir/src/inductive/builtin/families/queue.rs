//! Std.Queue buffers new entries in reverse order. Only refill dList
//! when its last element has been consumed.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    pub(in crate::inductive) fn queue_family(&mut self) -> Result<()> {
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let params = [("α", ty, Default)];
        self.family(
            "Std.Queue",
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                let a = b.var(extra);
                let e = b.call("List", &[level], &[a]);
                let a = b.var(extra + 1);
                let d = b.call("List", &[level], &[a]);
                vec![("eList", e, Default), ("dList", d, Default)]
            },
        )?;
        let a = self.var(1);
        let list = self.call("List", &[level], &[a]);
        self.projection("Std.Queue", "eList", &[u], &params, list, 0, Default)?;
        self.projection("Std.Queue", "dList", &[u], &params, list, 1, Default)
    }

    pub(in crate::inductive) fn queue_operation(&mut self, path: &str) -> Result<()> {
        let name = self.path(path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let mut params = vec![("α", ty, Implicit)];
        let (v0, v1, v2) = (self.var(0), self.var(1), self.var(2));
        let queue = self.call("Std.Queue", &[level], &[v0]);
        if path == "AirR.Queue.empty" {
            let empty = self.call("List.nil", &[level], &[v0]);
            let value = self.call("Std.Queue.mk", &[level], &[v0, empty, empty]);
            return self.define(path, &[u], &params, queue, value, Hints::Abbrev);
        }
        if matches!(path, "AirR.Queue.enqueue" | "AirR.Queue.enqueueAll") {
            let (arg, op) = if path == "AirR.Queue.enqueueAll" {
                self.list_append()?;
                (self.call("List", &[level], &[v0]), "List.append")
            } else {
                (v0, "List.cons")
            };
            let q = self.call("Std.Queue", &[level], &[v1]);
            params.extend([("v", arg, Default), ("q", q, Default)]);
            let e = self.call("Std.Queue.eList", &[level], &[v2, v0]);
            let d = self.call("Std.Queue.dList", &[level], &[v2, v0]);
            let pushed = self.call(op, &[level], &[v2, v1, e]);
            let value = self.call("Std.Queue.mk", &[level], &[v2, pushed, d]);
            let result = self.call("Std.Queue", &[level], &[v2]);
            return self.define(path, &[u], &params, result, value, Hints::Abbrev);
        }
        params.push(("q", queue, Default));
        let e = self.call("Std.Queue.eList", &[level], &[v1, v0]);
        let d = self.call("Std.Queue.dList", &[level], &[v1, v0]);
        let (result, value) = match path {
            "AirR.Queue.isEmpty" => self.with_terms(|m| {
                let no = term!(m, "Bool.false");
                let empty = term!(m, ("List.rec" [1 u] v1 (fun [("List" [u] v1)] "Bool")));
                let nonempty = term!(m, (fun [v1 ("List" [u] v2) "Bool"] no));
                (
                    term!(m, "Bool"),
                    term!(m, (empty (empty "Bool.true" nonempty e) nonempty d)),
                )
            }),
            "AirR.Queue.toList" => {
                self.list_operation("AirR.List.reverse")?;
                let ready = self.call("AirR.List.reverse", &[level], &[v1, e]);
                let value = self.call("List.append", &[level], &[v1, d, ready]);
                (self.call("List", &[level], &[v1]), value)
            }
            "AirR.Queue.toArray" => {
                self.queue_operation("AirR.Queue.toList")?;
                let xs = self.call("AirR.Queue.toList", &[level], &[v1, v0]);
                (
                    self.call("Array", &[level], &[v1]),
                    self.call("Array.mk", &[level], &[v1, xs]),
                )
            }
            "AirR.Queue.dequeueOpt" => {
                self.list_operation("AirR.List.reverse")?;
                self.with_terms(|m| {
                    let [_, v1, v2, v3, v4] = m.vars();
                    let list = term!(m, ("List" [u]));
                    let queue = term!(m, ("Std.Queue" [u]));
                    let pair = term!(m, ("Prod" [u u] v1 (queue v1)));
                    let ty = term!(m, ("Option" [u] pair));
                    let pop = term!(m, ("List.rec" [(succ u) u] v1
                        (fun [(list v1)] ("Option" [u] ("Prod" [u u] v2 (queue v2))))));
                    // α, q, head, tail, unused. Keep eList in the fast branch.
                    let mut some = |refill| {
                        let pending = if refill {
                            term!(m, ("List.nil" [u] v4))
                        } else {
                            term!(m, ("Std.Queue.eList" [u] v4 v3))
                        };
                        term!(m, (fun [v1 (list v2) ("Option" [u] ("Prod" [u u] v3 (queue v3)))]
                            ("Option.some" [u] ("Prod" [u u] v4 (queue v4))
                                ("Prod.mk" [u u] v4 (queue v4) v2 ("Std.Queue.mk" [u] v4 pending v1)))))
                    };
                    let (slow, fast) = (some(true), some(false));
                    let refill = term!(m, (pop ("Option.none" [u] pair) slow ("AirR.List.reverse" [u] v1 e)));
                    (ty, term!(m, (pop refill fast d)))
                })
            }
            _ => anyhow::bail!("unknown queue operation {path}"),
        };
        self.define(path, &[u], &params, result, value, Hints::Abbrev)
    }
}
