//! Search a bounded, straight-line chain of checked i64 operations. A candidate
//! only removes operations on literal RHSs, retaining the original LHS once.
use super::*;
use crate::{cfg::RewriteMode, value::Value as Literal};
use std::time::Instant;

const BUDGET: usize = 16;

fn literal(nodes: &[(Expr<'_>, Position)], i: usize) -> Option<i64> {
    let Expr::Number {
        digits,
        negative: false,
    } = &nodes.get(i.checked_sub(1)?)?.0
    else {
        return None;
    };
    digits.parse().ok()
}

impl Emitter<'_, '_> {
    pub(super) fn integer_identity(
        &self,
        nodes: &[(Expr<'_>, Position)],
        i: usize,
    ) -> Option<usize> {
        let end = self.propose_identity(nodes, i)?;
        let cfg = &self.project.cfg;
        if cfg.validator.is_some() {
            let mut witness = Vec::new();
            // Serialize the selected frame, not the optimizer's offset report.
            self.check_chain(nodes, i, end - 1, None, Some(&mut witness))
                .ok()?;
            let mut session = self.project.contracts.borrow_mut();
            witness.extend(
                session
                    .input_guards(self.module, nodes[i].1)
                    .into_iter()
                    .flatten(),
            );
            if let Err(why) = session.validate_plan(cfg, "ssa", &witness) {
                session.reject_deletion(why);
                return None;
            }
        }
        Some(end)
    }

    fn propose_identity(&self, nodes: &[(Expr<'_>, Position)], i: usize) -> Option<usize> {
        let cfg = &self.project.cfg;
        let (Expr::Binary(op), pos) = &nodes[i] else {
            return None;
        };
        if !matches!(op, Operator::Add | Operator::Sub | Operator::Mul) {
            return None;
        }
        let first = literal(nodes, i)?;
        if !cfg.passes.is_empty()
            && *op == Operator::Add
            && let Some((frame, site)) = self.site_in_frame(*pos)
            && let Instruction::Apply(Operator::Add, args) = &frame.steps[site.value].instruction
            && let [lhs, rhs] = args[..]
            && frame.steps[site.value].ty == Ty::I64
            && frame.steps[lhs].ty == Ty::I64
            && matches!(frame.steps[rhs].instruction, Instruction::Literal(Literal::I64(n)) if n == first)
            && crate::plugins::fold(
                cfg,
                &airr_plugin::CheckedAdd {
                    result: site.value,
                    lhs,
                    rhs_literal: Some(first),
                },
            )
        {
            return Some(i + 1);
        }
        if !cfg.release() {
            return None;
        }
        let report = |mode: &str, candidates, rejected, removed, reason: &str, ns| {
            if cfg.explain_rewrites {
                eprintln!(
                    "rewrite mode={mode} site={}:{} candidates={candidates} rejected={rejected} removed={removed} reason={reason} verify_ns={ns}",
                    pos.line, pos.column
                );
            }
        };
        match cfg.rewrite_mode {
            RewriteMode::Direct => {
                report("direct", 0, 0, 0, "disabled", 0);
                None
            }
            RewriteMode::Known => {
                if *op != Operator::Add || first != 1 || literal(nodes, i + 2) != Some(1) {
                    return None;
                }
                let (Expr::Binary(Operator::Sub), sub) = nodes.get(i + 2)? else {
                    return None;
                };
                let start = cfg.explain_rewrites.then(Instant::now);
                let ok = self.cancels_increment(*pos, *sub);
                report(
                    "known",
                    1,
                    usize::from(!ok),
                    if ok { 2 } else { 0 },
                    if ok { "checked" } else { "missing_range" },
                    start.map_or(0, |t| t.elapsed().as_nanos()),
                );
                ok.then_some(i + 3)
            }
            RewriteMode::Search => {
                // Enumerate zero-offset prefixes, longest (lowest cost) first.
                let mut offset = 0i128;
                let mut candidates = Vec::new();
                for j in (i..nodes.len()).step_by(2).take(BUDGET) {
                    let Some(n) = literal(nodes, j) else { break };
                    match &nodes[j].0 {
                        Expr::Binary(Operator::Add) => offset += i128::from(n),
                        Expr::Binary(Operator::Sub) => offset -= i128::from(n),
                        Expr::Binary(Operator::Mul) if n == 1 => (),
                        _ => break,
                    }
                    if offset == 0 {
                        candidates.push(j)
                    }
                }
                if candidates.is_empty() {
                    return None;
                }
                let start = cfg.explain_rewrites.then(Instant::now);
                let mut reason = "checked";
                let mut rejected = 0;
                let best = candidates.iter().rev().copied().find(|&end| {
                    match self.check_chain(nodes, i, end, None, None) {
                        Ok(_) => true,
                        Err(why) => {
                            reason = why;
                            rejected += 1;
                            false
                        }
                    }
                });
                report(
                    "search",
                    candidates.len(),
                    rejected,
                    best.map_or(0, |j| (j - i) / 2 + 1),
                    reason,
                    start.map_or(0, |t| t.elapsed().as_nanos()),
                );
                // Expose only the prefix that passed check_chain. This
                // uses the same validated literal sites, outside the timer.
                if cfg.explain_rewrites
                    && let Some(end) = best
                {
                    let offsets: Vec<_> = (i..=end)
                        .step_by(2)
                        .map(|j| {
                            let n = literal(nodes, j).expect("checked integer literal");
                            match nodes[j].0 {
                                Expr::Binary(Operator::Add) => n,
                                Expr::Binary(Operator::Sub) => -n,
                                Expr::Binary(Operator::Mul) => 0, // x * 1
                                _ => unreachable!("checked integer operation"),
                            }
                        })
                        .collect();
                    eprintln!(
                        "rewrite_witness {}",
                        serde_json::json!({"position":pos, "offsets":offsets})
                    );
                }
                best.map(|end| end + 1)
            }
        }
    }

    pub(super) fn affine_chain(
        &self,
        nodes: &[(Expr<'_>, Position)],
        start: usize,
        lhs: &Value,
    ) -> Option<(usize, Value)> {
        let cfg = &self.project.cfg;
        if !cfg.release() || cfg.rewrite_mode != RewriteMode::Search {
            return None;
        }
        let count = (start..nodes.len())
            .step_by(2)
            .take(BUDGET)
            .take_while(|&j| {
                literal(nodes, j).is_some()
                    && matches!(
                        nodes[j].0,
                        Expr::Binary(Operator::Add | Operator::Sub | Operator::Mul)
                    )
            })
            .count();
        if count < 2 {
            return None;
        }
        let pos = nodes[start].1;
        let guards = self
            .project
            .contracts
            .borrow()
            .input_guards(self.module, pos);
        for len in (2..=count).rev() {
            let end = start + 2 * (len - 1);
            let mut witness = cfg.validator.as_ref().map(|_| vec![0, 0]);
            let Ok((m, d)) = self.check_chain(nodes, start, end, Some(&guards), witness.as_mut())
            else {
                continue;
            };
            let cost = usize::from(m != 1) + usize::from(d != 0);
            if cost >= len || cost == 0 {
                continue;
            }
            if let Some(mut witness) = witness {
                witness[..2].copy_from_slice(&[m, d]);
                witness.extend(guards.iter().flatten());
                let mut session = self.project.contracts.borrow_mut();
                if let Err(why) = session.validate_plan(cfg, "affine", &witness) {
                    session.reject_deletion(why);
                    return None;
                }
            }
            if cfg.explain_rewrites {
                eprintln!(
                    "rewrite affine site={}:{} steps={len} scale={m} offset={d} removed={}",
                    pos.line,
                    pos.column,
                    len - cost
                );
            }
            // Even multiplication by zero consumes the original operand once.
            let mut code = lhs.code.clone();
            if m != 1 {
                code = format!("(({code}) * {m}_i64)");
            }
            if d != 0 {
                code = format!("(({code}) + ({d}_i64))");
            }
            return Some((
                end + 1,
                Value {
                    code,
                    ty: Ty::I64,
                    local: false,
                    fallible: lhs.fallible,
                },
            ));
        }
        None
    }

    // With no affine request, check the original cancellation rule, including
    // ranges justified by general VCs. For replacement, independently evaluate
    // each monotone step using only direct comparisons on the first input.
    fn check_chain(
        &self,
        nodes: &[(Expr<'_>, Position)],
        start: usize,
        end: usize,
        guards: Option<&[[i64; 2]]>,
        mut witness: Option<&mut Vec<i64>>,
    ) -> Result<(i64, i64), &'static str> {
        let allow_range = self.project.cfg.vc != crate::cfg::VcMode::Z3Only
            && !self.project.contracts.borrow().uses_trusted_solver();
        let (frame, first) = self.site_in_frame(nodes[start].1).ok_or("missing_site")?;
        let block = frame.steps[first.value].block;
        let mut previous = None;
        let mut lo = i128::from(i64::MIN);
        let mut hi = i128::from(i64::MAX);
        for &[kind, n] in guards.unwrap_or_default() {
            let n = i128::from(n);
            match kind {
                0 => lo = lo.max(n),
                1 => lo = lo.max(n + 1),
                2 => hi = hi.min(n),
                3 => hi = hi.min(n - 1),
                _ => return Err("invalid_guard"),
            }
        }
        if lo > hi {
            return Err("empty_interval");
        }
        let (left, right) = (lo, hi);
        let (mut scale, mut net) = (1i128, 0i128);
        let fits = |x| i64::try_from(x).is_ok();
        for i in (start..=end).step_by(2) {
            let (current, site) = self.site_in_frame(nodes[i].1).ok_or("missing_site")?;
            let step = &current.steps[site.value];
            if !std::ptr::eq(frame, current) || step.block != block {
                return Err("control_flow");
            }
            let Instruction::Apply(op, args) = &step.instruction else {
                return Err("not_builtin");
            };
            let [lhs, rhs] = args[..] else {
                return Err("arity");
            };
            if step.ty != Ty::I64
                || frame.steps[lhs].ty != Ty::I64
                || !matches!(&nodes[i].0, Expr::Binary(actual) if actual == op)
                || previous.is_some_and(|p| p != lhs)
            {
                return Err("operand_mismatch");
            }
            let Instruction::Literal(Literal::I64(n)) = frame.steps[rhs].instruction else {
                return Err("not_literal");
            };
            if literal(nodes, i) != Some(n) {
                return Err("literal_mismatch");
            }
            let (factor, offset) = match op {
                Operator::Add => (1, i128::from(n)),
                Operator::Sub => (1, -i128::from(n)),
                Operator::Mul if n == 1 || guards.is_some() => (i128::from(n), 0),
                _ => return Err("not_identity"),
            };
            scale *= factor;
            net = net * factor + offset;
            if guards.is_some() {
                lo = lo * factor + offset;
                hi = hi * factor + offset;
                if ![scale, net, lo, hi].into_iter().all(fits) {
                    return Err("intermediate_overflow");
                }
            }
            if let Some(w) = &mut witness {
                if i == start {
                    let (_, last) = self.site_in_frame(nodes[end].1).ok_or("missing_site")?;
                    w.extend(
                        [
                            block,
                            lhs,
                            last.value,
                            start,
                            end + 1,
                            (end - start) / 2 + 1,
                        ]
                        .map(|v| v as i64),
                    );
                }
                let tag = match op {
                    Operator::Add => 0,
                    Operator::Sub => 1,
                    Operator::Mul => 2,
                    _ => return Err("unsupported_operator"),
                };
                w.extend([step.block as i64, lhs as i64, site.value as i64, tag, n]);
            }
            // x + 0, x - 0 and x * 1 are total even without a range fact.
            if (factor != 1 || offset != 0)
                && (!allow_range || !step.proven_safe || step.overflow_guard.is_some())
            {
                return Err("missing_range");
            }
            previous = Some(site.value);
        }
        if guards.is_none() && net != 0 {
            return Err("not_identity");
        }
        if !fits(left * scale) || !fits(right * scale) {
            return Err("replacement_overflow");
        }
        Ok((scale as i64, net as i64))
    }
}
