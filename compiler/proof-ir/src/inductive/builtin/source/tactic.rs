//! A small subset of the base package's writable tactics. These are
//! ordinary refinement requests and have no authority to admit a proof.
use super::*;

fn checked<T>(r: Result<Result<T, String>>) -> Result<T> {
    r?.map_err(anyhow::Error::msg)
}

fn apply(ctx: &mut Refinement, mut term: usize, args: &[usize]) -> Result<usize> {
    for &arg in args {
        term = checked(ctx.mk_app(term, arg))?;
    }
    Ok(term)
}

fn induction(ctx: &mut Refinement, rec: usize, n: usize, m: usize, h: usize) -> Result<()> {
    ensure!(ctx.begin_focus(), "missing induction goal");
    let parent = ctx.goals().next().unwrap();
    let target = ctx.target().unwrap();
    let motive = checked(ctx.abstract_local(h, target, true))?;
    let motive = checked(ctx.abstract_local(m, motive, true))?;
    let mut rule = apply(ctx, rec, &[n, motive])?;
    let mut branches = vec![];
    for _ in 0..2 {
        let ty = checked(ctx.infer_type(rule))?;
        let domain = checked(ctx.binder_domain(ty, false))?;
        let goal = checked(ctx.new_goal(domain))?;
        branches.push(goal);
        rule = checked(ctx.mk_app(rule, goal))?;
    }
    let proof = apply(ctx, rule, &[m, h])?;
    checked(ctx.checked_assign(parent, proof))?;
    checked(ctx.replace_goals(&branches))?;
    ctx.end_focus();
    Ok(())
}

pub(super) fn run(
    _: &str,
    call: &ProofCall,
    mut ctx: Refinement,
) -> Result<(Refinement, Result<(), String>)> {
    let mut terms = call.arguments.as_slice();
    let mut args = vec![];
    while !terms.is_empty() {
        let (part, rest) = terms.split_at(ProofPath::term_len(terms)?);
        args.push(checked(ctx.resolve_expr(part, false))?);
        terms = rest;
    }
    let result = match (call.action.text.as_str(), args.as_slice()) {
        ("trivial", []) => {
            let goal = ctx.target().context("missing goal")?;
            if let Some([lhs, _]) = ctx.sides(goal)?
                && ctx.close_refl(lhs)?.is_ok()
            {
                return Ok((ctx, Ok(())));
            }
            for (_, h) in ctx.hypotheses().to_vec() {
                if ctx.close_local(h)?.is_ok() {
                    return Ok((ctx, Ok(())));
                }
            }
            if ctx.const_name(goal)?.as_deref() == Some("True") {
                let intro = checked(ctx.mk_const("True::intro", &[]))?;
                let result = ctx.close_expr(intro)?;
                return Ok((ctx, result));
            }
            Err("no matching hypothesis or reflexive equality".into())
        }
        ("beq_false", &[ne, beq, n, h]) => {
            let zero = checked(ctx.mk_nat(0))?;
            let test = apply(&mut ctx, beq, &[n, zero])?;
            let refl = checked(ctx.mk_refl_expr(test))?;
            let proof = apply(&mut ctx, ne, &[n, zero, refl, h])?;
            ctx.close_expr(proof)?
        }
        ("specialize", &[head, ref rest @ ..]) => {
            let proof = apply(&mut ctx, head, rest)?;
            ctx.close_expr(proof)?
        }
        ("revert", &[h]) => {
            ensure!(ctx.begin_focus(), "missing goal");
            let parent = ctx.goals().next().unwrap();
            let target = ctx.target().unwrap();
            let ty = checked(ctx.abstract_local(h, target, false))?;
            let g = checked(ctx.new_goal(ty))?;
            let t = checked(ctx.mk_app(g, h))?;
            checked(ctx.checked_assign(parent, t))?;
            checked(ctx.replace_goals(&[g]))?;
            ctx.end_focus();
            Ok(())
        }
        ("have_eq", &[intro, equation, y]) => {
            ensure!(ctx.begin_focus(), "missing goal");
            let parent = ctx.goals().next().unwrap();
            let target = ctx.target().unwrap();
            let ty = checked(ctx.infer_type(equation))?;
            let (partial, x) = ctx.as_app(ty)?.context("expected an equation")?;
            let (eq, _) = ctx.as_app(partial)?.context("expected an equation")?;
            let premise = apply(&mut ctx, eq, &[x, y])?;
            let both = apply(&mut ctx, intro, &[premise, target])?;
            let ty = checked(ctx.infer_type(both))?;
            let implication = checked(ctx.binder_domain(ty, false))?;
            let first = checked(ctx.new_goal(premise))?;
            let next = checked(ctx.new_goal(implication))?;
            let proof = checked(ctx.mk_app(next, first))?;
            checked(ctx.checked_assign(parent, proof))?;
            checked(ctx.replace_goals(&[first, next]))?;
            ctx.end_focus();
            Ok(())
        }
        ("convert", &[h]) => {
            let h = ctx.instantiate_mvars(h)?;
            ctx.close_expr(h)?
        }
        ("induction_le", &[rec, n, m, h]) => {
            induction(&mut ctx, rec, n, m, h)?;
            Ok(())
        }
        (tactic @ ("if_pos" | "if_neg"), &[d, h, t, e]) => {
            let ty = checked(ctx.infer_type(d))?;
            let (_, condition) = ctx.as_app(ty)?.context("expected a decision")?;
            let carrier = checked(ctx.infer_type(t))?;
            let name = if tactic == "if_pos" {
                "ite_eq_left"
            } else {
                "ite_eq_right"
            };
            let rule = checked(ctx.mk_const(name, &[carrier]))?;
            let proof = apply(&mut ctx, rule, &[condition, d, h, carrier, t, e])?;
            ctx.close_expr(proof)?
        }
        _ => anyhow::bail!("unsupported bootstrap tactic {}", call.action.text),
    };
    Ok((ctx, result))
}
