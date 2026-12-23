//! Advice only. Read the failed step's displayed state without attempting a
//! new proof or adding imports to the caller.
use super::{Diagnostic, Item, Project};
use airr_proof_ir::ProofState;

// Walk outwards from a displayed '*' to the end of one factor. The proof
// printer parenthesizes compound operands, including (x + 1) * (x + 1).
fn variable_factor<'a>(
    words: impl Iterator<Item = &'a str>,
    reverse: bool,
    nat: &impl Fn(&str) -> bool,
) -> bool {
    let mut depth = 0;
    for word in words {
        if nat(word.trim_matches(['(', ')'])) {
            return true;
        }
        let change = word.matches('(').count() as isize - word.matches(')').count() as isize;
        depth += if reverse { -change } else { change };
        if depth <= 0 {
            break;
        }
    }
    false
}

pub(super) fn explain(
    project: &Project<'_>,
    owner: usize,
    diagnostic: &mut Diagnostic,
    state: &ProofState,
) {
    let message = &mut diagnostic.message;
    // The integer eliminator uses equalities and signed subtraction. The
    // skipped-premise suggestions below describe only the Nat row solver.
    if !message.split_whitespace().any(|word| word == "linarith:")
        || message.contains("linarith: omega ")
    {
        return;
    }
    let Some(goal) = state.goals.first() else {
        return;
    };
    let visible = |path| {
        matches!(
            project.resolve_item(owner, path, diagnostic.pos, None),
            Ok(Some(Item::Proof(..)))
        )
    };
    let nat = |name: &str| state.locals.iter().any(|b| b.name == name && b.ty == "Nat");
    // Restrict suggestions to recognisable subterms in an untruncated view.
    // A literal coefficient (2 * x) is linear, a product of two locals is not.
    let product = |formula: &str| {
        formula.match_indices(" * ").any(|(i, op)| {
            variable_factor(formula[..i].split_whitespace().rev(), true, &nat)
                && variable_factor(formula[i + op.len()..].split_whitespace(), false, &nat)
        })
    };
    let nat_sub = |formula: &str| {
        formula.contains(" - ")
            && !formula
                .split(['(', ')', ' '])
                .any(|name| state.locals.iter().any(|b| b.name == name && b.ty == "Int"))
    };
    let reason = |formula: &str| {
        if nat_sub(formula) {
            Some("truncated Nat subtraction")
        } else if product(formula) {
            Some("product of variables")
        } else if formula.contains(" == ") && !formula.contains(" -> ") {
            Some("equality")
        } else if formula == "False" {
            Some("False is not a Nat inequality")
        } else {
            None
        }
    };
    if let Some(why) = reason(goal) {
        message.push_str(&format!(". Unsupported goal ({why}): {goal}"));
    } else {
        message.push_str(&format!(". Still need {goal}"));
    }
    // Keep the actionable part ahead of the skipped facts in --brief.
    let nonlinear = product(goal) && !nat_sub(goal);
    if nonlinear && !state.truncated {
        let occurs = |s| nat(s) && goal.split(['(', ')', ' ']).any(|word| word == s);
        if let Some((name, reverse)) = state.locals.iter().find_map(|b| {
            let (left, right) = b.ty.split_once(" == ")?;
            if occurs(left) {
                Some((&b.name, ""))
            } else if occurs(right) {
                Some((&b.name, ".symm()"))
            } else {
                None
            }
        }) {
            message.push_str(&format!(". Try rw({name}{reverse})"));
        }
        if let Ok(Some(Item::Function(m, i))) =
            project.resolve_item(owner, "ring", diagnostic.pos, None)
            && project
                .is_context_strategy(m, &project.modules[m].file.functions[i])
                .unwrap_or(false)
        {
            message.push_str(". Prove the expansion with ring(), then rw");
        }
        let add = if goal.contains(" < ") {
            "airr_math::Nat::add_lt_add_left"
        } else {
            "airr_math::Nat::add_le_add_left"
        };
        if (goal.contains(" < ") || goal.contains(" <= ")) && visible(add) {
            message.push_str(&format!(
                ". For a common left summand use {add}(bound, term)"
            ));
        }
    }
    for (name, why) in state
        .locals
        .iter()
        .filter_map(|b| Some((&b.name, reason(&b.ty)?)))
        .take(3)
    {
        message.push_str(&format!(". Skipped {name} ({why})"));
    }
    if state.truncated || nonlinear {
        return;
    }
    if let Some(binding) = state.locals.iter().find(|b| {
        b.ty.contains(" == ")
            && !product(&b.ty)
            && b.ty
                .split(['(', ')', ' '])
                .all(|s| matches!(s, "" | "==" | "+" | "*") || nat(s) || s.parse::<u64>().is_ok())
    }) && visible("airr_math::Nat::le_of_eq")
    {
        message.push_str(&format!(
            ". Rewrite with the equality or derive <= via airr_math::Nat::le_of_eq({})",
            binding.name
        ));
    }
    if nat_sub(goal)
        && let Some((sub, a)) = goal.split_once(" < ")
        && let Some(inner) = sub.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
        && let Some(b) = inner.strip_prefix(a).and_then(|s| s.strip_prefix(" - "))
        && visible("airr_math::Nat::sub_lt")
    {
        message.push_str(&format!(
            ". Try apply(airr_math::Nat::sub_lt), then prove 0 < {a} and 0 < {b}"
        ));
    } else if let Some((r, b)) = goal.split_once(" < ")
        && nat(r)
        && nat(b)
        && state.locals.iter().any(|lower| {
            lower
                .ty
                .strip_prefix(&format!("({r} * {r}) <= "))
                .is_some_and(|n| {
                    nat(n)
                        && state
                            .locals
                            .iter()
                            .any(|upper| upper.ty == format!("{n} < ({b} * {b})"))
                })
        })
        && [
            "airr_math::Nat::mul_self_le_mul_self",
            "airr_math::Nat::lt_of_le_of_lt",
            "airr_math::Nat::lt_of_not_le",
            "airr_math::Nat::lt_irrefl",
        ]
        .into_iter()
        .all(visible)
    {
        message.push_str(&format!(". Try apply(airr_math::Nat::lt_of_not_le), intro(h), then airr_math::Nat::mul_self_le_mul_self({b}, {r}, h). Chain airr_math::Nat::lt_of_le_of_lt twice and use airr_math::Nat::lt_irrefl"));
    }
}
