//! Parse a replacement or an additional step in the selected local scope.
use super::{Action, GoalQuery};
use crate::{diagnostic::Diagnostic, parser::ProofDecl};
use airr_proof_ir::{Claim, ClaimEvidence, ProofCall, ProofSource, StepKind};

// Use the same column ordering as goal. Constructor labels identify
// the start of their branch, including a branch that is still empty.
fn locate(calls: &[ProofCall], end: Option<usize>, visit: &mut impl FnMut(usize, bool)) {
    for call in calls {
        visit(call.action.token, false);
        if let StepKind::LetBy { steps, end, .. } = &call.kind {
            locate(steps, Some(*end), visit);
        }
        if let StepKind::Split(split) = &call.kind {
            for branch in &split.branches {
                visit(branch.label.token, false);
                locate(&branch.steps, Some(branch.end), visit);
            }
        }
    }
    if let Some(end) = end {
        visit(end, true);
    }
}

// Keep the actual prefix, including earlier alternatives. Discard the
// continuation so later steps cannot mask failure or consume new goals.
fn replace(
    calls: &mut Vec<ProofCall>,
    end: Option<usize>,
    target: usize,
    names: &mut Vec<String>,
    insert: &mut impl FnMut(&[String]) -> anyhow::Result<ProofCall>,
) -> anyhow::Result<bool> {
    let outer = names.len();
    for i in 0..calls.len() {
        if calls[i].action.token == target {
            calls.truncate(i);
            calls.push(insert(names)?);
            return Ok(true);
        }
        match &mut calls[i].kind {
            StepKind::Intro(group) => names.extend(group.iter().map(|(n, _)| n.clone())),
            StepKind::Let(n, _) => names.push(n.clone()),
            StepKind::LetBy {
                name, steps, end, ..
            } => {
                if replace(steps, Some(*end), target, names, insert)? {
                    calls.truncate(i + 1);
                    return Ok(true);
                }
                names.push(name.clone());
            }
            StepKind::Split(split) => {
                let mut selected = false;
                for branch in &mut split.branches {
                    if selected {
                        // Later branches are resolved too. A trial only needs the prefix.
                        branch.steps.clear();
                        continue;
                    }
                    let base = names.len();
                    names.extend(branch.params.iter().cloned());
                    selected = if branch.label.token == target {
                        branch.steps = vec![insert(names)?];
                        true
                    } else {
                        replace(&mut branch.steps, Some(branch.end), target, names, insert)?
                    };
                    names.truncate(base);
                }
                if selected {
                    calls.truncate(i + 1);
                    return Ok(true);
                }
            }
            _ => (),
        }
    }
    if end == Some(target) {
        calls.push(insert(names)?);
        return Ok(true);
    }
    names.truncate(outer);
    Ok(false)
}

impl GoalQuery {
    pub(crate) fn prepare(
        &self,
        decls: &mut [ProofDecl<'_>],
        text: &str,
    ) -> Result<(), Diagnostic> {
        if self.action == Action::Goal {
            self.direct_statements(decls, text);
            return Ok(());
        }
        if self.at.line == 0 {
            return Ok(());
        }
        let Some(decl) = decls
            .iter_mut()
            .filter(|d| {
                d.pos.line <= self.at.line
                    && self.at.line <= d.positions.last().unwrap_or(&d.evidence).line
            })
            .min_by_key(|d| {
                (
                    d.pos.line == self.at.line && d.pos.column > self.at.column,
                    d.pos.column.abs_diff(self.at.column),
                )
            })
        else {
            return Ok(());
        };
        let mut steps = self.steps.borrow_mut();
        steps.name = Some(decl.proof.name().into());
        if self.action == Action::Trace {
            return Ok(());
        }
        let mut claim = match &decl.proof {
            ProofSource::Claim(c) if !matches!(c.evidence, ClaimEvidence::Axiom) => c.clone(),
            ProofSource::Local(p) => Claim::from_local(p, 0),
            ProofSource::Equation(eq) => match Claim::from_equation(eq) {
                Ok(c) => c,
                Err(_) => return Ok(()),
            },
            _ => return Ok(()),
        };
        let mut names = claim
            .generics
            .iter()
            .copied()
            .chain(claim.binders.iter().map(|(n, _)| *n))
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let mut selected = None;
        if let ClaimEvidence::Steps(branches) = &claim.evidence {
            for (branch, calls) in branches.iter().enumerate() {
                locate(
                    calls,
                    claim.script_ends.get(branch).copied(),
                    &mut |token, insertion| {
                        let pos = decl.positions[token];
                        if pos.line != self.at.line {
                            return;
                        }
                        let rank = (
                            pos.column > self.at.column,
                            pos.column.abs_diff(self.at.column),
                        );
                        if selected.is_none_or(|(prev, _, _, _, _)| rank < prev) {
                            selected = Some((rank, branch, token, pos, insertion));
                        }
                    },
                );
            }
        }
        let pos = if let Some((_, _, _, pos, insertion)) = selected {
            steps.insertion = insertion;
            pos
        } else if decl.evidence.line == self.at.line {
            decl.evidence
        } else {
            return Ok(());
        };
        steps.site = Some((pos, selected.map_or(1, |(_, branch, ..)| branch + 1)));
        let base = decl.positions.len();
        let mut trial = None;
        let mut insert = |names: &[String]| {
            if self.action.proof_search() {
                // Discard the original continuation before name resolution,
                // even if the user is in the middle of fixing an unknown lemma.
                decl.positions.push(pos);
                return Ok(ProofCall {
                    action: airr_proof_ir::ProofPath {
                        text: String::new(),
                        arity: 0,
                        token: base,
                    },
                    arguments: vec![],
                    kind: StepKind::Inspect,
                });
            }
            let source = steps
                .step
                .as_deref()
                .ok_or_else(|| anyhow::anyhow!("missing proof step"))?;
            let (call, end) =
                ProofCall::parse_trial(source, base, names.iter().map(String::as_str))?;
            trial = Some(call.action.token);
            decl.positions.resize(end, pos);
            Ok(call)
        };
        let error = |e: anyhow::Error| Diagnostic::new("ProofError", pos, e.to_string());
        if let Some((_, branch, token, ..)) = selected
            && let ClaimEvidence::Steps(branches) = &mut claim.evidence
        {
            branches.truncate(branch + 1);
            replace(
                &mut branches[branch],
                claim.script_ends.get(branch).copied(),
                token,
                &mut names,
                &mut insert,
            )
            .map_err(error)?;
        } else {
            let call = insert(&names).map_err(error)?;
            claim.evidence = if let Some(strategy) = call.standalone_strategy() {
                ClaimEvidence::Strategy(strategy.to_owned())
            } else {
                ClaimEvidence::Steps(vec![vec![call]])
            };
        }
        steps.trial = trial;
        decl.evidence = pos;
        decl.proof = ProofSource::Claim(claim);
        Ok(())
    }
}
