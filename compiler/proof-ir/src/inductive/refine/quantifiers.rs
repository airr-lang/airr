//! Open quantified formulas with scoped locals. Existential proofs lower
//! to the checked Init rules and never expose a witness as runtime data.
use super::*;

#[derive(Clone, Copy)]
enum Substitution {
    Open(Id),
    Lift(usize),
}

impl Attempt<'_> {
    // A proof can itself be an argument of a dependent predicate. Keep its
    // binder until application instead of treating it as a plain implication.
    pub(super) fn uses_binder(&mut self, body: Id) -> Result<bool> {
        let mut pending = vec![(body, 0)];
        while let Some((id, under)) = pending.pop() {
            self.tick()?;
            let id = self.root(id)?;
            match self.parts[id] {
                Part::Bound(i) if i == under => return Ok(true),
                Part::App(f, x) => pending.extend([(f, under), (x, under)]),
                Part::Arrow(p, q) | Part::Lambda(p, q) | Part::Quantified(_, _, p, q) => {
                    pending.extend([(p, under), (q, under + 1)]);
                }
                _ => {}
            }
        }
        Ok(false)
    }

    // A predicate is an anonymous function type ending in Prop. A proof
    // of an implication instead returns an inhabitant of a proposition.
    pub(super) fn predicate_type(&mut self, mut ty: Id) -> Result<bool> {
        loop {
            self.tick()?;
            ty = self.root(ty)?;
            match self.parts[ty] {
                Part::Arrow(_, result) => ty = result,
                Part::Leaf(id) => return Ok(matches!(self.b.exprs[id.0], Expr::Sort(LevelId(0)))),
                _ => return Ok(false),
            }
        }
    }

    // A named Lean binder can also be the premise of an implication, e.g.
    // in Iff.mp. Source quantifiers range over data, including sets.
    pub(super) fn data_domain(&mut self, ty: Id) -> Result<bool> {
        let ty = self.root(ty)?;
        Ok(match self.parts[ty] {
            Part::Quantified(Quantifier::Forall, marker, ..) => {
                state::label(&self.b.names, marker) == ProofPath::FUNCTION
            }
            Part::Arrow(_, result) => self.predicate_type(result)?,
            Part::Leaf(id) => {
                self.same_leaf(id, self.nat)
                    || self.b.is_int(id)
                    || self.b.is_real(id)
                    || self.named_leaf(ty, "Std.Legacy.Range")?
                    || self.named_leaf(ty, "Bool")?
                    || self.named_leaf(ty, "UInt64")?
            }
            Part::App(f, _) => {
                let f = self.root(f)?;
                // In fn(i: I, x: A(i)) -> B(i), the second input is
                // data even when the result does not mention x. An
                // inferred family starts as the lambda in match_family.
                matches!(self.parts[f], Part::Local(i)
                    if self.b.family_type(self.telescope[i].1).is_some_and(|(_, u)| u != LevelId(0)))
                    || matches!(self.parts[f], Part::Lambda(_, body) if matches!(self.parts[body], Part::Hole(_)))
                    || self.named_leaf(f, "Fin")?
                    || self.named_leaf(f, "List")?
                    || self.named_leaf(f, "Array")?
                    || self.named_leaf(f, "Option")?
                    || self.named_leaf(f, "AirR.HashSet")?
                    || self.std_container(f)?
                    || matches!(self.parts[f], Part::Leaf(id) if self.b.is_set_const(id))
                    || (if let Some((prod, _)) = self.application(f)? {
                        self.named_leaf(prod, "Prod")?
                            || self.named_leaf(prod, "Vector")?
                            || self.named_leaf(prod, "List.Cursor")?
                            || self.named_leaf(prod, "Sum")?
                            || self.named_leaf(prod, "Except")?
                            || self.named_leaf(prod, "AirR.HashMap")?
                            || self.named_leaf(prod, "Sigma")?
                            || self.named_leaf(prod, "Subtype")?
                    } else {
                        false
                    })
            }
            Part::Local(i) => matches!(self.b.exprs[self.telescope[i].1.0], Expr::Sort(l)
                if matches!(self.b.levels[l.0], Level::Succ(_) | Level::Param(_))),
            _ => false,
        })
    }

    // Opening a closure can pass a still-bound input through another
    // binder, for example through the predicate argument of choose.
    pub(super) fn instantiate(
        &mut self,
        id: Id,
        value: Id,
        under: usize,
        depth: usize,
    ) -> Result<Id> {
        self.substitute(id, Substitution::Open(value), under, depth, &mut Vec::new())
    }

    // Opening a composition can expose fst (a, b) while its universe
    // arguments are still being inferred from the caller.
    pub(super) fn open_template(
        &mut self,
        body: Id,
        value: Id,
        depth: usize,
        constants: &mut Vec<(Id, ExprId)>,
    ) -> Result<Id> {
        self.substitute(body, Substitution::Open(value), 0, depth, constants)
    }

    pub(super) fn under_binder(&mut self, value: Id, depth: usize) -> Result<Id> {
        self.substitute(value, Substitution::Lift(1), 0, depth, &mut Vec::new())
    }

    fn substitute(
        &mut self,
        id: Id,
        action: Substitution,
        under: usize,
        depth: usize,
        constants: &mut Vec<(Id, ExprId)>,
    ) -> Result<Id> {
        ensure!(depth < 64, "quantifier instantiation depth limit exceeded");
        self.tick()?;
        let id = self.root(id)?;
        let part = match self.parts[id] {
            Part::Bound(i) if i >= under => match action {
                Substitution::Open(value) if i == under => {
                    if under == 0 {
                        return Ok(value);
                    }
                    return self.substitute(
                        value,
                        Substitution::Lift(under),
                        0,
                        depth + 1,
                        constants,
                    );
                }
                Substitution::Open(_) => Part::Bound(i - 1),
                Substitution::Lift(by) => Part::Bound(i + by),
            },
            Part::App(f, x) => {
                let f = self.substitute(f, action, under, depth + 1, constants)?;
                let x = self.substitute(x, action, under, depth + 1, constants)?;
                if matches!(action, Substitution::Lift(_)) {
                    return self.push(Part::App(f, x));
                }
                if let Some(bottom) = self.empty_membership(f)? {
                    return Ok(bottom);
                }
                return self.template_app(f, x, depth, constants);
            }
            Part::Lambda(domain, body) => Part::Lambda(
                self.substitute(domain, action, under, depth + 1, constants)?,
                self.substitute(body, action, under + 1, depth + 1, constants)?,
            ),
            Part::Arrow(p, q) => Part::Arrow(
                self.substitute(p, action, under, depth + 1, constants)?,
                self.substitute(q, action, under + 1, depth + 1, constants)?,
            ),
            Part::Quantified(kind, name, domain, body) => Part::Quantified(
                kind,
                name,
                self.substitute(domain, action, under, depth + 1, constants)?,
                self.substitute(body, action, under + 1, depth + 1, constants)?,
            ),
            _ => return Ok(id),
        };
        self.push(part)
    }

    pub(super) fn fill_exists(
        &mut self,
        rule: &str,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        arity: usize,
        apply: bool,
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        ensure!(
            arity == 2 || (apply && arity == 1),
            "expected a witness and evidence for Exists::intro or a proof and handler for Exists::elim"
        );
        let intro = rule == "Exists::intro";
        let first = self.push(Part::Hole(None))?;
        let existential = if intro {
            self.root(want)?
        } else {
            // Infer the predicate from the proof before forming the case goal.
            let ty = self.push(Part::Hole(None))?;
            self.fill(first, ty, terms, 0, false, depth + 1, locals)?;
            self.root(ty)?
        };
        let Part::Quantified(
            kind @ (Quantifier::Exists | Quantifier::ExistsAt(_)),
            name,
            domain,
            body,
        ) = self.parts[existential]
        else {
            bail!(Mismatch(format!(
                "expected an existential proposition, got {}",
                self.describe(existential)
            )));
        };
        let predicate = self.push(Part::Lambda(domain, body))?;
        let last = self.push(Part::Hole(None))?;
        let (goal, result) = if intro {
            self.fill(first, domain, terms, 0, false, depth + 1, locals)?;
            let goal = self.instantiate(body, first, 0, 0)?;
            let op = self.b.witness_const("Exists.intro", kind)?;
            let op = self.push(Part::Leaf(op))?;
            (
                goal,
                self.applications(op, &[domain, predicate, first, last])?,
            )
        } else {
            // The result is fixed outside the witness binder. The handler
            // must prove that same proposition for every possible witness.
            let arrow = self.push(Part::Arrow(body, want))?;
            let goal = self.push(Part::Quantified(Quantifier::Forall, name, domain, arrow))?;
            let op = self.b.witness_const("Exists.elim", kind)?;
            let op = self.push(Part::Leaf(op))?;
            (
                goal,
                self.applications(op, &[domain, predicate, want, first, last])?,
            )
        };
        if arity == 2 {
            self.fill(last, goal, terms, 0, false, depth + 1, locals)?;
        } else {
            self.goals.push((last, goal));
        }
        self.assign(slot, result)
    }
}
