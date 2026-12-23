//! Constructive transport along an equivalence. A hypothesis moves forward
//! along the rule, while a goal needs the reverse implication.
use super::*;

#[derive(Clone, Copy)]
struct IffRule {
    sides: [Id; 2],
    proof: Id,
}

impl Attempt<'_> {
    pub(super) fn iff_sides(&mut self, ty: Id) -> Result<Option<[Id; 2]>> {
        self.logic_sides(ty, "Iff")
    }

    pub(super) fn logic_sides(&mut self, ty: Id, op: &str) -> Result<Option<[Id; 2]>> {
        if let Some((partial, rhs)) = self.application(ty)?
            && let Some((head, lhs)) = self.application(partial)?
            && self.named_leaf(head, op)?
        {
            return Ok(Some([lhs, rhs]));
        }
        Ok(None)
    }

    pub(super) fn negation_input(&mut self, term: Id) -> Result<Option<Id>> {
        let term = self.root(term)?;
        if let Part::Arrow(p, q) = self.parts[term]
            && self.named_leaf(q, "False")?
        {
            return Ok(Some(p));
        }
        Ok(None)
    }

    // Lift an equivalence through conjunction and negation. Keep the
    // original orientation of the rule, including for a reverse rewrite.
    fn under_connectives(
        &mut self,
        term: Id,
        rule: IffRule,
        target: &Target,
        position: &mut usize,
        depth: usize,
    ) -> Result<Option<IffRule>> {
        self.tick()?;
        ensure!(depth < 64, "equivalence rewrite nesting limit exceeded");
        *position += 1;
        if target.selected.get().is_none_or(|n| n == *position)
            && self.identical(term, rule.sides[target.reverse as usize])?
        {
            return Ok(Some(rule));
        }
        if let Some(input) = self.negation_input(term)? {
            let Some(inner) = self.under_connectives(input, rule, target, position, depth + 1)?
            else {
                return Ok(None);
            };
            // Given ¬p and q, obtain p via the reverse implication.
            let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
            let sides = [
                self.push(Part::Arrow(inner.sides[0], bottom))?,
                self.push(Part::Arrow(inner.sides[1], bottom))?,
            ];
            let neg = self.push(Part::Bound(1))?;
            let arg = self.push(Part::Bound(0))?;
            let mut maps = [neg; 2];
            for i in 0..2 {
                let back = self.iff_map(inner.sides, inner.proof, i == 1, arg)?;
                let absurd = self.push(Part::App(neg, back))?;
                let body = self.push(Part::Lambda(inner.sides[1 - i], absurd))?;
                maps[i] = self.push(Part::Lambda(sides[i], body))?;
            }
            let intro = self.leaf(Expr::Const(self.global("Iff.intro")?, Box::new([])))?;
            let proof = self.applications(intro, &[sides[0], sides[1], maps[0], maps[1]])?;
            return Ok(Some(IffRule { sides, proof }));
        }
        let Some(old) = self.logic_sides(term, "And")? else {
            return Ok(None);
        };
        let children = [
            self.under_connectives(old[0], rule, target, position, depth + 1)?,
            self.under_connectives(old[1], rule, target, position, depth + 1)?,
        ];
        if children.iter().all(Option::is_none) {
            return Ok(None);
        }
        let mut sides = [term; 2];
        let mut parts = [old; 2];
        let dest = usize::from(!target.reverse);
        for (i, child) in children.iter().enumerate() {
            if let Some(child) = child {
                parts[dest][i] = child.sides[dest];
            }
        }
        let and = self.leaf(Expr::Const(self.global("And")?, Box::new([])))?;
        sides[dest] = self.applications(and, &parts[dest])?;
        let input = self.push(Part::Bound(0))?;
        let mut maps = [input; 2];
        for i in 0..2 {
            let [p, q] = parts[i];
            let [r, s] = parts[1 - i];
            let mut out = [input; 2];
            for (j, name) in ["And.left", "And.right"].into_iter().enumerate() {
                let proj = self.leaf(Expr::Const(self.global(name)?, Box::new([])))?;
                let arg = self.applications(proj, &[p, q, input])?;
                out[j] = if let Some(change) = children[j] {
                    self.iff_map(change.sides, change.proof, i == 0, arg)?
                } else {
                    arg
                };
            }
            let ctor = self.leaf(Expr::Const(self.global("And.intro")?, Box::new([])))?;
            let pair = self.applications(ctor, &[r, s, out[0], out[1]])?;
            maps[i] = self.push(Part::Lambda(sides[i], pair))?;
        }
        let intro = self.leaf(Expr::Const(self.global("Iff.intro")?, Box::new([])))?;
        let proof = self.applications(intro, &[sides[0], sides[1], maps[0], maps[1]])?;
        Ok(Some(IffRule { sides, proof }))
    }

    fn iff_map(&mut self, [p, q]: [Id; 2], proof: Id, forward: bool, arg: Id) -> Result<Id> {
        let name = if forward { "Iff.mp" } else { "Iff.mpr" };
        let op = self.leaf(Expr::Const(self.global(name)?, Box::new([])))?;
        self.applications(op, &[p, q, proof, arg])
    }

    pub(super) fn transport_iff(
        &mut self,
        target: Target,
        proof: Id,
        rule: [Id; 2],
    ) -> Result<Option<(Id, Id, Id)>> {
        let rule = IffRule { sides: rule, proof };
        let dest = usize::from(!target.reverse);
        let forward = target.place.hypothesis != target.reverse;
        let next = self.push(Part::Hole(None))?;
        let mut position = 0;
        if let Some(change) =
            self.under_connectives(target.term, rule, &target, &mut position, 0)?
        {
            let result = self.iff_map(change.sides, change.proof, forward, next)?;
            return Ok(Some((result, next, change.sides[dest])));
        }
        let Some(old) = self.iff_sides(target.term)? else {
            return Ok(None);
        };
        let mut new = old;
        let mut changed = [None; 2];
        for i in 0..2 {
            if let Some(change) = self.under_connectives(old[i], rule, &target, &mut position, 0)? {
                new[i] = change.sides[dest];
                changed[i] = Some(change);
            }
        }
        if changed.iter().all(Option::is_none) {
            return Ok(None);
        }
        let iff = self.leaf(Expr::Const(self.global("Iff")?, Box::new([])))?;
        let updated = self.applications(iff, &new)?;
        let (source, dest, domain) = if target.place.hypothesis {
            (old, new, target.term)
        } else {
            (new, old, updated)
        };
        // Bind the incoming equivalence once. For each implication,
        // convert its input back to the source and its output to dest.
        let incoming = self.push(Part::Bound(1))?;
        let input = self.push(Part::Bound(0))?;
        let mut directions = [input; 2];
        for i in 0..2 {
            let mut value = input;
            if let Some(change) = changed[i] {
                value = self.iff_map(change.sides, change.proof, !forward, value)?;
            }
            value = self.iff_map(source, incoming, i == 0, value)?;
            if let Some(change) = changed[1 - i] {
                value = self.iff_map(change.sides, change.proof, forward, value)?;
            }
            directions[i] = self.push(Part::Lambda(dest[i], value))?;
        }
        let intro = self.leaf(Expr::Const(self.global("Iff.intro")?, Box::new([])))?;
        let pair = self.applications(intro, &[dest[0], dest[1], directions[0], directions[1]])?;
        let convert = self.push(Part::Lambda(domain, pair))?;
        let result = self.push(Part::App(convert, next))?;
        Ok(Some((result, next, updated)))
    }
}
