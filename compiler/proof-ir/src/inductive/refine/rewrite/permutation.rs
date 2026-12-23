//! A simp rule that only exchanges two arguments should not undo its own
//! work. Identify the exchange on the open template, before matching binds
//! the arguments. The proof of each accepted step is the ordinary rewrite.
use super::*;

impl Attempt<'_> {
    pub(super) fn swapped_arguments(
        &mut self,
        lhs: Id,
        rhs: Id,
        constants: &[(Id, ExprId)],
    ) -> Result<Option<(Id, Id)>> {
        let mut work = vec![(lhs, rhs)];
        let mut swap = None;
        let mut paired = false;
        while let Some((l, r)) = work.pop() {
            self.tick()?;
            let (l, r) = (self.root(l)?, self.root(r)?);
            if l == r {
                continue;
            }
            match (self.parts[l], self.parts[r]) {
                (Part::App(f, x), Part::App(g, y)) => work.extend([(x, y), (f, g)]),
                (Part::Local(i), Part::Local(j)) if i == j => (),
                _ => match (
                    self.template_leaf(l, constants)?,
                    self.template_leaf(r, constants)?,
                ) {
                    (Some(a), Some(b)) if self.same_leaf(a, b) => (),
                    (None, None) if !paired && self.is_hole(l)? && self.is_hole(r)? => match swap {
                        None => swap = Some((l, r)),
                        Some(pair) if pair == (r, l) => paired = true,
                        _ => return Ok(None),
                    },
                    _ => return Ok(None),
                },
            }
        }
        Ok(swap.filter(|_| paired))
    }

    // Shorter terms first, then compare their syntax in prefix order.
    // Only closed first-order operands participate. Never assign holes or
    // order terms by the transient node numbers allocated by a match.
    pub(super) fn decreasing_swap(&mut self, x: Id, y: Id) -> Result<bool> {
        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        enum Token {
            Local(usize),
            Constant(usize),
            Nat(Box<str>),
            App,
        }
        let mut keys = [Vec::new(), Vec::new()];
        for (root, key) in [x, y].into_iter().zip(&mut keys) {
            let mut work = vec![root];
            while let Some(id) = work.pop() {
                self.tick()?;
                let id = self.root(id)?;
                key.push(match self.parts[id] {
                    Part::App(f, arg) => {
                        work.extend([arg, f]);
                        Token::App
                    }
                    Part::Local(i) => Token::Local(i),
                    Part::Leaf(e) => match &self.b.exprs[e.0] {
                        Expr::Const(c, _) => Token::Constant(c.0),
                        Expr::Nat(n) => Token::Nat(n.clone()),
                        _ => return Ok(false),
                    },
                    _ => return Ok(false),
                });
            }
        }
        let [a, b] = keys;
        Ok((a.len(), a) > (b.len(), b))
    }
}
