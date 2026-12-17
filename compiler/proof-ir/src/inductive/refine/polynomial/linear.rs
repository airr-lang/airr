//! Expose a small matrix to AirR and replay its proposed Nat weights.
//! Each row is rhs - lhs, with an extra -1 for a strict inequality.
use super::*;

struct Row {
    left: Id,
    right: Id,
    strict: bool,
    coefficients: Vec<i64>,
}

struct System {
    variables: Vec<Id>,
    goal: Row,
    premises: Vec<(Row, Id)>,
}

// Bound every intermediate affine coefficient. Even a product of two
// operands, or the sum of 16 weighted rows in AirR, then fits in i64.
const MAX_COEFF: i64 = 1_000_000_000;

impl System {
    // Recompute the certificate from the goal and premises. Only the
    // weights come from the tactic, never its computed residual.
    fn slack(&self, weights: &[i64]) -> Result<Vec<i64>> {
        if weights.len() != self.premises.len()
            || weights.iter().any(|&w| !(0..=16).contains(&w))
            || weights.iter().sum::<i64>() > 16
        {
            bail!(mismatch(
                "expected one natural weight per premise, with total at most 16"
            ));
        }
        let mut slack = self.goal.coefficients.clone();
        for ((row, _), &w) in self.premises.iter().zip(weights) {
            for (s, c) in slack.iter_mut().zip(&row.coefficients) {
                *s -= w * c;
            }
        }
        if slack.iter().any(|&v| v < 0) {
            bail!(mismatch("linear combination does not imply the goal"));
        }
        Ok(slack)
    }
}

impl Attempt<'_> {
    fn affine(&mut self, term: Id, variables: &[Id], depth: usize) -> Result<Option<Vec<i64>>> {
        self.tick()?;
        if depth >= 64 {
            return Ok(None);
        }
        let term = self.root(term)?;
        let mut row = vec![0; variables.len() + 1];
        if let Some(n) = self.small_literal(term)? {
            if n > MAX_COEFF as u64 {
                return Ok(None);
            }
            row[0] = n as i64;
        } else if let Some(i) = variables.iter().position(|&x| x == term) {
            row[i + 1] = 1;
        } else if let Some((op, x, y)) = self.nat_binop(term)? {
            let product = self.global("Nat.mul").ok() == Some(op);
            if !product && self.global("Nat.add").ok() != Some(op) {
                return Ok(None);
            }
            let Some(mut a) = self.affine(x, variables, depth + 1)? else {
                return Ok(None);
            };
            let Some(mut b) = self.affine(y, variables, depth + 1)? else {
                return Ok(None);
            };
            if product {
                if a[1..].iter().any(|&v| v != 0) {
                    std::mem::swap(&mut a, &mut b);
                }
                if a[1..].iter().any(|&v| v != 0) {
                    return Ok(None);
                }
                for (out, v) in row.iter_mut().zip(b) {
                    *out = a[0] * v;
                }
            } else {
                for (out, (x, y)) in row.iter_mut().zip(a.into_iter().zip(b)) {
                    *out = x + y;
                }
            }
        } else if let Some((f, x)) = self.application(term)?
            && self.is_succ(f)?
        {
            let Some(prior) = self.affine(x, variables, depth + 1)? else {
                return Ok(None);
            };
            row = prior;
            row[0] += 1;
        } else if !self.zero(term)? {
            return Ok(None);
        }
        Ok(row.iter().all(|&v| v <= MAX_COEFF).then_some(row))
    }

    fn inequality(&mut self, term: Id, variables: &[Id]) -> Result<Option<Row>> {
        let Some((f, right)) = self.application(term)? else {
            return Ok(None);
        };
        let Some((relation, left)) = self.application(f)? else {
            return Ok(None);
        };
        let Some((op, ty, inst)) = self.nat_binop(relation)? else {
            return Ok(None);
        };
        let strict = self.global("LT.lt").ok() == Some(op);
        let instance = if strict { "instLTNat" } else { "instLENat" };
        if (!strict && self.global("LE.le").ok() != Some(op)) || !self.natural_type(ty)? {
            return Ok(None);
        }
        let inst = self.root(inst)?;
        if !matches!(self.parts[inst], Part::Leaf(id) if matches!(self.b.exprs[id.0],
                Expr::Const(name, _) if self.global(instance).ok() == Some(name)))
        {
            return Ok(None);
        }
        let Some(lhs) = self.affine(left, variables, 0)? else {
            return Ok(None);
        };
        let Some(mut coefficients) = self.affine(right, variables, 0)? else {
            return Ok(None);
        };
        for (c, a) in coefficients.iter_mut().zip(lhs) {
            *c -= a;
        }
        coefficients[0] -= i64::from(strict);
        Ok(Some(Row {
            left,
            right,
            strict,
            coefficients,
        }))
    }

    fn linear_system(&mut self, slots: &[Id], hypotheses: &[(Id, Id)]) -> Result<System> {
        let &(_, target) = self.goals.last().context("missing proof goal")?;
        let mut variables = vec![];
        for (i, &slot) in slots.iter().enumerate() {
            if self.same_leaf(self.telescope[i].1, self.nat) {
                variables.push(slot);
            }
        }
        if variables.len() > 16 {
            bail!(mismatch("linear search supports at most 16 Nat locals"));
        }
        let goal = self.inequality(target, &variables)?.ok_or_else(|| {
            mismatch("expected a linear Nat inequality with coefficients up to 1000000000")
        })?;
        let mut premises = vec![];
        for &(ty, proof) in hypotheses {
            if let Some(row) = self.inequality(ty, &variables)? {
                if premises.len() == 12 {
                    bail!(mismatch(
                        "linear search supports at most 12 linear premises"
                    ));
                }
                premises.push((row, proof));
            }
        }
        Ok(System {
            variables,
            goal,
            premises,
        })
    }

    pub(in super::super) fn nat_linear_rows(
        &mut self,
        slots: &[Id],
        hypotheses: &[(Id, Id)],
    ) -> Result<Vec<i64>> {
        let system = self.linear_system(slots, hypotheses)?;
        let mut out = vec![
            system.goal.coefficients.len() as i64,
            system.premises.len() as i64,
        ];
        out.extend(system.goal.coefficients);
        for (row, _) in system.premises {
            out.extend(row.coefficients);
        }
        Ok(out)
    }

    fn linear_lhs(&mut self, row: &Row, add: Id) -> Result<Id> {
        // Nat.lt a b reduces to Nat.succ a <= b, and a + 1 to Nat.succ a.
        if row.strict {
            let one = self.leaf(Expr::Nat("1".into()))?;
            self.applications(add, &[row.left, one])
        } else {
            Ok(row.left)
        }
    }

    pub(in super::super) fn nat_combination(
        &mut self,
        slots: &[Id],
        hypotheses: &[(Id, Id)],
        rules: &[&str],
        weights: &[i64],
    ) -> Result<()> {
        let [poly @ .., scale, sum, balance] = rules else {
            bail!(mismatch("missing linear combination lemmas"));
        };
        let system = self.linear_system(slots, hypotheses)?;
        let slack = system.slack(weights)?;
        let System {
            variables,
            goal,
            premises,
        } = system;
        let add = self.named_term("Nat.add")?;
        let mul = self.named_term("Nat.mul")?;
        let scale = self.named_term(scale)?;
        let sum = self.named_term(sum)?;
        let balance = self.named_term(balance)?;
        let mut total = None;
        for ((row, mut proof), &w) in premises.into_iter().zip(weights) {
            if w == 0 {
                continue;
            }
            let mut x = self.linear_lhs(&row, add)?;
            let mut y = row.right;
            if w != 1 {
                let m = self.leaf(Expr::Nat(w.to_string().into()))?;
                proof = self.applications(scale, &[x, y, m, proof])?;
                x = self.applications(mul, &[m, x])?;
                y = self.applications(mul, &[m, y])?;
            }
            if let Some((l, r, h)) = total {
                proof = self.applications(sum, &[l, r, x, y, h, proof])?;
                x = self.applications(add, &[l, x])?;
                y = self.applications(add, &[r, y])?;
            }
            total = Some((x, y, proof));
        }
        let (l, r, h) = match total {
            Some(bound) => bound,
            None => {
                let zero = self.leaf(Expr::Nat("0".into()))?;
                let refl = self.named_term("Nat.le_refl")?;
                (zero, zero, self.applications(refl, &[zero])?)
            }
        };
        // The unused nonnegative coefficients give a concrete Nat s.
        // From l <= r and (a + r) + s = b + l, cancel l to obtain a <= b.
        let mut s = self.leaf(Expr::Nat(slack[0].to_string().into()))?;
        for (x, &c) in variables.into_iter().zip(&slack[1..]) {
            if c == 0 {
                continue;
            }
            let factor = self.leaf(Expr::Nat(c.to_string().into()))?;
            let term = self.applications(mul, &[factor, x])?;
            s = self.applications(add, &[s, term])?;
        }
        let a = self.linear_lhs(&goal, add)?;
        let b = goal.right;
        let ar = self.applications(add, &[a, r])?;
        let lhs = self.applications(add, &[ar, s])?;
        let rhs = self.applications(add, &[b, l])?;
        let eq = Polynomial::new(self, poly)?.equate(lhs, rhs)?;
        let proof = self.applications(balance, &[a, b, l, r, s, h, eq])?;
        let (slot, _) = self.goals.pop().context("missing proof goal")?;
        self.assign(slot, proof)
    }
}
