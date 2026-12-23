//! Compile integer constraints to Nat inequalities with explicit evidence.
//! The elimination trace is a hint. Every row is proved from its parents
//! and the final contradiction is abstracted over the negated goal.
use super::signed::{Difference, Signed};
use super::*;
mod monomials;

#[derive(Clone, Copy)]
enum Relation {
    Le,
    Lt,
    Eq,
}

#[derive(Clone, Copy)]
struct Comparison {
    int: bool,
    relation: Relation,
    left: Id,
    right: Id,
}

#[derive(Clone, Copy)]
struct Bound {
    left: Id,
    right: Id,
    proof: Id,
}

// Order of the theorem arguments to integer_elimination in Linarith.Frontend.
macro_rules! rule_table {
    ($($field:ident),+ $(,)?) => {
        struct Rules { $($field: Id),+ }
        impl Rules {
            fn load<'r>(a:&mut Attempt<'_>, names:&'r [&'r str]) -> Result<(Self, &'r [&'r str])> {
                let [$($field),+, extra @ ..] = names else {
                    bail!(mismatch("missing integer elimination lemmas"));
                };
                Ok((Self { $($field: a.named_term($field)?),+ }, extra))
            }
        }
    };
}

rule_table!(
    scale,
    sum,
    balance,
    atom,
    positive,
    negative,
    plus,
    times,
    times_right,
    lower,
    lift,
    eq_le,
    eq_ge,
    int_eq,
    nat_eq,
    nat_le,
    nat_ge,
    contradiction,
    round,
    zero_le,
    div_add_mod,
    mod_lt,
    zero_lt_succ,
    negative_times,
    negative_right,
    absurd_bound,
    lt_of_not_le,
    exclude,
);

struct Omega<'a, 'b, 'c> {
    a: &'a mut Attempt<'b>,
    poly: &'c [&'c str],
    expand_products: bool,
    signed: Option<Signed>,
    square_nonneg: Option<Id>,
    // Index of the forward bound and its original equality proof.
    equations: Vec<(usize, Id)>,
    r: Rules,
    add: Id,
    mul: Id,
    zero: Id,
    one: Id,
    atoms: Vec<Id>,
    divisions: Vec<(Id, Id)>,
    links: Vec<Bound>,
}

impl Attempt<'_> {
    pub(in super::super) fn integer_elimination(
        &mut self,
        hypotheses: &[(Id, Id)],
        rules: &[&str],
        expand_products: bool,
    ) -> Result<()> {
        let (slot, goal) = self.goals.pop().context("missing goal")?;
        let proof = self.integer_proof(goal, hypotheses, rules, expand_products, 0)?;
        self.assign(slot, proof)
    }

    fn integer_proof(
        &mut self,
        goal: Id,
        hypotheses: &[(Id, Id)],
        rules: &[&str],
        expand_products: bool,
        depth: usize,
    ) -> Result<Id> {
        self.tick()?;
        if depth >= 32 {
            bail!(mismatch("omega conjunction too deep"));
        }
        if let Some((op, x, y)) = self.nat_binop(goal)?
            && self.global("And").ok() == Some(op)
        {
            // Both proofs start with the same hypotheses. A failed side
            // rolls back the entire trial, including its sibling.
            let left = self.integer_proof(x, hypotheses, rules, expand_products, depth + 1)?;
            let right = self.integer_proof(y, hypotheses, rules, expand_products, depth + 1)?;
            let intro = self.named_term("And.intro")?;
            return self.applications(intro, &[x, y, left, right]);
        }
        let target = self.comparison_row(goal)?;
        let denied = self.negated_comparison(goal)?;
        let comparison = target.or(denied.map(|(_, c)| c));
        if comparison.is_none() && !self.named_leaf(goal, "False")? {
            bail!(mismatch("expected an Int or Nat comparison or False"));
        }
        let (poly, rest) = rules
            .split_at_checked(6)
            .ok_or_else(|| mismatch("missing polynomial rules"))?;
        // Older clients pass just the linear rules. Never treat a signed
        // product as a nonnegative monomial when the extra rules are absent.
        let (r, extra) = Rules::load(self, rest)?;
        let (signed, square_nonneg) = if let [product, zero, one, step, square] = extra {
            let forms = Signed::new(
                r.atom,
                r.positive,
                r.negative,
                r.plus,
                self.named_term(product)?,
                [
                    self.named_term(zero)?,
                    self.named_term(one)?,
                    self.named_term(step)?,
                ],
            );
            (Some(forms), Some(self.named_term(square)?))
        } else if extra.is_empty() {
            (None, None)
        } else {
            bail!(mismatch("expected integer polynomial rules"));
        };
        let mut o = Omega {
            poly,
            expand_products,
            signed,
            square_nonneg,
            equations: vec![],
            r,
            links: vec![],
            add: self.named_term("Nat.add")?,
            mul: self.named_term("Nat.mul")?,
            zero: self.leaf(Expr::Nat("0".into()))?,
            one: self.leaf(Expr::Nat("1".into()))?,
            atoms: Vec::new(),
            divisions: Vec::new(),
            a: self,
        };
        let mut bounds = Vec::new();
        let mut premises = hypotheses.to_vec();
        if let Some((ty, _)) = denied {
            // The final proof contains the contradiction lambda inside
            // this additional negation binder.
            premises.push((ty, o.a.push(Part::Bound(1))?));
        }
        while let Some((ty, proof)) = premises.pop() {
            if let Some((op, x, y)) = o.a.nat_binop(ty)?
                && o.a.global("And").ok() == Some(op)
            {
                premises.push((x, o.call("And.left", &[x, y, proof])?));
                premises.push((y, o.call("And.right", &[x, y, proof])?));
                continue;
            }
            if let Some((_, c)) = o.a.negated_comparison(ty)? {
                if !matches!(c.relation, Relation::Eq) {
                    let left = o.lhs(c)?;
                    bounds.push(o.exclude(c.int, left, c.right, proof)?);
                }
                continue;
            }
            if let Some(c) = o.a.comparison_row(ty)? {
                if matches!(c.relation, Relation::Eq) {
                    let index = bounds.len();
                    let h = o.a.applications(
                        if c.int { o.r.eq_le } else { o.r.nat_le },
                        &[c.left, c.right, proof],
                    )?;
                    bounds.push(o.lower(c.int, c.left, c.right, h)?);
                    let h = o.a.applications(
                        if c.int { o.r.eq_ge } else { o.r.nat_ge },
                        &[c.left, c.right, proof],
                    )?;
                    bounds.push(o.lower(c.int, c.right, c.left, h)?);
                    if expand_products {
                        // Product rewriting operates on the lowered Nat equation.
                        let equality = if c.int {
                            let b = bounds[index];
                            o.a.applications(
                                o.r.nat_eq,
                                &[b.left, b.right, b.proof, bounds[index + 1].proof],
                            )?
                        } else {
                            proof
                        };
                        o.equations.push((index, equality));
                    }
                } else {
                    let left = o.lhs(c)?;
                    bounds.push(o.lower(c.int, left, c.right, proof)?);
                }
            }
        }
        let Some(target) = target else {
            let h = o.prove_nat(o.one, o.zero, &bounds)?;
            let proof = o.a.applications(o.r.absurd_bound, &[h])?;
            let proof = if let Some((domain, _)) = denied {
                o.a.push(Part::Lambda(domain, proof))?
            } else {
                proof
            };
            return Ok(proof);
        };
        let left = o.lhs(target)?;
        let h = o.prove(target.int, left, target.right, &bounds)?;
        let proof = if matches!(target.relation, Relation::Eq) {
            let g = o.prove(target.int, target.right, left, &bounds)?;
            o.a.applications(
                if target.int { o.r.int_eq } else { o.r.nat_eq },
                &[left, target.right, h, g],
            )?
        } else {
            h
        };
        Ok(proof)
    }

    fn negated_comparison(&mut self, ty: Id) -> Result<Option<(Id, Comparison)>> {
        let root = self.root(ty)?;
        let p = if let Part::Arrow(p, q) = self.parts[root]
            && self.named_leaf(q, "False")?
        {
            p
        } else if let Some((head, p)) = self.application(root)?
            && self.named_leaf(head, "Not")?
        {
            p
        } else {
            return Ok(None);
        };
        Ok(self.comparison_row(p)?.map(|c| (p, c)))
    }

    fn comparison_row(&mut self, ty: Id) -> Result<Option<Comparison>> {
        if let Some((t, left, right)) = self.equality_parts(ty)? {
            let int = self.named_leaf(t, "Int")?;
            return Ok((int || self.natural_type(t)?).then_some(Comparison {
                int,
                relation: Relation::Eq,
                left,
                right,
            }));
        }
        let Some((f, right)) = self.application(ty)? else {
            return Ok(None);
        };
        let Some((rel, left)) = self.application(f)? else {
            return Ok(None);
        };
        let Some((op, t, inst)) = self.nat_binop(rel)? else {
            return Ok(None);
        };
        let strict = self.global("LT.lt").ok() == Some(op);
        if !strict && self.global("LE.le").ok() != Some(op) {
            return Ok(None);
        }
        let int = self.named_leaf(t, "Int")?;
        if !int && !self.natural_type(t)? {
            return Ok(None);
        }
        let name = match (int, strict) {
            (true, true) => "Int.instLTInt",
            (true, false) => "Int.instLEInt",
            (false, true) => "instLTNat",
            (false, false) => "instLENat",
        };
        Ok(self.named_leaf(inst, name)?.then_some(Comparison {
            int,
            relation: if strict { Relation::Lt } else { Relation::Le },
            left,
            right,
        }))
    }
}

impl Omega<'_, '_, '_> {
    fn call(&mut self, name: &str, args: &[Id]) -> Result<Id> {
        let f = self.a.named_term(name)?;
        self.a.applications(f, args)
    }
    fn nat(&mut self, n: u64) -> Result<Id> {
        self.a.leaf(Expr::Nat(n.to_string().into()))
    }
    fn plus(&mut self, x: Id, y: Id) -> Result<Id> {
        self.a.applications(self.add, &[x, y])
    }
    fn times(&mut self, x: Id, y: Id) -> Result<Id> {
        self.a.applications(self.mul, &[x, y])
    }

    fn lhs(&mut self, c: Comparison) -> Result<Id> {
        if !matches!(c.relation, Relation::Lt) {
            return Ok(c.left);
        }
        if !c.int {
            return self.plus(c.left, self.one);
        }
        let one = self.call("Int.ofNat", &[self.one])?;
        self.call("Int.add", &[c.left, one])
    }

    fn negative(&mut self, x: Difference, value: Id) -> Result<Difference> {
        let proof = self
            .a
            .applications(self.r.negative, &[x.value, x.pos, x.neg, x.proof])?;
        Ok(Difference {
            value,
            pos: x.neg,
            neg: x.pos,
            proof,
        })
    }

    fn difference(&mut self, value: Id, depth: usize) -> Result<Difference> {
        if self.expand_products {
            return self
                .signed
                .as_mut()
                .ok_or_else(|| mismatch("missing integer polynomial rules"))?
                .split(self.a, value, depth);
        }
        self.a.tick()?;
        if depth > 48 {
            bail!(mismatch("omega expression too deep"))
        }
        if let Some((head, arg)) = self.a.application(value)? {
            if self.a.named_leaf(head, "Int.ofNat")? {
                let proof = self.a.applications(self.r.positive, &[arg])?;
                return Ok(Difference {
                    value,
                    pos: arg,
                    neg: self.zero,
                    proof,
                });
            }
            if self.a.named_leaf(head, "Int.neg")? {
                let x = self.difference(arg, depth + 1)?;
                return self.negative(x, value);
            }
            if self.a.named_leaf(head, "Int.negOfNat")? || self.a.named_leaf(head, "Int.negSucc")? {
                let n = if self.a.named_leaf(head, "Int.negSucc")? {
                    self.plus(arg, self.one)?
                } else {
                    arg
                };
                let x = self.call("Int.ofNat", &[n])?;
                let x = self.difference(x, depth + 1)?;
                return self.negative(x, value);
            }
        }
        if let Some((op, a, b)) = self.a.nat_binop(value)? {
            let div = self.a.global("AirR.Int.ediv").ok() == Some(op);
            if (div || self.a.global("AirR.Int.emod").ok() == Some(op))
                && let Some(d) = self.a.small_integer(b)?
            {
                let expanded = self.euclidean(a, d, div, depth)?;
                let proof = self.difference(expanded, depth + 1)?;
                return Ok(Difference { value, ..proof });
            }
            let sub = self.a.global("Int.sub").ok() == Some(op);
            if sub || self.a.global("Int.add").ok() == Some(op) {
                let x = self.difference(a, depth + 1)?;
                let mut y = self.difference(b, depth + 1)?;
                if sub {
                    let neg = self.call("Int.neg", &[b])?;
                    y = self.negative(y, neg)?;
                }
                let proof = self.a.applications(
                    self.r.plus,
                    &[
                        x.value, x.pos, x.neg, y.value, y.pos, y.neg, x.proof, y.proof,
                    ],
                )?;
                return Ok(Difference {
                    value,
                    pos: self.plus(x.pos, y.pos)?,
                    neg: self.plus(x.neg, y.neg)?,
                    proof,
                });
            }
            if self.a.global("Int.mul").ok() == Some(op) {
                for (lit, t, pos_rule, neg_rule) in [
                    (a, b, self.r.times, self.r.negative_times),
                    (b, a, self.r.times_right, self.r.negative_right),
                ] {
                    if let Some(n) = self.a.small_integer(lit)? {
                        let k = self.nat(
                            u64::try_from(n.unsigned_abs())
                                .map_err(|_| mismatch("omega coefficient exceeds u64"))?,
                        )?;
                        let rule = if n < 0 { neg_rule } else { pos_rule };
                        let x = self.difference(t, depth + 1)?;
                        let proof = self
                            .a
                            .applications(rule, &[x.value, x.pos, x.neg, k, x.proof])?;
                        return Ok(Difference {
                            value,
                            pos: self.times(k, if n < 0 { x.neg } else { x.pos })?,
                            neg: self.times(k, if n < 0 { x.pos } else { x.neg })?,
                            proof,
                        });
                    }
                }
            }
        }
        let negated = self.call("Int.neg", &[value])?;
        let pos = self.call("AirR.Int.toNat", &[value])?;
        let neg = self.call("AirR.Int.toNat", &[negated])?;
        let proof = self.a.applications(self.r.atom, &[value])?;
        Ok(Difference {
            value,
            pos,
            neg,
            proof,
        })
    }

    // Mirror the transparent definitions for literal divisors. Reduction
    // of the emitted terms to the original division is checked by the kernel.
    fn euclidean(&mut self, x: Id, d: i128, div: bool, depth: usize) -> Result<Id> {
        if d == 0 {
            return if div {
                self.call("Int.ofNat", &[self.zero])
            } else {
                Ok(x)
            };
        }
        let k =
            u64::try_from(d.unsigned_abs()).map_err(|_| mismatch("omega divisor exceeds u64"))?;
        let (p, n) = if let Some(v) = self.a.small_integer(x)? {
            let magnitude = u64::try_from(v.unsigned_abs())
                .map_err(|_| mismatch("omega dividend exceeds u64"))?;
            let magnitude = self.nat(magnitude)?;
            if v < 0 {
                (self.zero, magnitude)
            } else {
                (magnitude, self.zero)
            }
        } else {
            let neg = self.call("Int.neg", &[x])?;
            let p = self.call("AirR.Int.toNat", &[x])?;
            let n = self.call("AirR.Int.toNat", &[neg])?;
            // Link a compound dividend's projections to its affine form
            // in both directions. The normalizer may use either form.
            if self.a.application(x)?.is_some() {
                let form = self.difference(x, depth + 1)?;
                let atom = Difference {
                    value: x,
                    pos: p,
                    neg: n,
                    proof: self.a.applications(self.r.atom, &[x])?,
                };
                let refl = self.call("Int.le_refl", &[x])?;
                for (u, v) in [(atom, form), (form, atom)] {
                    let bound = self.lower_pair(u, v, refl)?;
                    self.links.push(bound);
                }
            }
            (p, n)
        };
        let m = self.nat(k - 1)?;
        let shift = self.times(m, n)?;
        let u = self.plus(p, shift)?;
        let w = self.nat(k)?;
        let nat = self.call(if div { "Nat.div" } else { "Nat.mod" }, &[u, w])?;
        let pos = self.call("Int.ofNat", &[nat])?;
        if !div {
            return Ok(pos);
        }
        let neg = self.call("Int.ofNat", &[n])?;
        let q = self.call("Int.sub", &[pos, neg])?;
        if d < 0 {
            self.call("Int.neg", &[q])
        } else {
            Ok(q)
        }
    }

    fn exclude(&mut self, int: bool, left: Id, right: Id, proof: Id) -> Result<Bound> {
        if !int {
            let proof = self
                .a
                .applications(self.r.lt_of_not_le, &[left, right, proof])?;
            return Ok(Bound {
                left: self.plus(right, self.one)?,
                right: left,
                proof,
            });
        }
        let x = self.difference(left, 0)?;
        let y = self.difference(right, 0)?;
        let proof = self.a.applications(
            self.r.exclude,
            &[
                left, x.pos, x.neg, right, y.pos, y.neg, x.proof, y.proof, proof,
            ],
        )?;
        let lhs = self.plus(y.pos, x.neg)?;
        Ok(Bound {
            left: self.plus(lhs, self.one)?,
            right: self.plus(x.pos, y.neg)?,
            proof,
        })
    }

    fn lower(&mut self, int: bool, left: Id, right: Id, proof: Id) -> Result<Bound> {
        if !int {
            return Ok(Bound { left, right, proof });
        }
        let x = self.difference(left, 0)?;
        let y = self.difference(right, 0)?;
        self.lower_pair(x, y, proof)
    }

    fn lower_pair(&mut self, x: Difference, y: Difference, proof: Id) -> Result<Bound> {
        let (left, right) = (x.value, y.value);
        let proof = self.a.applications(
            self.r.lower,
            &[
                left, x.pos, x.neg, right, y.pos, y.neg, x.proof, y.proof, proof,
            ],
        )?;
        Ok(Bound {
            left: self.plus(x.pos, y.neg)?,
            right: self.plus(y.pos, x.neg)?,
            proof,
        })
    }

    fn prove(&mut self, int: bool, left: Id, right: Id, bounds: &[Bound]) -> Result<Id> {
        self.atoms.clear();
        self.divisions.clear();
        if !int {
            return self.prove_nat(left, right, bounds);
        }
        let x = self.difference(left, 0)?;
        let y = self.difference(right, 0)?;
        let p = self.plus(x.pos, y.neg)?;
        let q = self.plus(y.pos, x.neg)?;
        let h = self.prove_nat(p, q, bounds)?;
        self.a.applications(
            self.r.lift,
            &[left, x.pos, x.neg, right, y.pos, y.neg, x.proof, y.proof, h],
        )
    }

    fn coefficients(&mut self, t: Id, k: i128, row: &mut [i128], depth: usize) -> Result<()> {
        self.a.tick()?;
        if depth >= 64 {
            bail!(mismatch("omega expression too deep"))
        }
        if k == 0 {
            return Ok(());
        }
        let t = self.a.root(t)?;
        let overflow = || mismatch("omega coefficient overflow");
        if let Some(n) = self.a.small_literal(t)? {
            row[0] = row[0]
                .checked_add(k.checked_mul(i128::from(n)).ok_or_else(overflow)?)
                .ok_or_else(overflow)?;
            return Ok(());
        }
        if let Some((op, x, y)) = self.a.nat_binop(t)? {
            if self.a.global("Nat.add").ok() == Some(op) {
                self.coefficients(x, k, row, depth + 1)?;
                return self.coefficients(y, k, row, depth + 1);
            }
            if self.a.global("Nat.mul").ok() == Some(op) {
                for (n, arg) in [(x, y), (y, x)] {
                    if let Some(n) = self.a.small_literal(n)? {
                        return self.coefficients(
                            arg,
                            k.checked_mul(i128::from(n)).ok_or_else(overflow)?,
                            row,
                            depth + 1,
                        );
                    }
                }
            }
            if self.a.global("Nat.div").ok() == Some(op)
                || self.a.global("Nat.mod").ok() == Some(op)
            {
                let mut known = false;
                for &(m, n) in &self.divisions {
                    if self.a.identical(m, x)? && self.a.identical(n, y)? {
                        known = true;
                        break;
                    }
                }
                if !known {
                    self.divisions.push((x, y));
                }
            }
        }
        for (i, &atom) in self.atoms.iter().enumerate() {
            if self.a.identical(atom, t)? {
                row[i + 1] = row[i + 1].checked_add(k).ok_or_else(overflow)?;
                return Ok(());
            }
        }
        if self.atoms.len() >= 64 {
            bail!(mismatch("omega exceeds 64 atoms"))
        }
        self.atoms.push(t);
        row[self.atoms.len()] = k;
        Ok(())
    }

    fn division(&mut self, x: Id, y: Id, bounds: &mut Vec<Bound>) -> Result<()> {
        let q = self.call("Nat.div", &[x, y])?;
        let rem = self.call("Nat.mod", &[x, y])?;
        let multiple = self.times(y, q)?;
        let total = self.plus(multiple, rem)?;
        let eq = self.a.applications(self.r.div_add_mod, &[x, y])?;
        bounds.push(Bound {
            left: total,
            right: x,
            proof: self.a.applications(self.r.nat_le, &[total, x, eq])?,
        });
        bounds.push(Bound {
            left: x,
            right: total,
            proof: self.a.applications(self.r.nat_ge, &[total, x, eq])?,
        });
        let mut pos = None;
        if let Some(n) = self.a.small_literal(y)?
            && n > 0
        {
            let prev = self.nat(n - 1)?;
            pos = Some(self.a.applications(self.r.zero_lt_succ, &[prev])?);
        } else {
            for b in bounds.iter() {
                if self.a.identical(b.right, y)?
                    && (self.a.identical(b.left, self.one)?
                        || matches!(self.a.nat_binop(b.left)?, Some((op,l,r)) if self.a.global("Nat.add").ok()==Some(op) && self.a.zero(l)? && self.a.identical(r,self.one)?))
                {
                    pos = Some(b.proof);
                    break;
                }
            }
        }
        if let Some(h) = pos {
            let proof = self.a.applications(self.r.mod_lt, &[x, y, h])?;
            bounds.push(Bound {
                left: self.plus(rem, self.one)?,
                right: y,
                proof,
            });
        }
        Ok(())
    }

    fn integer_rows(&mut self, bounds: &mut Vec<Bound>) -> Result<Vec<Vec<i128>>> {
        let mut matrix = Vec::new();
        let mut div = 0;
        loop {
            while matrix.len() < bounds.len() {
                if bounds.len() > 128 {
                    bail!(mismatch("omega exceeds 128 bounds"))
                }
                let b = bounds[matrix.len()];
                let mut row = vec![0; 65];
                self.coefficients(b.left, 1, &mut row, 0)?;
                self.coefficients(b.right, -1, &mut row, 0)?;
                matrix.push(row);
            }
            let Some(&(m, n)) = self.divisions.get(div) else {
                break;
            };
            self.division(m, n, bounds)?;
            div += 1;
        }
        Ok(matrix)
    }

    fn nonnegative(
        &mut self,
        bounds: &mut Vec<Bound>,
        matrix: &mut Vec<Vec<i128>>,
        start: usize,
    ) -> Result<()> {
        if self.expand_products && bounds.len() + self.atoms.len() - start > 128 {
            bail!(mismatch(
                "more than 128 bounds after polynomial normalization"
            ));
        }
        for (i, &v) in self.atoms.iter().enumerate().skip(start) {
            let proof = self.a.applications(self.r.zero_le, &[v])?;
            bounds.push(Bound {
                left: self.zero,
                right: v,
                proof,
            });
            let mut row = vec![0; 65];
            row[i + 1] = -1;
            matrix.push(row);
        }
        Ok(())
    }

    fn prove_nat(&mut self, x: Id, y: Id, input: &[Bound]) -> Result<Id> {
        let mut bounds = input.to_vec();
        bounds.extend_from_slice(&self.links);
        if let Some(rule) = self.square_nonneg
            && let Some(signed) = &self.signed
            && !signed.squares.is_empty()
        {
            let squares = signed.squares.clone();
            let zero = self.call("Int.ofNat", &[self.zero])?;
            let z = self.difference(zero, 0)?;
            for (base, square) in squares {
                let h = self.a.applications(rule, &[base])?;
                bounds.push(self.lower_pair(z, square, h)?);
            }
        }
        let other = self.plus(y, self.one)?;
        let domain = self.call("Nat.le", &[other, x])?;
        let hypothesis = self.a.push(Part::Bound(0))?;
        bounds.push(Bound {
            left: other,
            right: x,
            proof: hypothesis,
        });
        let mut basis = monomials::Basis::default();
        let mut matrix = if self.expand_products {
            basis.rows(self, &bounds)?
        } else {
            self.integer_rows(&mut bounds)?
        };
        self.nonnegative(&mut bounds, &mut matrix, 0)?;
        let mut cuts = crate::vc::derive(&matrix);
        if cuts.is_none() && !self.equations.is_empty() {
            let start = self.atoms.len();
            if basis.rewrite_products(self, &mut bounds, &mut matrix)? {
                self.nonnegative(&mut bounds, &mut matrix, start)?;
                cuts = crate::vc::derive(&matrix);
            }
        }
        let cuts = cuts.ok_or_else(|| {
            mismatch(if self.expand_products {
                "no contradiction after polynomial normalization"
            } else {
                "omega found no integer contradiction"
            })
        })?;
        for (i, cut) in cuts.iter().enumerate() {
            let mut total = None;
            for &(j, k) in &cut.terms {
                let mut b = bounds[j];
                if k != 1 {
                    let c = self.nat(k)?;
                    b = Bound {
                        proof: self
                            .a
                            .applications(self.r.scale, &[b.left, b.right, c, b.proof])?,
                        left: self.times(c, b.left)?,
                        right: self.times(c, b.right)?,
                    };
                }
                if let Some(Bound {
                    left: l,
                    right: r,
                    proof: h,
                }) = total
                {
                    b = Bound {
                        proof: self
                            .a
                            .applications(self.r.sum, &[l, r, b.left, b.right, h, b.proof])?,
                        left: self.plus(l, b.left)?,
                        right: self.plus(r, b.right)?,
                    };
                }
                total = Some(b);
            }
            let b = total.context("missing omega parent")?;
            let next = if i + 1 == cuts.len() {
                let slack = u64::try_from(cut.row[0] - 1)
                    .map_err(|_| mismatch("invalid omega contradiction"))?;
                let proof = self.balance(self.one, self.zero, b, slack)?;
                Bound {
                    left: self.one,
                    right: self.zero,
                    proof,
                }
            } else {
                let l = self.side(&cut.row, true)?;
                let r = self.side(&cut.row, false)?;
                let proof = if cut.factor == 1 {
                    self.balance(l, r, b, 0)?
                } else {
                    let d = self.nat(cut.factor)?;
                    let dl = self.times(d, l)?;
                    let left = self.plus(dl, self.one)?;
                    let succ = self.plus(r, self.one)?;
                    let right = self.times(d, succ)?;
                    let h = self.balance(left, right, b, cut.factor - 1 - cut.excess)?;
                    self.a.applications(self.r.round, &[d, l, r, h])?
                };
                Bound {
                    left: l,
                    right: r,
                    proof,
                }
            };
            bounds.push(next);
        }
        let proof = bounds.last().context("missing omega conclusion")?.proof;
        let lambda = self.a.push(Part::Lambda(domain, proof))?;
        self.a.applications(self.r.contradiction, &[x, y, lambda])
    }

    fn side(&mut self, row: &[i128], sign: bool) -> Result<Id> {
        let mut result = None;
        for (i, &c) in row.iter().enumerate() {
            if c == 0 || (c > 0) != sign {
                continue;
            }
            let k = u64::try_from(c.unsigned_abs()).map_err(|_| mismatch("omega row overflow"))?;
            let term = if i == 0 {
                self.nat(k)?
            } else {
                let x = self.atoms[i - 1];
                if k == 1 {
                    x
                } else {
                    let n = self.nat(k)?;
                    self.times(n, x)?
                }
            };
            result = Some(if let Some(prev) = result {
                self.plus(prev, term)?
            } else {
                term
            });
        }
        Ok(result.unwrap_or(self.zero))
    }

    fn balance(&mut self, x: Id, y: Id, b: Bound, slack: u64) -> Result<Id> {
        let s = self.nat(slack)?;
        let ar = self.plus(x, b.right)?;
        let lhs = self.plus(ar, s)?;
        let rhs = self.plus(y, b.left)?;
        let mut polynomial = Polynomial::new(self.a, self.poly)?;
        // Monomials must expand again here. Only omega uses opaque atoms.
        if !self.expand_products {
            polynomial.atoms.clone_from(&self.atoms);
        } else if let Some(signed) = &self.signed {
            polynomial.atoms.clone_from(&signed.projections);
        }
        let eq = polynomial.equate(lhs, rhs)?;
        self.a
            .applications(self.r.balance, &[x, y, b.left, b.right, s, b.proof, eq])
    }
}
