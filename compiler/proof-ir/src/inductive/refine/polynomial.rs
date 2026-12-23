//! Proof-producing normalization for the natural number semiring.
//! Every recursive result includes an equality from the input to its
//! canonical Horner form. Only ordinary proof terms leave the refiner.
use super::*;
use std::collections::HashMap;

mod linear;
mod omega;
mod signed;
mod sos;
mod sparse;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Form {
    Constant(u64),
    // x * coefficient + tail, with x the earliest local in the polynomial.
    // The coefficient can contain x again. The tail cannot.
    Horner(Id, Key, Key),
}

type Key = usize;
type Certified = (Key, Id);

struct Node {
    form: Form,
    term: Id,
    height: usize,
}

struct Polynomial<'a, 'b> {
    a: &'a mut Attempt<'b>,
    atoms: Vec<Id>,
    nodes: Vec<Node>,
    index: HashMap<Form, Key>,
    normalized: HashMap<Id, Certified>,
    add: Id,
    mul: Id,
    refl: Id,
    symm: Id,
    trans: Id,
    add_right: Id,
    add_pair: Id,
    distribute: Id,
    eval_add: Id,
    eval_mul: Id,
    mul_comm: Option<Id>,
}

fn mismatch(message: &str) -> Mismatch {
    Mismatch(message.into())
}

impl Attempt<'_> {
    pub(super) fn normalize_nat(&mut self, rules: &[&str]) -> Result<()> {
        let (slot, target) = self.goals.pop().context("missing proof goal")?;
        let (ty, x, y) = self
            .equality_parts(target)?
            .ok_or_else(|| mismatch("expected a Nat or Int equality"))?;
        let proof = if self.natural_type(ty)? {
            // Preserve the five- and six-lemma Nat-only interface.
            let nat = if rules.len() == 6 + signed::RULES {
                &rules[..6]
            } else {
                rules
            };
            Polynomial::new(self, nat)?.equate(x, y)?
        } else if self.named_leaf(ty, "Int")? {
            signed::equate(self, rules, x, y)?
        } else {
            bail!(mismatch("expected a Nat or Int equality"));
        };
        self.assign(slot, proof)
    }

    fn natural_type(&mut self, t: Id) -> Result<bool> {
        let t = self.root(t)?;
        Ok(matches!(self.parts[t], Part::Leaf(id) if self.same_leaf(id, self.nat)))
    }

    fn named_term(&mut self, path: &str) -> Result<Id> {
        let name = self.global(path)?;
        ensure!(
            self.b.declarations.contains_key(&name),
            "missing declaration {path}"
        );
        self.leaf(Expr::Const(name, Box::new([])))
    }

    fn nat_binop(&mut self, t: Id) -> Result<Option<(NameId, Id, Id)>> {
        if let Some((f, y)) = self.application(t)?
            && let Some((op, x)) = self.application(f)?
            && let op = self.root(op)?
            && let Part::Leaf(i) = self.parts[op]
            && let Expr::Const(name, _) = self.b.exprs[i.0]
        {
            return Ok(Some((name, x, y)));
        }
        Ok(None)
    }
}

impl<'a, 'b> Polynomial<'a, 'b> {
    fn new(a: &'a mut Attempt<'b>, rules: &[&str]) -> Result<Self> {
        let [
            add_right,
            add_pair,
            distribute,
            eval_add,
            eval_mul,
            extra @ ..,
        ] = rules
        else {
            bail!(mismatch(
                "expected five polynomial lemmas and optional mul_comm"
            ));
        };
        // Existing five-rule callers resolve the built-in only on a product swap.
        let mul_comm = match extra {
            [] => None,
            [rule] => Some(a.named_term(rule)?),
            _ => bail!(mismatch("expected at most one mul_comm lemma")),
        };
        let nat = a.push(Part::Leaf(a.nat))?;
        let mut equality = |name| {
            let op = a.b.exists_const(name)?;
            let f = a.push(Part::Leaf(op))?;
            a.push(Part::App(f, nat))
        };
        Ok(Self {
            refl: equality("Eq.refl")?,
            symm: equality("Eq.symm")?,
            trans: equality("Eq.trans")?,
            add: a.named_term("Nat.add")?,
            mul: a.named_term("Nat.mul")?,
            add_right: a.named_term(add_right)?,
            add_pair: a.named_term(add_pair)?,
            distribute: a.named_term(distribute)?,
            eval_add: a.named_term(eval_add)?,
            eval_mul: a.named_term(eval_mul)?,
            mul_comm,
            a,
            atoms: vec![],
            nodes: vec![],
            index: HashMap::new(),
            normalized: HashMap::new(),
        })
    }

    fn intern(&mut self, form: Form) -> Result<Key> {
        self.a.tick()?;
        if let Some(&key) = self.index.get(&form) {
            return Ok(key);
        }
        let (term, height) = match form {
            Form::Constant(n) => (self.a.leaf(Expr::Nat(n.to_string().into()))?, 0),
            Form::Horner(x, p, q) => {
                let height = 1 + self.nodes[p].height.max(self.nodes[q].height);
                if height > 24 {
                    bail!(mismatch(
                        "polynomial exceeds 24 nested factors or variables"
                    ));
                }
                let m = self.a.applications(self.mul, &[x, self.term(p)])?;
                (self.a.applications(self.add, &[m, self.term(q)])?, height)
            }
        };
        let key = self.nodes.len();
        self.index.insert(form, key);
        self.nodes.push(Node { form, term, height });
        Ok(key)
    }

    fn term(&self, k: Key) -> Id {
        self.nodes[k].term
    }

    fn variable(&self, k: Key) -> usize {
        match self.nodes[k].form {
            Form::Constant(_) => usize::MAX,
            Form::Horner(x, ..) => x,
        }
    }

    // Literal computation and identities such as x + 0 reduce by definition.
    // The kernel checks that reflexivity really has the requested endpoints.
    fn reflexive(&mut self, key: Key) -> Result<Certified> {
        let proof = self.a.push(Part::App(self.refl, self.term(key)))?;
        Ok((key, proof))
    }

    fn constant(&mut self, n: u64) -> Result<Certified> {
        let key = self.intern(Form::Constant(n))?;
        self.reflexive(key)
    }

    fn equate(&mut self, x: Id, y: Id) -> Result<Id> {
        let (l, left) = self.normalize(x, 0)?;
        let (r, right) = self.normalize(y, 0)?;
        if l != r {
            bail!(mismatch("polynomial normal forms differ"));
        }
        let middle = self.term(l);
        let back = self.a.applications(self.symm, &[y, middle, right])?;
        self.a.applications(self.trans, &[x, middle, y, left, back])
    }

    fn normalize(&mut self, t: Id, depth: usize) -> Result<Certified> {
        self.a.tick()?;
        ensure!(depth < 64, "proof simplification depth limit exceeded");
        let t = self.a.root(t)?;
        // The two parts of a signed product share their factors. Reuse
        // the proof for the exact subterm, including in repeated powers.
        if self.atoms.is_empty() {
            return self.normalize_term(t, depth);
        }
        if let Some(&known) = self.normalized.get(&t) {
            return Ok(known);
        }
        let result = self.normalize_term(t, depth)?;
        self.normalized.insert(t, result);
        Ok(result)
    }

    fn normalize_term(&mut self, t: Id, depth: usize) -> Result<Certified> {
        if let Some(n) = self.a.small_literal(t)? {
            return self.constant(n);
        }
        // Integer elimination also uses exact Nat projections, divisions
        // and remainders as opaque variables. Equality is structural.
        let mut atom = None;
        for &x in &self.atoms {
            if self.a.identical(x, t)? {
                atom = Some(x);
                break;
            }
        }
        if atom.is_some()
            || matches!(self.a.parts[t], Part::Local(i)
            if self.a.same_leaf(self.a.telescope[i].1, self.a.nat))
        {
            let t = atom.unwrap_or(t);
            let one = self.intern(Form::Constant(1))?;
            let zero = self.intern(Form::Constant(0))?;
            let k = self.intern(Form::Horner(t, one, zero))?;
            let rule = self.a.named_term("Nat.mul_one")?;
            let proof = self.a.push(Part::App(rule, t))?;
            let h = self.a.applications(self.symm, &[self.term(k), t, proof])?;
            return Ok((k, h));
        }
        if let Some((op, x, y)) = self.a.nat_binop(t)? {
            if op == self.a.global("Nat.add")? || op == self.a.global("Nat.mul")? {
                let lhs = self.normalize(x, depth + 1)?;
                let rhs = self.normalize(y, depth + 1)?;
                return self.combine(op == self.a.global("Nat.mul")?, x, y, lhs, rhs);
            }
            if self.a.global("Nat.pow").ok() == Some(op) {
                let n = self
                    .a
                    .small_literal(y)?
                    .filter(|n| *n <= 8)
                    .ok_or_else(|| mismatch("expected a literal exponent from 0 to 8"))?;
                let factor = self.normalize(x, depth + 1)?;
                let mut power = self.constant(1)?;
                let mut base = self.term(power.0);
                for _ in 0..n {
                    power = self.combine(true, base, x, power, factor)?;
                    base = self.a.applications(self.mul, &[base, x])?;
                }
                return Ok(power);
            }
        }
        if let Some((f, x)) = self.a.application(t)?
            && self.a.is_succ(f)?
        {
            let prior = self.normalize(x, depth + 1)?;
            let one = self.constant(1)?;
            return self.combine(false, x, self.term(one.0), prior, one);
        }
        if self.a.zero(t)? {
            return self.constant(0);
        }
        bail!(mismatch("expected a Nat polynomial in local variables"))
    }

    fn combine(
        &mut self,
        product: bool,
        x: Id,
        y: Id,
        (a, pa): Certified,
        (b, pb): Certified,
    ) -> Result<Certified> {
        let (result, proof) = self.binary(product, a, b)?;
        let op = if product {
            self.eval_mul
        } else {
            self.eval_add
        };
        let args = [
            x,
            y,
            self.term(a),
            self.term(b),
            self.term(result),
            pa,
            pb,
            proof,
        ];
        Ok((result, self.a.applications(op, &args)?))
    }

    fn binary(&mut self, product: bool, left: Key, right: Key) -> Result<Certified> {
        self.a.tick()?;
        let (l, r) = (self.term(left), self.term(right));
        if self.variable(left) > self.variable(right) {
            let (key, p) = self.binary(product, right, left)?;
            let op = if product { self.mul } else { self.add };
            let comm = match (product, self.mul_comm) {
                (true, Some(rule)) => rule,
                (true, None) => self.a.named_term("Nat.mul_comm")?,
                (false, _) => self.a.named_term("Nat.add_comm")?,
            };
            let xy = self.a.applications(op, &[l, r])?;
            let yx = self.a.applications(op, &[r, l])?;
            let swap = self.a.applications(comm, &[l, r])?;
            let h = self
                .a
                .applications(self.trans, &[xy, yx, self.term(key), swap, p])?;
            return Ok((key, h));
        }
        let (first, second) = (self.nodes[left].form, self.nodes[right].form);
        if let (Form::Constant(a), Form::Constant(b)) = (first, second) {
            let n = if product {
                a.checked_mul(b)
            } else {
                a.checked_add(b)
            };
            return self.constant(n.ok_or_else(|| mismatch("polynomial coefficient exceeds u64"))?);
        }
        if matches!(second, Form::Constant(0)) {
            return self.reflexive(if product { right } else { left });
        }
        let Form::Horner(x, a, b) = first else {
            unreachable!()
        };
        if product {
            if matches!(second, Form::Constant(1)) {
                let rule = self.a.named_term("Nat.mul_one")?;
                return Ok((left, self.a.push(Part::App(rule, l))?));
            }
            let (p, head) = self.binary(true, a, right)?;
            let (q, tail) = self.binary(true, b, right)?;
            let zero = self.intern(Form::Constant(0))?;
            let term = self.intern(Form::Horner(x, p, zero))?;
            let (result, merge) = self.binary(false, term, q)?;
            let args = [
                x,
                self.term(a),
                self.term(b),
                r,
                self.term(p),
                self.term(q),
                self.term(result),
                head,
                tail,
                merge,
            ];
            return Ok((result, self.a.applications(self.distribute, &args)?));
        }
        if let Form::Horner(y, c, d) = second
            && x == y
        {
            let (p, heads) = self.binary(false, a, c)?;
            let (q, tails) = self.binary(false, b, d)?;
            let result = self.intern(Form::Horner(x, p, q))?;
            let args = [
                x,
                self.term(a),
                self.term(b),
                self.term(c),
                self.term(d),
                self.term(p),
                self.term(q),
                heads,
                tails,
            ];
            return Ok((result, self.a.applications(self.add_pair, &args)?));
        }
        let (s, tail) = self.binary(false, b, right)?;
        let result = self.intern(Form::Horner(x, a, s))?;
        let args = [x, self.term(a), self.term(b), r, self.term(s), tail];
        Ok((result, self.a.applications(self.add_right, &args)?))
    }
}
