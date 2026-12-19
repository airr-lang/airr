//! Pointwise equality of two histograms with a common base. A transfer
//! subtracts the old value's indicator and adds the new one. Move negative
//! terms across the equality. The base cancels even for unknown histograms.
//! Prove the resulting natural sum equality for EVERY weight Nat -> Nat.
//! In particular, assign distinct codes to the finitely many integer values
//! and use the indicator of any one key. No order or arithmetic on codes
//! is assumed. The only other operation on codes is index equality.
use super::*;
use crate::{Binder, BinderInfo, Declaration, Expr, ExprId, Kind, Name, NameId, Pending};
use indexmap::IndexMap;

// Follow only top-level SSA aliases of the arrays. Do not unfold
// arbitrary subtrees or let shared definitions grow exponentially.
fn changes<'a>(
    vc: &'a Conditions,
    mut x: &'a V,
    add: &mut Vec<V>,
    sub: &mut Vec<V>,
) -> Option<&'a V> {
    for _ in 0..32 {
        match x.node() {
            Var(i, _) if vc.bindings[*i].value.is_some() => {
                x = vc.bindings[*i].value.as_ref()?;
            }
            Transfer(base, old, new) if add.len() < 2 => {
                add.push(new.clone());
                sub.push(old.clone());
                x = base;
            }
            _ => return Some(x),
        }
    }
    None
}

struct Terms {
    env: Pending,
    atoms: IndexMap<V, ExprId>,
    nat: ExprId,
    generate: bool,
}

#[derive(Clone, Copy)]
struct Point {
    term: ExprId,
    key: ExprId,
    proof: ExprId,
}

impl Terms {
    fn node(&mut self, expr: Expr) -> ExprId {
        let id = ExprId(self.env.exprs.len());
        self.env.exprs.push(expr);
        id
    }

    fn apply(&mut self, name: &str, args: &[ExprId]) -> ExprId {
        let id = self.env.find(name).expect("bundled count declaration").name;
        let mut f = self.node(Expr::Const(id, Box::new([])));
        for &arg in args {
            f = self.node(Expr::App(f, arg));
        }
        f
    }

    fn atom(&mut self, v: &V) -> ExprId {
        // The weight function occupies index zero.
        if let Some(&id) = self.atoms.get(v) {
            return id;
        }
        let id = self.node(Expr::BVar(self.atoms.len() as u64 + 1));
        self.atoms.insert(v.clone(), id);
        id
    }

    fn point(&mut self, value: &V) -> Point {
        if let Read(array, j) = value.node()
            && let Write(base, i, new) = array.node()
            && *new == base.read(j)
        {
            let (i, j, x) = (self.atom(i), self.atom(j), self.atom(new));
            // Keep the conditional read in the expected type. It is the
            // candidate that must prove both outcomes agree.
            let term = self.apply("Sequence.selectAfter", &[self.nat, i, j, x, x]);
            let proof = if self.generate {
                self.apply("Sequence.unchanged", &[i, j, x])
            } else {
                term
            };
            Point {
                term,
                key: x,
                proof,
            }
        } else {
            let x = self.atom(value);
            let proof = if self.generate {
                self.apply("Sequence.same", &[x])
            } else {
                x
            };
            Point {
                term: x,
                key: x,
                proof,
            }
        }
    }

    fn equal(&mut self, a: Point, b: Point) -> Option<ExprId> {
        if a.key != b.key {
            return None;
        }
        Some(self.apply("Sequence.join", &[a.term, b.term, a.key, a.proof, b.proof]))
    }

    fn bind(&mut self, domain: ExprId, body: ExprId, lambda: bool) -> ExprId {
        let b = Binder {
            name: NameId(0),
            info: BinderInfo::Default,
            domain,
            body,
        };
        self.node(if lambda {
            Expr::Lam(b)
        } else {
            Expr::Forall(b)
        })
    }

    fn close(mut self, [a, b, c, d]: [Point; 4], source: [u8; 32]) -> Option<Pending> {
        // Abstracting the atoms alone would make swaps on different arrays
        // alpha-equivalent. Index the arbitrary weight by the concrete VC.
        // Every weight is still possible (take a constant family).
        let mut w = self.node(Expr::BVar(0));
        let mut weight = self.bind(self.nat, self.nat, false);
        for part in source.chunks_exact(16) {
            let n = u128::from_be_bytes(part.try_into().ok()?);
            let tag = self.node(Expr::Nat(n.to_string().into()));
            w = self.node(Expr::App(w, tag));
            weight = self.bind(self.nat, weight, false);
        }
        let args = [w, a.term, b.term, c.term, d.term];
        let mut ty = self.apply("Sequence.balanced", &args);
        let mut proof = if self.generate {
            let (rule, left, right) = if a.key == c.key {
                ("Sequence.parallel", c, d)
            } else {
                ("Sequence.crossed", d, c)
            };
            let p = self.equal(a, left)?;
            let q = self.equal(b, right)?;
            Some(self.apply(rule, &[w, a.term, b.term, c.term, d.term, p, q]))
        } else {
            None
        };
        for domain in std::iter::once(weight).chain(std::iter::repeat_n(self.nat, self.atoms.len()))
        {
            ty = self.bind(domain, ty, false);
            proof = proof.map(|p| self.bind(domain, p, true));
        }
        let (id, fresh) = self
            .env
            .names
            .insert_full(Name::Str(NameId(0), "vc".into()));
        if !fresh {
            return None;
        }
        let name = NameId(id);
        self.env.declarations.insert(
            name,
            Declaration {
                name,
                line: 1,
                level_params: vec![],
                ty,
                kind: Kind::Theorem {
                    all: vec![name],
                    value: proof.unwrap_or(ty),
                },
            },
        );
        Some(self.env)
    }
}

pub(super) fn target(
    vc: &Conditions,
    scope: usize,
    lhs: &V,
    rhs: &V,
    generate: bool,
) -> Option<Pending> {
    let (mut left, mut right) = (vec![], vec![]);
    let a = changes(vc, lhs, &mut left, &mut right)?;
    let b = changes(vc, rhs, &mut right, &mut left)?;
    if a != b || left.len() != 2 {
        return None;
    }
    let mut env = contracts::fresh(contracts::counts().ok()?);
    let nat = ExprId(env.exprs.len());
    env.exprs
        .push(Expr::Const(env.find("Nat")?.name, Box::new([])));
    let mut terms = Terms {
        env,
        atoms: IndexMap::new(),
        nat,
        generate,
    };
    let points = [&left[0], &left[1], &right[0], &right[1]].map(|x| terms.point(x));
    use sha2::{Digest, Sha256};
    // Include SSA definitions in scope, since the same variable number can
    // denote another array or index on replay. Never expand shared aliases.
    let mut source = Sha256::new();
    serde_json::to_writer(&mut source, &(&vc.bindings[..scope], lhs, rhs)).ok()?;
    terms.close(points, source.finalize().into())
}
