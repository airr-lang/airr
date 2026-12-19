//! List.Perm.{u} {α : Type u} : List α → List α → Prop.
//! A branch's fields determine its constructor, minor premise and reduction
//! rule together. The kernel checks the resulting group independently.
use super::*;
use BinderInfo::{Default, Implicit};

type Telescope = Vec<(NameId, ExprId, BinderInfo)>;

#[derive(Clone, Copy)]
enum Field {
    Element,
    Tail,
    Index,
    Proof(usize, usize),
}

// Proof indices refer to earlier fields of the same constructor.
const BRANCHES: [(&str, &[(&str, Field)]); 4] = {
    use Field::*;
    [
        ("nil", &[]),
        (
            "cons",
            &[
                ("x", Element),
                ("l₁", Index),
                ("l₂", Index),
                ("a", Proof(1, 2)),
            ],
        ),
        ("swap", &[("x", Element), ("y", Element), ("l", Tail)]),
        (
            "trans",
            &[
                ("l₁", Index),
                ("l₂", Index),
                ("l₃", Index),
                ("a", Proof(0, 1)),
                ("a_1", Proof(1, 2)),
            ],
        ),
    ]
};

struct Perm {
    list: ExprId,
    nil: ExprId,
    cons: ExprId,
    perm: ExprId,
    rec: ExprId,
    ctors: [ExprId; 4],
}

impl Builder {
    pub(super) fn list_family(&mut self, permutation: bool) -> Result<()> {
        let list = self.path("List")?;
        if !self.declarations.contains_key(&list) {
            list::list(
                self,
                "List",
                [ListConstructor::Nil("nil"), ListConstructor::Cons("cons")],
            )?;
        }
        let family = self.name(list, "Perm");
        if !permutation || self.declarations.contains_key(&family) {
            return Ok(());
        }
        let rec = self.name(family, "rec");
        let nil = self.name(list, "nil");
        let cons = self.name(list, "cons");
        let ctors = BRANCHES.map(|(label, _)| self.name(family, label));
        let u = self.name(NameId(0), "u");
        let level = self.level(Level::Param(u));
        let mut constant = |name| self.node(Expr::Const(name, Box::new([level])));
        let p = Perm {
            list: constant(list),
            nil: constant(nil),
            cons: constant(cons),
            perm: constant(family),
            rec: constant(rec),
            ctors: ctors.map(constant),
        };

        let universe = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(universe));
        let prop = self.node(Expr::Sort(LevelId(0)));
        let alpha = (self.name(NameId(0), "α"), ty, Implicit);
        let mut indices = vec![alpha];
        p.indices(self, &mut indices, Default);
        let ty = close(self, &indices, prop, false);

        p.major(self, &mut indices);
        let motive_ty = close(self, &indices[1..], prop, false);
        let mut prefix = vec![alpha, (self.name(NameId(0), "motive"), motive_ty, Implicit)];
        let ctor_types: [_; 4] = std::array::from_fn(|i| {
            let mut args = vec![alpha];
            p.fields(self, &mut args, i);
            let [l, r] = p.ends(self, args.len(), 1, i);
            let a = var(self, args.len(), 0);
            let result = self.apply(p.perm, &[a, l, r]);
            close(self, &args, result, false)
        });

        for (i, (name, fields)) in BRANCHES.iter().enumerate() {
            let first = prefix.len();
            let mut args = prefix.clone();
            p.fields(self, &mut args, i);
            for (j, &(_, field)) in fields.iter().enumerate() {
                if let Field::Proof(l, r) = field {
                    let [m, x, y, h] =
                        [1, first + l, first + r, first + j].map(|s| var(self, args.len(), s));
                    let ih = self.apply(m, &[x, y, h]);
                    args.push((NameId(0), ih, Default));
                }
            }
            let len = args.len();
            let [l, r] = p.ends(self, len, first, i);
            let params = std::iter::once(0)
                .chain(first..first + fields.len())
                .map(|s| var(self, len, s))
                .collect::<Vec<_>>();
            let proof = self.apply(p.ctors[i], &params);
            let motive = var(self, len, 1);
            let result = self.apply(motive, &[l, r, proof]);
            let minor = close(self, &args[first..], result, false);
            prefix.push((self.name(NameId(0), name), minor, Default));
        }

        let rules = std::array::from_fn(|i| {
            let first = prefix.len();
            let mut args = prefix.clone();
            p.fields(self, &mut args, i);
            let len = args.len();
            let vars = (0..len).map(|s| var(self, len, s)).collect::<Vec<_>>();
            let mut inputs = vars[first..].to_vec();
            for (j, &(_, field)) in BRANCHES[i].1.iter().enumerate() {
                if let Field::Proof(l, r) = field {
                    let call = self.apply(p.rec, &vars[..first]);
                    inputs.push(
                        self.apply(call, &[vars[first + l], vars[first + r], vars[first + j]]),
                    );
                }
            }
            let body = self.apply(vars[2 + i], &inputs);
            Rule {
                ctor: ctors[i],
                num_fields: (len - first) as u64,
                rhs: close(self, &args, body, true),
            }
        });
        let first = prefix.len();
        p.indices(self, &mut prefix, Implicit);
        p.major(self, &mut prefix);
        let [m, l, r, h] = [1, first, first + 1, first + 2].map(|s| var(self, prefix.len(), s));
        let result = self.apply(m, &[l, r, h]);
        let rec_ty = close(self, &prefix, result, false);
        self.group(Signature {
            family,
            rec,
            universes: vec![u],
            num_params: 1,
            num_indices: 2,
            is_rec: true,
            k: false,
            ty,
            ctor_types,
            motive_universe: None,
            rec_ty,
            rules,
        })
    }
}

fn var(b: &mut Builder, len: usize, slot: usize) -> ExprId {
    b.node(Expr::BVar((len - 1 - slot) as u64))
}

fn close(
    b: &mut Builder,
    args: &[(NameId, ExprId, BinderInfo)],
    mut body: ExprId,
    lambda: bool,
) -> ExprId {
    for &(name, domain, info) in args.iter().rev() {
        body = b.binder(
            name,
            domain,
            body,
            if lambda { Default } else { info },
            lambda,
        );
    }
    body
}

impl Perm {
    fn indices(&self, b: &mut Builder, args: &mut Telescope, info: BinderInfo) {
        for label in ["l₁", "l₂"] {
            let a = var(b, args.len(), 0);
            let list = b.apply(self.list, &[a]);
            args.push((b.name(NameId(0), label), list, info));
        }
    }

    fn major(&self, b: &mut Builder, args: &mut Telescope) {
        let n = args.len();
        let indices = [0, n - 2, n - 1].map(|s| var(b, n, s));
        let perm = b.apply(self.perm, &indices);
        args.push((b.name(NameId(0), "t"), perm, Default));
    }

    fn fields(&self, b: &mut Builder, args: &mut Telescope, i: usize) {
        let first = args.len();
        for &(name, field) in BRANCHES[i].1 {
            let a = var(b, args.len(), 0);
            let domain = match field {
                Field::Element => a,
                Field::Tail | Field::Index => b.apply(self.list, &[a]),
                Field::Proof(l, r) => {
                    let [x, y] = [l, r].map(|s| var(b, args.len(), first + s));
                    b.apply(self.perm, &[a, x, y])
                }
            };
            let info = if matches!(field, Field::Index) {
                Implicit
            } else {
                Default
            };
            args.push((b.name(NameId(0), name), domain, info));
        }
    }

    fn ends(&self, b: &mut Builder, len: usize, first: usize, i: usize) -> [ExprId; 2] {
        let a = var(b, len, 0);
        match i {
            0 => [b.apply(self.nil, &[a]); 2],
            1 => {
                let [x, l, r] = [0, 1, 2].map(|s| var(b, len, first + s));
                [l, r].map(|t| b.apply(self.cons, &[a, x, t]))
            }
            2 => {
                let [x, y, l] = [0, 1, 2].map(|s| var(b, len, first + s));
                [(y, x), (x, y)].map(|(h, k)| {
                    let tail = b.apply(self.cons, &[a, k, l]);
                    b.apply(self.cons, &[a, h, tail])
                })
            }
            3 => [0, 2].map(|s| var(b, len, first + s)),
            _ => unreachable!(),
        }
    }
}
