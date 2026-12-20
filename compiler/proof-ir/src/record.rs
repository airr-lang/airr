//! Canonical fields shared by the structural digest and the v1 serializer.
//! A reference is either a child SHA-256 or a module-local table index.
//! No Rust discriminant, address or source location enters a digest.
use crate::*;

#[derive(Default)]
pub(crate) struct Hashes {
    pub ignore_binder_names: bool,
    pub names: Vec<Digest>,
    pub levels: Vec<Digest>,
    pub exprs: Vec<Digest>,
    pub selected: Option<IndexSet<ExprId>>,
}

#[derive(Default)]
pub(crate) struct Record(pub Vec<u8>);

pub(crate) enum Refs<'a> {
    Content(&'a Hashes),
    #[cfg(feature = "files")]
    File(&'a [usize]),
    #[cfg(feature = "files")]
    Subset {
        names: &'a IndexSet<NameId>,
        levels: &'a IndexSet<LevelId>,
        exprs: &'a IndexSet<ExprId>,
    },
}

impl Record {
    pub fn tag(&mut self, tag: u8) {
        self.0.push(tag);
    }
    pub fn number(&mut self, n: u64) {
        self.0.extend(n.to_le_bytes());
    }
    pub fn count(&mut self, n: usize) {
        self.number(n as u64);
    }
    pub fn text(&mut self, s: &str) {
        self.count(s.len());
        self.0.extend(s.as_bytes());
    }
    pub fn digest(&mut self, d: &Digest) {
        self.0.extend(d);
    }

    pub fn name(&mut self, refs: &Refs, n: NameId) {
        match refs {
            Refs::Content(h) => self.digest(&h.names[n.0]),
            #[cfg(feature = "files")]
            Refs::File(_) => self.count(n.0),
            #[cfg(feature = "files")]
            Refs::Subset { names, .. } => self.count(names.get_index_of(&n).unwrap()),
        }
    }

    pub fn names(&mut self, refs: &Refs, ns: &[NameId]) {
        self.count(ns.len());
        for &n in ns {
            self.name(refs, n);
        }
    }

    fn level(&mut self, refs: &Refs, l: LevelId) {
        match refs {
            Refs::Content(h) => self.digest(&h.levels[l.0]),
            #[cfg(feature = "files")]
            Refs::File(_) => self.count(l.0),
            #[cfg(feature = "files")]
            Refs::Subset { levels, .. } => self.count(levels.get_index_of(&l).unwrap()),
        }
    }

    fn expr(&mut self, refs: &Refs, e: ExprId) {
        match refs {
            Refs::Content(h) => {
                let i = h
                    .selected
                    .as_ref()
                    .map_or(e.0, |ids| ids.get_index_of(&e).unwrap());
                self.digest(&h.exprs[i]);
            }
            #[cfg(feature = "files")]
            Refs::File(map) => self.count(map[e.0]),
            #[cfg(feature = "files")]
            Refs::Subset { exprs, .. } => self.count(exprs.get_index_of(&e).unwrap()),
        }
    }

    pub fn write_name(&mut self, refs: &Refs, n: &Name) {
        match n {
            Name::Anonymous => self.tag(0),
            Name::Str(p, s) => {
                self.tag(1);
                self.name(refs, *p);
                self.text(s);
            }
            Name::Num(p, i) => {
                self.tag(2);
                self.name(refs, *p);
                self.number(*i);
            }
        }
    }

    pub fn write_level(&mut self, refs: &Refs, l: &Level) {
        match *l {
            Level::Zero => self.tag(0),
            Level::Succ(u) => {
                self.tag(1);
                self.level(refs, u);
            }
            Level::Max(u, v) | Level::IMax(u, v) => {
                self.tag(if matches!(l, Level::Max(..)) { 2 } else { 3 });
                self.level(refs, u);
                self.level(refs, v);
            }
            Level::Param(n) => {
                self.tag(4);
                self.name(refs, n);
            }
        }
    }

    pub fn write_expr(&mut self, refs: &Refs, e: &Expr) {
        let binder = |name| match refs {
            Refs::Content(h) if h.ignore_binder_names => NameId(0),
            _ => name,
        };
        match *e {
            Expr::BVar(i) => {
                self.tag(1);
                self.number(i);
            }
            Expr::Sort(u) => {
                self.tag(2);
                self.level(refs, u);
            }
            Expr::Const(n, ref us) => {
                self.tag(3);
                self.name(refs, n);
                self.count(us.len());
                for &u in us {
                    self.level(refs, u);
                }
            }
            Expr::App(f, x) => {
                self.tag(4);
                self.expr(refs, f);
                self.expr(refs, x);
            }
            Expr::Lam(ref b) | Expr::Forall(ref b) => {
                self.tag(if matches!(e, Expr::Lam(_)) { 5 } else { 6 });
                self.name(refs, binder(b.name));
                self.tag(match b.info {
                    BinderInfo::Default => 0,
                    BinderInfo::Implicit => 1,
                    BinderInfo::StrictImplicit => 2,
                    BinderInfo::InstImplicit => 3,
                });
                self.expr(refs, b.domain);
                self.expr(refs, b.body);
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => {
                self.tag(7);
                self.name(refs, binder(name));
                for x in [ty, value, body] {
                    self.expr(refs, x);
                }
            }
            Expr::Proj {
                type_name,
                index,
                value,
            } => {
                self.tag(8);
                self.name(refs, type_name);
                self.number(index);
                self.expr(refs, value);
            }
            Expr::Nat(ref s) => {
                self.tag(9);
                self.text(s);
            }
            Expr::Str(ref s) => {
                self.tag(10);
                self.text(s);
            }
        }
    }

    pub fn signature(&mut self, refs: &Refs, d: &Declaration) {
        self.tag(d.kind.tag());
        self.name(refs, d.name);
        self.names(refs, &d.level_params);
        self.expr(refs, d.ty);
    }

    pub fn body(&mut self, refs: &Refs, k: &Kind) {
        match k {
            Kind::Axiom { is_unsafe } => self.tag(u8::from(*is_unsafe)),
            Kind::Definition {
                value,
                hints,
                safety,
                all,
            } => {
                self.expr(refs, *value);
                match hints {
                    Hints::Opaque => self.tag(0),
                    Hints::Abbrev => self.tag(1),
                    Hints::Regular(i) => {
                        self.tag(2);
                        self.number(u64::from(*i));
                    }
                }
                self.tag(match safety {
                    Safety::Safe => 0,
                    Safety::Unchecked => 1,
                    Safety::Partial => 2,
                });
                self.names(refs, all);
            }
            Kind::Opaque {
                value,
                is_unsafe,
                all,
            } => {
                self.expr(refs, *value);
                self.tag(u8::from(*is_unsafe));
                self.names(refs, all);
            }
            Kind::Theorem { value, all } => {
                self.expr(refs, *value);
                self.names(refs, all);
            }
            Kind::Quotient(q) => self.tag(match q {
                QuotKind::Type => 0,
                QuotKind::Ctor => 1,
                QuotKind::Lift => 2,
                QuotKind::Ind => 3,
            }),
            Kind::Inductive {
                num_params,
                num_indices,
                num_nested,
                is_rec,
                is_reflexive,
                is_unsafe,
                all,
                ctors,
            } => {
                for &n in [num_params, num_indices, num_nested] {
                    self.number(n);
                }
                for &b in [is_rec, is_reflexive, is_unsafe] {
                    self.tag(u8::from(b));
                }
                self.names(refs, all);
                self.names(refs, ctors);
            }
            Kind::Constructor {
                induct,
                index,
                num_params,
                num_fields,
                is_unsafe,
            } => {
                self.name(refs, *induct);
                for &n in [index, num_params, num_fields] {
                    self.number(n);
                }
                self.tag(u8::from(*is_unsafe));
            }
            Kind::Recursor {
                num_params,
                num_indices,
                num_motives,
                num_minors,
                k,
                is_unsafe,
                all,
                rules,
            } => {
                for &n in [num_params, num_indices, num_motives, num_minors] {
                    self.number(n);
                }
                self.tag(u8::from(*k));
                self.tag(u8::from(*is_unsafe));
                self.names(refs, all);
                self.count(rules.len());
                for r in rules {
                    self.name(refs, r.ctor);
                    self.number(r.num_fields);
                    self.expr(refs, r.rhs);
                }
            }
        }
    }
}

impl Kind {
    pub(crate) fn tag(&self) -> u8 {
        match self {
            Kind::Axiom { .. } => 1,
            Kind::Definition { .. } => 2,
            Kind::Opaque { .. } => 3,
            Kind::Theorem { .. } => 4,
            Kind::Quotient(_) => 5,
            Kind::Inductive { .. } => 6,
            Kind::Constructor { .. } => 7,
            Kind::Recursor { .. } => 8,
        }
    }
}
