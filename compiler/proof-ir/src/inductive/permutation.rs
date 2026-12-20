//! Inductive propositions indexed by elements and lists of a fixed type.
//! A branch determines its constructor, minor premise and reduction rule.
//! The kernel checks the resulting group independently.
use super::*;
use BinderInfo::{Default, Implicit};

type Telescope = Vec<(NameId, ExprId, BinderInfo)>;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct ListPredicate {
    pub parameter: String,
    /// Optional fixed relation on elements, supplied before the indices.
    pub relation: Option<String>,
    pub indices: Vec<(String, ListIndexKind)>,
    pub constructors: Vec<ListBranch>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct ListBranch {
    pub name: String,
    pub fields: Vec<(String, ListField)>,
    pub result: Vec<ListIndex>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub enum ListField {
    Element,
    Tail,
    Index,
    /// Slots of earlier fields in the order of the declared indices.
    Proof(Vec<usize>),
    /// Negation of an independently declared list proposition.
    Not {
        family: String,
        args: Vec<usize>,
    },
    /// A quantified implication into the fixed relation. The bound element
    /// occupies the slot immediately after all preceding fields.
    Forall {
        binder: String,
        family: String,
        args: Vec<usize>,
        result: [usize; 2],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub enum ListIndexKind {
    Element,
    List,
}

/// A result index is an element field or a chain of cons cells ending
/// in nil or a list field.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub enum ListIndex {
    Element(usize),
    List {
        heads: Vec<usize>,
        tail: Option<usize>,
    },
}

fn permutation() -> ListPredicate {
    use ListField::*;
    let branch = |name: &str, fields: Vec<(&str, ListField)>, result| ListBranch {
        name: name.into(),
        fields: fields.into_iter().map(|(n, f)| (n.into(), f)).collect(),
        result,
    };
    let list = |heads, tail| ListIndex::List {
        heads,
        tail: Some(tail),
    };
    ListPredicate {
        parameter: "α".into(),
        relation: None,
        indices: vec![
            ("l₁".into(), ListIndexKind::List),
            ("l₂".into(), ListIndexKind::List),
        ],
        constructors: vec![
            branch(
                "nil",
                vec![],
                vec![
                    ListIndex::List {
                        heads: vec![],
                        tail: None
                    };
                    2
                ],
            ),
            branch(
                "cons",
                vec![
                    ("x", Element),
                    ("l₁", Index),
                    ("l₂", Index),
                    ("a", Proof(vec![1, 2])),
                ],
                vec![list(vec![0], 1), list(vec![0], 2)],
            ),
            branch(
                "swap",
                vec![("x", Element), ("y", Element), ("l", Tail)],
                vec![list(vec![1, 0], 2), list(vec![0, 1], 2)],
            ),
            branch(
                "trans",
                vec![
                    ("l₁", Index),
                    ("l₂", Index),
                    ("l₃", Index),
                    ("a", Proof(vec![0, 1])),
                    ("a_1", Proof(vec![1, 2])),
                ],
                vec![list(vec![], 0), list(vec![], 2)],
            ),
        ],
    }
}

struct Constants {
    list: ExprId,
    nil: ExprId,
    cons: ExprId,
    family: ExprId,
    num_params: usize,
    level: LevelId,
}

impl Builder {
    fn ensure_list(&mut self) -> Result<()> {
        let list = self.path("List")?;
        if !self.declarations.contains_key(&list) {
            list::list(
                self,
                "List",
                [ListConstructor::Nil("nil"), ListConstructor::Cons("cons")],
            )?;
        }

        Ok(())
    }

    pub(super) fn list_family(&mut self, with_perm: bool) -> Result<()> {
        self.ensure_list()?;
        if with_perm {
            let family = self.path("List.Perm")?;
            if !self.declarations.contains_key(&family) {
                permutation().build(self, "List.Perm")?;
            }
        }
        Ok(())
    }
}

impl ListPredicate {
    pub fn arity(&self) -> usize {
        self.indices.len() + usize::from(self.relation.is_some())
    }

    pub fn emit(&self, path: &str) -> Result<String> {
        self.emit_with(path, &[])
    }

    pub fn check(&self, path: &str) -> Result<()> {
        self.check_with(path, &[])
    }

    fn environment(&self, path: &str, dependencies: &[(String, Self)]) -> Result<Builder> {
        let mut b = Builder::new();
        for (name, family) in dependencies {
            family.build(&mut b, name)?;
        }
        self.build(&mut b, path)?;
        Ok(b)
    }

    pub fn emit_with(&self, path: &str, dependencies: &[(String, Self)]) -> Result<String> {
        self.environment(path, dependencies)?.finish(path, None)
    }

    pub fn check_with(&self, path: &str, dependencies: &[(String, Self)]) -> Result<()> {
        self.environment(path, dependencies)?
            .pending()
            .check_inductive(path)?;
        Ok(())
    }

    fn validate(&self) -> Result<()> {
        use ListField::*;
        ensure!(
            (1..=32).contains(&self.indices.len()),
            "expected 1 to 32 list indices"
        );
        ensure!(
            (1..=64).contains(&self.constructors.len()),
            "expected 1 to 64 constructors"
        );
        let mut names = IndexSet::from([&self.parameter]);
        if let Some(relation) = &self.relation {
            ensure!(
                names.insert(relation),
                "duplicate relation parameter {relation}"
            );
        }
        for (index, _) in &self.indices {
            ensure!(
                names.insert(index),
                "duplicate list parameter or index {index}"
            );
        }
        let mut labels = IndexSet::new();
        for branch in &self.constructors {
            let name = &branch.name;
            ensure!(
                !name.is_empty() && name != "rec" && !name.contains('.') && labels.insert(name),
                "invalid or duplicate constructor {name}"
            );
            let fields = &branch.fields;
            ensure!(fields.len() <= 64, "too many fields in {name}");
            let is_list = |i| matches!(fields.get(i), Some((_, Tail | Index)));
            let is_element = |i| matches!(fields.get(i), Some((_, Element)));
            let mut vars = IndexSet::from([&self.parameter]);
            vars.extend(self.relation.iter());
            for (i, (label, field)) in fields.iter().enumerate() {
                ensure!(vars.insert(label), "duplicate field {label} in {name}");
                if let Forall { binder, result, .. } = field {
                    ensure!(
                        self.relation.is_some()
                            && !vars.contains(binder)
                            && result.iter().all(|&s| s == i || (s < i && is_element(s))),
                        "invalid quantified relation in {name}"
                    );
                }
                if let Not { args, .. } | Forall { args, .. } = field {
                    ensure!(
                        !args.is_empty()
                            && args.len() <= 32
                            && args
                                .iter()
                                .all(|&s| (s < i && (is_element(s) || is_list(s)))
                                    || (s == i && matches!(field, Forall { .. }))),
                        "invalid premise arguments in {name}"
                    );
                }
                if let Proof(slots) = field {
                    ensure!(
                        slots.len() == self.indices.len()
                            && slots.iter().zip(&self.indices).all(|(&j, (_, kind))| {
                                j < i
                                    && match kind {
                                        ListIndexKind::Element => is_element(j),
                                        ListIndexKind::List => is_list(j),
                                    }
                            }),
                        "expected earlier list fields or element fields matching proof indices in {name}"
                    );
                }
            }
            ensure!(
                branch.result.len() == self.indices.len(),
                "wrong number of result indices in {name}"
            );
            for (index, (_, kind)) in branch.result.iter().zip(&self.indices) {
                let valid = match (kind, index) {
                    (ListIndexKind::Element, ListIndex::Element(i)) => is_element(*i),
                    (ListIndexKind::List, ListIndex::List { heads, tail }) => {
                        heads.len() <= 64
                            && heads.iter().copied().all(is_element)
                            && tail.is_none_or(is_list)
                    }
                    _ => false,
                };
                ensure!(valid, "invalid list result in {name}");
            }
        }
        Ok(())
    }

    pub(super) fn build(&self, b: &mut Builder, path: &str) -> Result<()> {
        self.validate()?;
        b.ensure_list()?;
        let list = b.path("List")?;
        let family = b.path(path)?;
        let rec = b.name(family, "rec");
        let nil = b.name(list, "nil");
        let cons = b.name(list, "cons");
        let ctors = self
            .constructors
            .iter()
            .map(|c| b.name(family, &c.name))
            .collect::<Vec<_>>();
        let u = b.name(NameId(0), "u");
        let level = b.level(Level::Param(u));
        let mut constant = |name| b.node(Expr::Const(name, Box::new([level])));
        let num_params = 1 + usize::from(self.relation.is_some());
        let p = Constants {
            num_params,
            level,
            list: constant(list),
            nil: constant(nil),
            cons: constant(cons),
            family: constant(family),
        };
        let recurse = constant(rec);
        let proofs = ctors.iter().copied().map(constant).collect::<Vec<_>>();
        let universe = b.level(Level::Succ(level));
        let ty = b.node(Expr::Sort(universe));
        let prop = b.node(Expr::Sort(LevelId(0)));
        let alpha = (b.name(NameId(0), &self.parameter), ty, Implicit);
        let mut params = vec![alpha];
        if let Some(relation) = &self.relation {
            let outer = b.var(0);
            let inner = b.var(1);
            let codomain = b.pi(NameId(0), inner, prop);
            let domain = b.pi(NameId(0), outer, codomain);
            params.push((b.name(NameId(0), relation), domain, Default));
        }
        let mut indices = params.clone();
        p.indices(b, &mut indices, &self.indices, Default);
        let ty = close(b, &indices[..indices.len() - 1], prop, false);

        let motive_ty = close(b, &indices[num_params..], prop, false);
        let mut prefix = params.clone();
        prefix.push((b.name(NameId(0), "motive"), motive_ty, Implicit));
        let mut ctor_types = Vec::new();
        let mut is_rec = false;
        for (i, branch) in self.constructors.iter().enumerate() {
            let mut args = params.clone();
            p.fields(b, &mut args, branch)?;
            let mut result = (0..num_params)
                .map(|s| var(b, args.len(), s))
                .collect::<Vec<_>>();
            result.extend(p.ends(b, args.len(), num_params, branch));
            let result = b.apply(p.family, &result);
            ctor_types.push(close(b, &args, result, false));

            let first = prefix.len();
            let mut args = prefix.clone();
            p.fields(b, &mut args, branch)?;
            for (j, (_, field)) in branch.fields.iter().enumerate() {
                if let ListField::Proof(slots) = field {
                    is_rec = true;
                    let m = var(b, args.len(), num_params);
                    let inputs = slots
                        .iter()
                        .copied()
                        .chain([j])
                        .map(|s| var(b, args.len(), first + s))
                        .collect::<Vec<_>>();
                    let ih = b.apply(m, &inputs);
                    args.push((NameId(0), ih, Default));
                }
            }
            let len = args.len();
            let mut ends = p.ends(b, len, first, branch);
            let params = (0..num_params)
                .chain(first..first + branch.fields.len())
                .map(|s| var(b, len, s))
                .collect::<Vec<_>>();
            ends.push(b.apply(proofs[i], &params));
            let motive = var(b, len, num_params);
            let result = b.apply(motive, &ends);
            let minor = close(b, &args[first..], result, false);
            prefix.push((b.name(NameId(0), &branch.name), minor, Default));
        }

        let first = prefix.len();
        let mut rules = Vec::new();
        for (i, branch) in self.constructors.iter().enumerate() {
            let mut args = prefix.clone();
            p.fields(b, &mut args, branch)?;
            let len = args.len();
            let vars = (0..len).map(|s| var(b, len, s)).collect::<Vec<_>>();
            let mut inputs = vars[first..].to_vec();
            for (j, (_, field)) in branch.fields.iter().enumerate() {
                if let ListField::Proof(slots) = field {
                    let call = b.apply(recurse, &vars[..first]);
                    let actual = slots
                        .iter()
                        .copied()
                        .chain([j])
                        .map(|s| vars[first + s])
                        .collect::<Vec<_>>();
                    inputs.push(b.apply(call, &actual));
                }
            }
            let body = b.apply(vars[num_params + 1 + i], &inputs);
            rules.push(Rule {
                ctor: ctors[i],
                num_fields: (len - first) as u64,
                rhs: close(b, &args, body, true),
            });
        }
        p.indices(b, &mut prefix, &self.indices, Implicit);
        let m = var(b, prefix.len(), num_params);
        let args = (first..prefix.len())
            .map(|s| var(b, prefix.len(), s))
            .collect::<Vec<_>>();
        let result = b.apply(m, &args);
        let rec_ty = close(b, &prefix, result, false);
        b.group(Signature {
            family,
            rec,
            universes: vec![u],
            num_params: num_params as u64,
            num_indices: self.indices.len() as u64,
            is_rec,
            k: matches!(&self.constructors[..], [c] if c.fields.is_empty()),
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

impl Constants {
    fn indices(
        &self,
        b: &mut Builder,
        args: &mut Telescope,
        labels: &[(String, ListIndexKind)],
        info: BinderInfo,
    ) {
        let first = args.len();
        for (label, kind) in labels {
            let a = var(b, args.len(), 0);
            let ty = match kind {
                ListIndexKind::Element => a,
                ListIndexKind::List => b.apply(self.list, &[a]),
            };
            args.push((b.name(NameId(0), label), ty, info));
        }
        let n = args.len();
        let indices = (0..self.num_params)
            .chain(first..n)
            .map(|s| var(b, n, s))
            .collect::<Vec<_>>();
        let ty = b.apply(self.family, &indices);
        args.push((b.name(NameId(0), "t"), ty, Default));
    }

    fn fields(&self, b: &mut Builder, args: &mut Telescope, branch: &ListBranch) -> Result<()> {
        let first = args.len();
        for (name, field) in &branch.fields {
            let a = var(b, args.len(), 0);
            let domain = match field {
                ListField::Element => a,
                ListField::Tail | ListField::Index => b.apply(self.list, &[a]),
                ListField::Not {
                    family,
                    args: slots,
                } => {
                    let premise = self.premise(b, family, slots, args.len(), first)?;
                    let bottom = b.false_type()?;
                    b.pi(NameId(0), premise, bottom)
                }
                ListField::Forall {
                    binder,
                    family,
                    args: slots,
                    result,
                } => {
                    let premise = self.premise(b, family, slots, args.len() + 1, first)?;
                    let len = args.len() + 2;
                    let relation = var(b, len, 1);
                    let inputs = result.map(|s| var(b, len, first + s));
                    let conclusion = b.apply(relation, &inputs);
                    let body = b.pi(NameId(0), premise, conclusion);
                    let label = b.name(NameId(0), binder);
                    b.pi(label, a, body)
                }
                ListField::Proof(slots) => {
                    let indices = (0..self.num_params)
                        .chain(slots.iter().map(|s| first + s))
                        .map(|s| var(b, args.len(), s))
                        .collect::<Vec<_>>();
                    b.apply(self.family, &indices)
                }
            };
            let info = if matches!(field, ListField::Index) {
                Implicit
            } else {
                Default
            };
            args.push((b.name(NameId(0), name), domain, info));
        }
        Ok(())
    }

    fn premise(
        &self,
        b: &mut Builder,
        path: &str,
        slots: &[usize],
        len: usize,
        first: usize,
    ) -> Result<ExprId> {
        let name = b.path(path)?;
        ensure!(
            matches!(b.declarations.get(&name).map(|d| &d.kind),
                Some(Kind::Inductive { num_params: 1, num_indices, .. }) if *num_indices == slots.len() as u64),
            "expected an independent list predicate {path} with {} indices",
            slots.len()
        );
        let family = b.node(Expr::Const(name, Box::new([self.level])));
        let inputs = std::iter::once(0)
            .chain(slots.iter().map(|s| first + s))
            .map(|s| var(b, len, s))
            .collect::<Vec<_>>();
        Ok(b.apply(family, &inputs))
    }

    fn ends(&self, b: &mut Builder, len: usize, first: usize, branch: &ListBranch) -> Vec<ExprId> {
        let a = var(b, len, 0);
        branch
            .result
            .iter()
            .map(|index| {
                let (heads, tail) = match index {
                    ListIndex::Element(i) => return var(b, len, first + i),
                    ListIndex::List { heads, tail } => (heads, tail),
                };
                let mut tail = match tail {
                    None => b.apply(self.nil, &[a]),
                    Some(i) => var(b, len, first + i),
                };
                for &i in heads.iter().rev() {
                    let x = var(b, len, first + i);
                    tail = b.apply(self.cons, &[a, x, tail]);
                }
                tail
            })
            .collect()
    }
}
