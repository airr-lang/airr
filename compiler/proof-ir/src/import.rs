//! Reader for the Lean 4.37.0-rc2 exporter. Only the wire types use file numbers.
use super::*;
use anyhow::{Context, Result, bail, ensure};
use std::collections::HashMap;
use std::io::BufRead;

#[cfg(feature = "files")]
pub(crate) mod binary;

type Id = usize;

// leanexport normally numbers each table consecutively. Keep the fast path
// compact without allocating a vector up to an arbitrary input index.
struct Table<T> {
    label: &'static str,
    dense: Vec<T>,
    sparse: HashMap<Id, T>,
}

impl<T: Copy> Table<T> {
    fn new(label: &'static str, dense: Vec<T>) -> Self {
        Self {
            label,
            dense,
            sparse: HashMap::new(),
        }
    }

    fn get(&self, id: Id) -> Result<T> {
        self.dense
            .get(id)
            .or_else(|| self.sparse.get(&id))
            .copied()
            .with_context(|| format!("undefined {} {id}", self.label))
    }

    fn insert(&mut self, id: Id, value: T) -> Result<()> {
        ensure!(
            id >= self.dense.len() && !self.sparse.contains_key(&id),
            "duplicate {} {id}",
            self.label
        );
        if id == self.dense.len() {
            self.dense.push(value);
        } else {
            self.sparse.insert(id, value);
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    meta: Metadata,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    #[serde(rename = "in", default, deserialize_with = "index")]
    name: Option<Id>,
    #[serde(default, deserialize_with = "index")]
    il: Option<Id>,
    #[serde(default, deserialize_with = "index")]
    ie: Option<Id>,
    #[serde(flatten)]
    item: Item,
}

// Only absence means "another table". An explicit null is a malformed index.
fn index<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<Id>, D::Error> {
    Id::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Signature {
    name: Id,
    level_params: Vec<Id>,
    r#type: Id,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Binding {
    name: Id,
    r#type: Id,
    body: Id,
    binder_info: BinderInfo,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Inductive {
    #[serde(flatten)]
    decl: Signature,
    num_params: u64,
    num_indices: u64,
    num_nested: u64,
    is_rec: bool,
    is_reflexive: bool,
    is_unsafe: bool,
    all: Vec<Id>,
    ctors: Vec<Id>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Constructor {
    #[serde(flatten)]
    decl: Signature,
    induct: Id,
    cidx: u64,
    num_params: u64,
    num_fields: u64,
    is_unsafe: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Recursor {
    #[serde(flatten)]
    decl: Signature,
    num_params: u64,
    num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    k: bool,
    is_unsafe: bool,
    all: Vec<Id>,
    rules: Vec<RecRule>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RecRule {
    ctor: Id,
    nfields: u64,
    rhs: Id,
}

#[derive(Deserialize)]
#[serde(
    rename_all = "camelCase",
    rename_all_fields = "camelCase",
    deny_unknown_fields
)]
enum Item {
    Str {
        pre: Id,
        str: Box<str>,
    },
    Num {
        pre: Id,
        i: u64,
    },
    Succ(Id),
    Max([Id; 2]),
    Imax([Id; 2]),
    Param(Id),
    Bvar(u64),
    Sort(Id),
    Const {
        name: Id,
        us: Vec<Id>,
    },
    App {
        r#fn: Id,
        arg: Id,
    },
    Lam(Binding),
    ForallE(Binding),
    LetE {
        name: Id,
        r#type: Id,
        value: Id,
        body: Id,
        nondep: bool,
    },
    Proj {
        type_name: Id,
        idx: u64,
        r#struct: Id,
    },
    NatVal(Box<str>),
    StrVal(Box<str>),
    Mdata {
        data: HashMap<String, String>,
        expr: Id,
    },
    Axiom {
        #[serde(flatten)]
        decl: Signature,
        is_unsafe: bool,
    },
    Def {
        #[serde(flatten)]
        decl: Signature,
        value: Id,
        hints: Hints,
        safety: Safety,
        all: Vec<Id>,
    },
    Thm {
        #[serde(flatten)]
        decl: Signature,
        value: Id,
        all: Vec<Id>,
    },
    Opaque {
        #[serde(flatten)]
        decl: Signature,
        value: Id,
        is_unsafe: bool,
        all: Vec<Id>,
    },
    Quot {
        #[serde(flatten)]
        decl: Signature,
        kind: QuotKind,
    },
    Inductive {
        types: Vec<Inductive>,
        ctors: Vec<Constructor>,
        recs: Vec<Recursor>,
    },
}

struct Reader {
    pending: Pending,
    names: Table<NameId>,
    levels: Table<LevelId>,
    exprs: Table<ExprId>,
    references: IndexMap<NameId, usize>,
    line: usize,
}

impl Pending {
    pub fn read(input: impl BufRead) -> Result<Self> {
        Self::read_into(input, None)
    }

    // A selected dependency closure has its own wire IDs. Reuse the reader
    // to rebase them onto a private foundation, keeping duplicate checks.
    pub(super) fn read_into(mut input: impl BufRead, base: Option<Self>) -> Result<Self> {
        let mut line = String::new();
        input.read_line(&mut line).context("line 1")?;
        let Header { meta } =
            serde_json::from_str(&line).context("line 1: expected Lean export metadata")?;
        let mut reader = Reader::new(meta)?;
        if let Some(mut base) = base {
            base.group_index = Default::default();
            base.dependency_index = None;
            reader.pending = base;
        }
        loop {
            line.clear();
            reader.line += 1;
            if input
                .read_line(&mut line)
                .with_context(|| format!("line {}", reader.line))?
                == 0
            {
                break;
            }
            reader
                .record(&line)
                .with_context(|| format!("line {}", reader.line))?;
        }
        reader.finish()
    }
}

impl Reader {
    fn new(meta: Metadata) -> Result<Self> {
        ensure!(
            meta.format.version == "3.1.0",
            "line 1: unsupported Lean export format {}",
            meta.format.version
        );
        Ok(Self {
            pending: Pending {
                metadata: meta,
                names: IndexSet::from([Name::Anonymous]),
                levels: vec![Level::Zero],
                exprs: Vec::new(),
                declarations: IndexMap::new(),
                groups: Vec::new(),
                group_index: Default::default(),
                dependency_index: None,
            },
            names: Table::new("name", vec![NameId(0)]),
            levels: Table::new("level", vec![LevelId(0)]),
            exprs: Table::new("expression", vec![]),
            references: IndexMap::new(),
            line: 1,
        })
    }

    fn finish(self) -> Result<Pending> {
        let Reader {
            pending,
            references,
            ..
        } = self;
        // A constructor type can reference the inductive being imported.
        // Resolve global names after all members have been read.
        for (name, line) in references {
            if pending.declaration(name).is_none() {
                let owner = pending.declarations().find(|d| {
                    d.roots()
                        .flat_map(|id| pending.constants(id))
                        .any(|n| n == name)
                });
                let context = owner.map_or_else(String::new, |d| {
                    format!(
                        "{} (declaration line {}): ",
                        pending.display_name(d.name),
                        d.line
                    )
                });
                bail!(
                    "line {line}: {context}missing dependency {}",
                    pending.display_name(name)
                );
            }
        }
        pending.check_groups()?;
        Ok(pending)
    }
}

impl Reader {
    fn name(&self, n: Id) -> Result<NameId> {
        self.names.get(n)
    }

    fn names(&self, ns: Vec<Id>) -> Result<Vec<NameId>> {
        ns.into_iter().map(|n| self.name(n)).collect()
    }

    fn level(&self, n: Id) -> Result<LevelId> {
        self.levels.get(n)
    }

    fn expr(&self, n: Id) -> Result<ExprId> {
        self.exprs.get(n)
    }

    fn binder(&self, b: Binding) -> Result<Binder> {
        Ok(Binder {
            name: self.name(b.name)?,
            domain: self.expr(b.r#type)?,
            body: self.expr(b.body)?,
            info: b.binder_info,
        })
    }

    fn declare(
        &mut self,
        sig: Signature,
        kind: impl FnOnce(&Self) -> Result<Kind>,
    ) -> Result<NameId> {
        let name = self.name(sig.name)?;
        ensure!(name != NameId(0), "anonymous declaration");
        ensure!(
            !self.pending.declarations.contains_key(&name),
            "duplicate declaration {}",
            self.pending.display_name(name)
        );
        let build = || -> Result<Declaration> {
            Ok(Declaration {
                line: self.line,
                name,
                level_params: self.names(sig.level_params)?,
                ty: self.expr(sig.r#type)?,
                kind: kind(self)?,
            })
        };
        let decl = build().with_context(|| self.pending.display_name(name))?;
        self.pending.declarations.insert(name, decl);
        Ok(name)
    }

    // Recover the tag and any available declaration name only on a parse error.
    fn describe(&self, line: &str) -> String {
        let Ok(serde_json::Value::Object(obj)) = serde_json::from_str(line) else {
            return "invalid export record".into();
        };
        let Some((tag, fields)) = obj
            .iter()
            .find(|(k, _)| !matches!(k.as_str(), "in" | "il" | "ie"))
        else {
            return "missing node kind".into();
        };
        let name = fields
            .get("name")
            .and_then(|v| v.as_u64())
            .and_then(|id| self.name(id.try_into().ok()?).ok());
        match name {
            Some(id) => format!("invalid {tag} record for {}", self.pending.display_name(id)),
            None => format!("invalid {tag} record"),
        }
    }

    fn record(&mut self, line: &str) -> Result<()> {
        let row = serde_json::from_str(line).with_context(|| self.describe(line))?;
        self.insert(row)
    }

    fn insert(&mut self, Row { name, il, ie, item }: Row) -> Result<()> {
        use Item::*;
        match (name, il, ie) {
            (Some(id), None, None) => {
                let name = match item {
                    Str { pre, str } => Name::Str(self.name(pre)?, str),
                    Num { pre, i } => Name::Num(self.name(pre)?, i),
                    _ => bail!("expected a name"),
                };
                let (index, _) = self.pending.names.insert_full(name);
                self.names.insert(id, NameId(index))?;
            }
            (None, Some(id), None) => {
                let level = match item {
                    Succ(u) => Level::Succ(self.level(u)?),
                    Max([u, v]) => Level::Max(self.level(u)?, self.level(v)?),
                    Imax([u, v]) => Level::IMax(self.level(u)?, self.level(v)?),
                    Param(n) => Level::Param(self.name(n)?),
                    _ => bail!("expected a level"),
                };
                let index = LevelId(self.pending.levels.len());
                self.levels.insert(id, index)?;
                self.pending.levels.push(level);
            }
            (None, None, Some(id)) => {
                let expr = match item {
                    Bvar(i) => Expr::BVar(i),
                    Sort(u) => Expr::Sort(self.level(u)?),
                    Const { name, us } => Expr::Const(
                        self.name(name)?,
                        us.into_iter()
                            .map(|u| self.level(u))
                            .collect::<Result<_>>()?,
                    ),
                    App { r#fn, arg } => Expr::App(self.expr(r#fn)?, self.expr(arg)?),
                    Lam(b) => Expr::Lam(self.binder(b)?),
                    ForallE(b) => Expr::Forall(self.binder(b)?),
                    LetE {
                        name,
                        r#type,
                        value,
                        body,
                        nondep,
                    } => {
                        // Same normalization as LeanExport.removeMData.
                        let _ = nondep;
                        Expr::Let {
                            name: self.name(name)?,
                            ty: self.expr(r#type)?,
                            value: self.expr(value)?,
                            body: self.expr(body)?,
                        }
                    }
                    Mdata { data, expr } => {
                        let _ = data;
                        return self.exprs.insert(id, self.expr(expr)?);
                    }
                    Proj {
                        type_name,
                        idx,
                        r#struct,
                    } => Expr::Proj {
                        type_name: self.name(type_name)?,
                        index: idx,
                        value: self.expr(r#struct)?,
                    },
                    NatVal(s) => {
                        ensure!(
                            !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()),
                            "invalid natural literal"
                        );
                        Expr::Nat(s)
                    }
                    StrVal(s) => Expr::Str(s),
                    _ => bail!("expected an expression"),
                };
                if let Some(name) = expr.constant() {
                    self.references.entry(name).or_insert(self.line);
                }
                self.exprs.insert(id, ExprId(self.pending.exprs.len()))?;
                self.pending.exprs.push(expr);
            }
            (None, None, None) => match item {
                Axiom { decl, is_unsafe } => {
                    self.declare(decl, |_| Ok(Kind::Axiom { is_unsafe }))?;
                }
                Def {
                    decl,
                    value,
                    hints,
                    safety,
                    all,
                } => {
                    self.declare(decl, |s| {
                        Ok(Kind::Definition {
                            value: s.expr(value)?,
                            hints,
                            safety,
                            all: s.names(all)?,
                        })
                    })?;
                }
                Thm { decl, value, all } => {
                    self.declare(decl, |s| {
                        Ok(Kind::Theorem {
                            value: s.expr(value)?,
                            all: s.names(all)?,
                        })
                    })?;
                }
                Opaque {
                    decl,
                    value,
                    is_unsafe,
                    all,
                } => {
                    self.declare(decl, |s| {
                        Ok(Kind::Opaque {
                            value: s.expr(value)?,
                            is_unsafe,
                            all: s.names(all)?,
                        })
                    })?;
                }
                Quot { decl, kind } => {
                    self.declare(decl, |_| Ok(Kind::Quotient(kind)))?;
                }
                Inductive { types, ctors, recs } => {
                    ensure!(!types.is_empty(), "empty inductive block");
                    ensure!(
                        recs.len() >= types.len(),
                        "incomplete inductive block: missing recursor"
                    );
                    let mut group = Group {
                        types: vec![],
                        ctors: vec![],
                        recs: vec![],
                    };
                    for t in types {
                        group.types.push(self.declare(t.decl, |s| {
                            Ok(Kind::Inductive {
                                num_params: t.num_params,
                                num_indices: t.num_indices,
                                num_nested: t.num_nested,
                                is_rec: t.is_rec,
                                is_reflexive: t.is_reflexive,
                                is_unsafe: t.is_unsafe,
                                all: s.names(t.all)?,
                                ctors: s.names(t.ctors)?,
                            })
                        })?);
                    }
                    for c in ctors {
                        group.ctors.push(self.declare(c.decl, |s| {
                            Ok(Kind::Constructor {
                                induct: s.name(c.induct)?,
                                index: c.cidx,
                                num_params: c.num_params,
                                num_fields: c.num_fields,
                                is_unsafe: c.is_unsafe,
                            })
                        })?);
                    }
                    for r in recs {
                        group.recs.push(self.declare(r.decl, |s| {
                            Ok(Kind::Recursor {
                                num_params: r.num_params,
                                num_indices: r.num_indices,
                                num_motives: r.num_motives,
                                num_minors: r.num_minors,
                                k: r.k,
                                is_unsafe: r.is_unsafe,
                                all: s.names(r.all)?,
                                rules: r
                                    .rules
                                    .into_iter()
                                    .map(|rule| {
                                        Ok(Rule {
                                            ctor: s.name(rule.ctor)?,
                                            num_fields: rule.nfields,
                                            rhs: s.expr(rule.rhs)?,
                                        })
                                    })
                                    .collect::<Result<_>>()?,
                            })
                        })?);
                    }
                    self.pending.groups.push(group);
                }
                _ => bail!("missing table index"),
            },
            _ => bail!("multiple table indices"),
        }
        Ok(())
    }
}
