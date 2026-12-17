//! Decode v1 records to the same wire types as NDJSON. No table index from
//! disk can become a kernel handle without going through Reader::insert.
use super::*;

pub(crate) struct Cursor<'a>(pub &'a [u8]);

impl<'a> Cursor<'a> {
    pub fn take(&mut self, size: usize) -> Result<&'a [u8]> {
        let (bytes, rest) = self.0.split_at_checked(size).context("truncated field")?;
        self.0 = rest;
        Ok(bytes)
    }
    pub fn end(self) -> Result<()> {
        ensure!(self.0.is_empty(), "unexpected trailing data");
        Ok(())
    }
    pub fn tag(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    pub fn flag(&mut self) -> Result<bool> {
        match self.tag()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => bail!("invalid flag"),
        }
    }
    pub fn number(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into()?))
    }
    pub fn count(&mut self) -> Result<usize> {
        Ok(self.number()?.try_into()?)
    }
    pub fn digest(&mut self) -> Result<Digest> {
        Ok(self.take(32)?.try_into()?)
    }
    pub fn record(&mut self) -> Result<Self> {
        let size = self.count()?;
        Ok(Self(self.take(size)?))
    }
    pub fn text(&mut self) -> Result<String> {
        Ok(std::str::from_utf8(self.record()?.0)?.to_owned())
    }
    pub fn list<T>(
        &mut self,
        min: usize,
        mut f: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        let n = self.count()?;
        ensure!(
            n <= self.0.len() / min && n <= 4_000_000,
            "invalid record count {n}"
        );
        let mut out = vec![];
        for _ in 0..n {
            out.push(f(self)?);
        }
        Ok(out)
    }
    pub fn ids(&mut self) -> Result<Vec<Id>> {
        self.list(8, Self::count)
    }
    fn name(&mut self) -> Result<Item> {
        Ok(match self.tag()? {
            1 => Item::Str {
                pre: self.count()?,
                str: self.text()?.into(),
            },
            2 => Item::Num {
                pre: self.count()?,
                i: self.number()?,
            },
            t => bail!("unknown name tag {t}"),
        })
    }
    fn level(&mut self) -> Result<Item> {
        Ok(match self.tag()? {
            1 => Item::Succ(self.count()?),
            2 => Item::Max([self.count()?, self.count()?]),
            3 => Item::Imax([self.count()?, self.count()?]),
            4 => Item::Param(self.count()?),
            t => bail!("unknown universe tag {t}"),
        })
    }
    fn binding(&mut self) -> Result<Binding> {
        Ok(Binding {
            name: self.count()?,
            binder_info: match self.tag()? {
                0 => BinderInfo::Default,
                1 => BinderInfo::Implicit,
                2 => BinderInfo::StrictImplicit,
                3 => BinderInfo::InstImplicit,
                t => bail!("unknown binder tag {t}"),
            },
            r#type: self.count()?,
            body: self.count()?,
        })
    }
    fn expr(&mut self) -> Result<Item> {
        Ok(match self.tag()? {
            1 => Item::Bvar(self.number()?),
            2 => Item::Sort(self.count()?),
            3 => Item::Const {
                name: self.count()?,
                us: self.ids()?,
            },
            4 => Item::App {
                r#fn: self.count()?,
                arg: self.count()?,
            },
            5 => Item::Lam(self.binding()?),
            6 => Item::ForallE(self.binding()?),
            7 => Item::LetE {
                name: self.count()?,
                r#type: self.count()?,
                value: self.count()?,
                body: self.count()?,
                nondep: false,
            },
            8 => Item::Proj {
                type_name: self.count()?,
                idx: self.number()?,
                r#struct: self.count()?,
            },
            9 => Item::NatVal(self.text()?.into()),
            10 => Item::StrVal(self.text()?.into()),
            t => bail!("unknown expression tag {t}"),
        })
    }
    fn signature(&mut self) -> Result<Signature> {
        Ok(Signature {
            name: self.count()?,
            level_params: self.ids()?,
            r#type: self.count()?,
        })
    }
    fn member(&mut self, expected: u8) -> Result<Signature> {
        ensure!(self.tag()? == expected, "incorrect group member kind");
        self.signature()
    }
    fn decl(&mut self) -> Result<Item> {
        let kind = self.tag()?;
        if kind == 9 {
            return Ok(Item::Inductive {
                types: self.list(44, |r| {
                    Ok(Inductive {
                        decl: r.member(6)?,
                        num_params: r.number()?,
                        num_indices: r.number()?,
                        num_nested: r.number()?,
                        is_rec: r.flag()?,
                        is_reflexive: r.flag()?,
                        is_unsafe: r.flag()?,
                        all: r.ids()?,
                        ctors: r.ids()?,
                    })
                })?,
                ctors: self.list(44, |r| {
                    Ok(Constructor {
                        decl: r.member(7)?,
                        induct: r.count()?,
                        cidx: r.number()?,
                        num_params: r.number()?,
                        num_fields: r.number()?,
                        is_unsafe: r.flag()?,
                    })
                })?,
                recs: self.list(44, |r| {
                    Ok(Recursor {
                        decl: r.member(8)?,
                        num_params: r.number()?,
                        num_indices: r.number()?,
                        num_motives: r.number()?,
                        num_minors: r.number()?,
                        k: r.flag()?,
                        is_unsafe: r.flag()?,
                        all: r.ids()?,
                        rules: r.list(24, |r| {
                            Ok(RecRule {
                                ctor: r.count()?,
                                nfields: r.number()?,
                                rhs: r.count()?,
                            })
                        })?,
                    })
                })?,
            });
        }
        let decl = self.signature()?;
        Ok(match kind {
            1 => Item::Axiom {
                decl,
                is_unsafe: self.flag()?,
            },
            2 => Item::Def {
                decl,
                value: self.count()?,
                hints: match self.tag()? {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    2 => Hints::Regular(self.number()?.try_into()?),
                    t => bail!("unknown hints {t}"),
                },
                safety: match self.tag()? {
                    0 => Safety::Safe,
                    1 => Safety::Unchecked,
                    2 => Safety::Partial,
                    t => bail!("unknown safety {t}"),
                },
                all: self.ids()?,
            },
            3 => Item::Opaque {
                decl,
                value: self.count()?,
                is_unsafe: self.flag()?,
                all: self.ids()?,
            },
            4 => Item::Thm {
                decl,
                value: self.count()?,
                all: self.ids()?,
            },
            5 => Item::Quot {
                decl,
                kind: match self.tag()? {
                    0 => QuotKind::Type,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    t => bail!("unknown quotient tag {t}"),
                },
            },
            t => bail!("unknown declaration tag {t}"),
        })
    }
}

pub(crate) struct Decoder(Reader);

impl Decoder {
    pub fn new(meta: Metadata) -> Result<Self> {
        Ok(Self(Reader::new(meta)?))
    }

    pub fn block(&mut self, kind: u8, count: usize, bytes: &[u8]) -> Result<()> {
        self.decode(kind, count, bytes, None)
    }

    // Each fragment has its own dense wire indices. All fragments intern
    // names into one environment. Resolve globals only after the last one.
    pub fn fragment(&mut self, bytes: &[u8], limit: usize) -> Result<()> {
        self.0.names = Table::new("name", vec![NameId(0)]);
        self.0.levels = Table::new("level", vec![LevelId(0)]);
        self.0.exprs = Table::new("expression", vec![]);
        let mut r = Cursor(bytes);
        for kind in [1, 2, 3, 5] {
            let count = r.count()?;
            let data = r.record()?;
            ensure!(
                count <= data.0.len() / 9 && count <= 4_000_000,
                "invalid fragment count"
            );
            if kind == 3 {
                let total = self
                    .0
                    .pending
                    .exprs
                    .len()
                    .checked_add(count)
                    .context("expression count overflow")?;
                ensure!(
                    total <= limit,
                    "selected {total} expressions, limit {limit}"
                );
            }
            self.decode(kind, count, data.0, Some(limit))
                .with_context(|| format!("fragment block {kind}"))?;
        }
        r.end()
    }

    fn decode(
        &mut self,
        kind: u8,
        count: usize,
        bytes: &[u8],
        fragment_limit: Option<usize>,
    ) -> Result<()> {
        let mut data = Cursor(bytes);
        let reader = &mut self.0;
        for i in 0..count {
            let offset = bytes.len() - data.0.len();
            (|| -> Result<()> {
                let mut r = data.record()?;
                let item = match kind {
                    1 => r.name()?,
                    2 => r.level()?,
                    3 | 4 => r.expr()?,
                    5 => {
                        reader.line = r.count()?;
                        r.decl()?
                    }
                    _ => bail!("unknown block {kind}"),
                };
                r.end()?;
                if let Some(limit) = fragment_limit
                    && kind == 5
                {
                    let members = match &item {
                        Item::Inductive { types, ctors, recs } => {
                            types.len() + ctors.len() + recs.len()
                        }
                        _ => 1,
                    };
                    let total = reader.pending.declarations.len() + members;
                    ensure!(
                        total <= limit,
                        "selected {total} declarations, limit {limit}"
                    );
                }
                reader.insert(Row {
                    name: (kind == 1).then_some(i + 1),
                    il: (kind == 2).then_some(i + 1),
                    ie: matches!(kind, 3 | 4).then_some(reader.exprs.dense.len()),
                    item,
                })?;
                ensure!(
                    fragment_limit.is_some() || kind != 1 || reader.pending.names.len() == i + 2,
                    "duplicate binary name"
                );
                Ok(())
            })()
            .with_context(|| format!("record {i}, block byte {offset}"))?;
        }
        data.end()
    }

    pub fn tables(&self) -> &Pending {
        &self.0.pending
    }
    pub fn finish(self) -> Result<Pending> {
        self.0.finish()
    }
}
