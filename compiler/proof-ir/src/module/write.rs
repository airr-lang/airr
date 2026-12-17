use super::*;
use crate::record::{Record, Refs};
use std::io::Write;

#[derive(Default)]
struct Data {
    bytes: Record,
    count: usize,
}

impl Data {
    fn push(&mut self, write: impl FnOnce(&mut Record)) {
        let start = self.bytes.0.len();
        self.bytes.number(0);
        write(&mut self.bytes);
        let len = (self.bytes.0.len() - start - 8) as u64;
        self.bytes.0[start..start + 8].copy_from_slice(&len.to_le_bytes());
        self.count += 1;
    }
}

impl Entry {
    fn write(&self, out: &mut Record, n: NameId) {
        let refs = Refs::File(&[]);
        out.count(n.0);
        out.count(self.name.0.len());
        for part in &self.name.0 {
            match part {
                Component::Text(s) => {
                    out.tag(1);
                    out.text(s);
                }
                Component::Number(i) => {
                    out.tag(2);
                    out.number(*i);
                }
            }
        }
        out.tag(u8::from(self.public));
        out.tag(self.kind);
        out.names(&refs, &self.params);
        out.count(self.ty.0);
        out.tag(u8::from(self.value.is_some()));
        if let Some(v) = self.value {
            out.count(v.0);
        }
        out.tag(u8::from(self.group.is_some()));
        if let Some(g) = self.group {
            out.count(g.0);
        }
        out.names(&refs, &self.direct);
        out.digest(&self.signature);
        out.digest(&self.body);
        out.digest(&self.transitive);
    }
}

impl Pending {
    fn write_declarations<'a>(
        &'a self,
        out: &mut Data,
        refs: &Refs,
        declarations: impl Iterator<Item = &'a Declaration>,
    ) {
        for d in declarations {
            let write = |r: &mut Record, d: &Declaration| {
                r.signature(refs, d);
                r.body(refs, &d.kind);
            };
            match d.kind {
                Kind::Inductive { .. } => {
                    let g = self.group(d.name).expect("structurally checked group");
                    if g.types[0] != d.name {
                        continue;
                    }
                    out.push(|r| {
                        r.count(d.line);
                        r.tag(9);
                        for members in [&g.types, &g.ctors, &g.recs] {
                            r.count(members.len());
                            for n in members {
                                write(r, &self.declarations[n]);
                            }
                        }
                    });
                }
                Kind::Constructor { .. } | Kind::Recursor { .. } => (),
                _ => out.push(|r| {
                    r.count(d.line);
                    write(r, d);
                }),
            }
        }
    }

    fn write_module(
        &self,
        file: &mut File,
        input: &Digest,
        public: &HashSet<NameId>,
    ) -> Result<()> {
        // Stable partition: a signature's dependencies always precede it.
        // Nodes shared with a proof are stored once in the signature block.
        let mut signature = vec![false; self.exprs.len()];
        for d in self.declarations() {
            signature[d.ty.0] = true;
        }
        for i in (0..signature.len()).rev() {
            if signature[i] {
                for child in self.exprs[i].children() {
                    signature[child.0] = true;
                }
            }
        }
        let mut map = vec![0; signature.len()];
        let mut next = [signature.iter().filter(|&&b| b).count(), 0];
        for (i, &flag) in signature.iter().enumerate() {
            let at = &mut next[usize::from(flag)];
            map[i] = *at;
            *at += 1;
        }
        let refs = Refs::File(&map);
        let mut blocks: [Data; BLOCKS] = std::array::from_fn(|_| Data::default());
        for name in self.names.iter().skip(1) {
            blocks[0].push(|r| r.write_name(&refs, name));
        }
        for level in self.levels.iter().skip(1) {
            blocks[1].push(|r| r.write_level(&refs, level));
        }
        for (i, e) in self.exprs.iter().enumerate() {
            blocks[if signature[i] { 2 } else { 3 }].push(|r| r.write_expr(&refs, e));
        }
        self.write_declarations(&mut blocks[4], &refs, self.declarations());
        let mut index = Data::default();
        let graph = self.directory_graph(false);
        for d in self.declarations() {
            let e = Entry::from_decl(
                self,
                d,
                &graph.nodes[&d.name],
                public.contains(&d.name),
                |x| ExprId(map[x.0]),
            );
            index.push(|r| e.write(r, d.name));
            ensure!(
                index.bytes.0.len() <= DIRECTORY_LIMIT,
                "directory too large"
            );
        }
        let mut dir = Record::default();
        let meta = &self.metadata;
        for s in [
            &meta.lean.version,
            &meta.lean.githash,
            &meta.exporter.name,
            &meta.exporter.version,
            &meta.format.version,
        ] {
            dir.text(s);
        }
        dir.digest(input);
        let len = dir.0.len() + BLOCKS * (1 + 3 * 8 + 32) + 8 + index.bytes.0.len();
        ensure!(len <= DIRECTORY_LIMIT, "directory too large");
        let mut offset = HEADER + len;
        for (i, b) in blocks.iter().enumerate() {
            dir.tag((i + 1) as u8);
            dir.count(offset);
            dir.count(b.bytes.0.len());
            dir.count(b.count);
            dir.digest(&sha(&b.bytes.0));
            offset += b.bytes.0.len();
            ensure!(
                offset <= FILE_LIMIT && b.count <= RECORD_LIMIT,
                "module too large"
            );
        }
        dir.count(index.count);
        dir.0.extend(index.bytes.0);
        file.write_all(MAGIC)?;
        file.write_all(&VERSION.to_le_bytes())?;
        file.write_all(&0u16.to_le_bytes())?;
        file.write_all(&(len as u64).to_le_bytes())?;
        file.write_all(&sha(&dir.0))?;
        file.write_all(&dir.0)?;
        for b in blocks {
            file.write_all(&b.bytes.0)?;
        }
        Ok(())
    }
}

/// Pack a single export. A failure before publication leaves the old file intact.
pub fn pack(source: impl AsRef<Path>, target: impl AsRef<Path>, exports: &[String]) -> Result<()> {
    let source = source.as_ref();
    let target = target.as_ref();
    let input = File::open(source).with_context(|| source.display().to_string())?;
    ensure!(
        input.metadata()?.len() <= FILE_LIMIT as u64,
        "export too large"
    );
    ensure!(
        target.canonicalize().ok() != Some(source.canonicalize()?),
        "output would overwrite original export"
    );
    let mut bytes = Vec::new();
    input.take(FILE_LIMIT as u64 + 1).read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= FILE_LIMIT, "export too large");
    let digest = sha(&bytes);
    let env = Pending::read(bytes.as_slice()).with_context(|| source.display().to_string())?;
    drop(bytes);
    let mut public = HashSet::new();
    for path in exports {
        let d = env
            .find(path)
            .with_context(|| format!("unknown export {path}"))?;
        ensure!(public.insert(d.name), "duplicate export {path}");
    }
    let dir = target.parent().context("missing output directory")?;
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    env.write_module(tmp.as_file_mut(), &digest, &public)?;
    drop(env);
    tmp.as_file_mut().sync_all()?;
    Module::open(tmp.path())?.load()?;
    tmp.persist(target)?;
    Ok(())
}

// A fragment is a set of whole declarations with its own local DAG. It is
// never a standalone v1 module: constants may live in other fragments.
impl Pending {
    pub(super) fn fragment(&self, selected: &HashSet<NameId>) -> Result<(Vec<u8>, usize)> {
        let mut names = IndexSet::from([NameId(0)]);
        let mut levels = IndexSet::from([LevelId(0)]);
        let mut exprs = IndexSet::new();
        let mut stack = vec![];
        for &n in selected {
            let d = &self.declarations[&n];
            names.insert(n);
            names.extend(d.level_params.iter().copied());
            match &d.kind {
                Kind::Theorem { all, .. }
                | Kind::Definition { all, .. }
                | Kind::Opaque { all, .. } => names.extend(all.iter().copied()),
                Kind::Recursor { rules, .. } => names.extend(rules.iter().map(|r| r.ctor)),
                _ => (),
            }
            stack.extend(d.roots());
        }
        while let Some(id) = stack.pop() {
            if !exprs.insert(id) {
                continue;
            }
            let e = self.expr(id);
            stack.extend(e.children());
            match e {
                Expr::Sort(u) => {
                    levels.insert(*u);
                }
                Expr::Const(n, us) => {
                    names.insert(*n);
                    levels.extend(us.iter().copied());
                }
                Expr::Lam(b) | Expr::Forall(b) => {
                    names.insert(b.name);
                }
                Expr::Let { name, .. }
                | Expr::Proj {
                    type_name: name, ..
                } => {
                    names.insert(*name);
                }
                _ => (),
            }
        }
        let mut i = 0;
        while i < levels.len() {
            match *self.level(levels[i]) {
                Level::Zero => (),
                Level::Param(n) => {
                    names.insert(n);
                }
                Level::Succ(u) => {
                    levels.insert(u);
                }
                Level::Max(u, v) | Level::IMax(u, v) => levels.extend([u, v]),
            }
            i += 1;
        }
        let mut i = 0;
        while i < names.len() {
            if let Name::Str(p, _) | Name::Num(p, _) = self.name(names[i]) {
                names.insert(*p);
            }
            i += 1;
        }
        names.sort_unstable_by_key(|n| n.0);
        levels.sort_unstable_by_key(|n| n.0);
        exprs.sort_unstable_by_key(|n| n.0);
        let refs = Refs::Subset {
            names: &names,
            levels: &levels,
            exprs: &exprs,
        };
        let mut blocks: [Data; 4] = std::array::from_fn(|_| Data::default());
        for &n in names.iter().skip(1) {
            blocks[0].push(|r| r.write_name(&refs, self.name(n)));
        }
        for &u in levels.iter().skip(1) {
            blocks[1].push(|r| r.write_level(&refs, self.level(u)));
        }
        for &e in &exprs {
            blocks[2].push(|r| r.write_expr(&refs, self.expr(e)));
        }
        // Preserve wire order without scanning the full export once per fragment.
        let mut order = selected
            .iter()
            .map(|n| self.declarations.get_index_of(n).unwrap())
            .collect::<Vec<_>>();
        order.sort_unstable();
        self.write_declarations(
            &mut blocks[3],
            &refs,
            order.into_iter().map(|i| &self.declarations[i]),
        );
        let mut out = Record::default();
        for b in blocks {
            ensure!(b.count <= RECORD_LIMIT, "too many records in fragment");
            out.count(b.count);
            out.count(b.bytes.0.len());
            out.0.extend(b.bytes.0);
        }
        ensure!(out.0.len() <= FILE_LIMIT, "fragment too large");
        Ok((out.0, exprs.len()))
    }
}
