//! AIRRPRF v1. All lengths, counts, offsets and indices are little-endian
//! u64. Tags and flags are one byte. Table records are length-prefixed.
//! The directory describes *pending* data, never a proof of validity.
use super::*;
use crate::import::binary::{Cursor, Decoder};
use anyhow::{Context, Result, ensure};
use sha2::{Digest as _, Sha256};
use std::collections::HashSet;
use std::fs::File;
use std::io::{BufReader, Read};
use std::path::{Path, PathBuf};

mod bundle;
mod write;
pub use bundle::{
    Bundle, BundleInput, BundleOrigins, BundleSession, BundleStats, LoadLimits, RootManifest,
    bundle, bundle_with_origins,
};
pub use write::pack;

const MAGIC: &[u8; 8] = b"AIRRPRF\0";
const VERSION: u16 = 1;
const HEADER: usize = 52;
const DIRECTORY_LIMIT: usize = 64 << 20;
const FILE_LIMIT: usize = 512 << 20;
const RECORD_LIMIT: usize = 4_000_000;
const BLOCKS: usize = 5;

fn sha(data: &[u8]) -> Digest {
    Sha256::digest(data).into()
}

struct Block {
    kind: u8,
    offset: usize,
    len: usize,
    count: usize,
    hash: Digest,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Entry {
    pub name: QualifiedName,
    pub public: bool,
    kind: u8,
    params: Vec<NameId>,
    ty: ExprId,
    value: Option<ExprId>,
    group: Option<NameId>,
    direct: Vec<NameId>,
    pub signature: Digest,
    pub body: Digest,
    pub transitive: Digest,
}

impl Entry {
    pub fn kind(&self) -> &'static str {
        [
            "",
            "axiom",
            "definition",
            "opaque",
            "theorem",
            "quotient",
            "inductive",
            "constructor",
            "recursor",
        ][self.kind as usize]
    }

    fn from_decl(
        env: &Pending,
        d: &Declaration,
        node: &Node,
        public: bool,
        map: impl Fn(ExprId) -> ExprId,
    ) -> Self {
        Self {
            name: env.qualified_name(d.name),
            public,
            kind: d.kind.tag(),
            params: d.level_params.clone(),
            ty: map(d.ty),
            value: d.value().map(map),
            group: node.group,
            direct: node.direct.clone(),
            signature: node.signature,
            body: node.body,
            transitive: node.transitive,
        }
    }

    fn read(r: &mut Cursor<'_>) -> Result<(NameId, Self)> {
        let n = NameId(r.count()?);
        let name = QualifiedName(r.list(9, |r| match r.tag()? {
            1 => Ok(Component::Text(r.text()?)),
            2 => Ok(Component::Number(r.number()?)),
            t => anyhow::bail!("unknown name segment {t}"),
        })?);
        let public = r.flag()?;
        let kind = r.tag()?;
        ensure!((1..=8).contains(&kind), "unknown declaration kind {kind}");
        let params = r.ids()?.into_iter().map(NameId).collect();
        let ty = ExprId(r.count()?);
        let value = if r.flag()? {
            Some(ExprId(r.count()?))
        } else {
            None
        };
        let group = if r.flag()? {
            Some(NameId(r.count()?))
        } else {
            None
        };
        let direct = r.ids()?.into_iter().map(NameId).collect();
        Ok((
            n,
            Self {
                name,
                public,
                kind,
                params,
                ty,
                value,
                group,
                direct,
                signature: r.digest()?,
                body: r.digest()?,
                transitive: r.digest()?,
            },
        ))
    }
}

/// Keeps the same file open from discovery through loading, including if
/// another process atomically replaces the path in the meantime.
pub struct Module {
    path: PathBuf,
    file: File,
    pub metadata: Metadata,
    pub input_hash: Digest,
    pub directory_hash: Digest,
    blocks: Vec<Block>,
    entries: IndexMap<NameId, Entry>,
}

impl Module {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        let path = path.as_ref();
        Self::open_inner(path).with_context(|| format!("{}: .airp directory", path.display()))
    }

    fn open_inner(path: &Path) -> Result<Self> {
        let mut file = File::open(path)?;
        let size = usize::try_from(file.metadata()?.len())?;
        ensure!(
            (HEADER..=FILE_LIMIT).contains(&size),
            "invalid file length {size}"
        );
        let mut header = [0; HEADER];
        file.read_exact(&mut header)?;
        let mut h = Cursor(&header);
        ensure!(h.take(8)? == MAGIC, "invalid .airp magic");
        ensure!(
            h.take(2)? == VERSION.to_le_bytes(),
            "unsupported .airp version"
        );
        ensure!(h.take(2)? == [0, 0], "nonzero reserved flags");
        let length = h.count()?;
        ensure!(
            length <= DIRECTORY_LIMIT && length <= size - HEADER,
            "invalid directory length {length}"
        );
        let mut buf = vec![0; length];
        file.read_exact(&mut buf)?;
        let directory_hash = h.digest()?;
        ensure!(
            sha(&buf) == directory_hash,
            "directory SHA-256 mismatch at byte {HEADER}"
        );
        let mut r = Cursor(&buf);
        let metadata = Metadata {
            lean: Lean {
                version: r.text()?,
                githash: r.text()?,
            },
            exporter: Exporter {
                name: r.text()?,
                version: r.text()?,
            },
            format: Format { version: r.text()? },
        };
        ensure!(
            metadata.format.version == "3.1.0",
            "unsupported Lean export format {}",
            metadata.format.version
        );
        let input_hash = r.digest()?;
        let mut blocks = vec![];
        let mut next = HEADER + length;
        for kind in 1..=BLOCKS as u8 {
            ensure!(r.tag()? == kind, "incorrect block order at block {kind}");
            let offset = r.count()?;
            let len = r.count()?;
            let count = r.count()?;
            let hash = r.digest()?;
            ensure!(
                offset == next && len <= size - next,
                "invalid offset or length at block {kind}"
            );
            ensure!(
                count <= RECORD_LIMIT && count <= len / 9 && (count > 0 || len == 0),
                "invalid block {kind} count"
            );
            next += len;
            blocks.push(Block {
                kind,
                offset,
                len,
                count,
                hash,
            });
        }
        ensure!(next == size, "unindexed bytes at {next}");
        let mut entries = IndexMap::new();
        let mut names = HashSet::new();
        let n = r.count()?;
        ensure!(n <= r.0.len() / 128, "invalid index length");
        for i in 0..n {
            let mut field = r.record()?;
            let (id, entry) =
                Entry::read(&mut field).with_context(|| format!("directory entry {i}"))?;
            field.end()?;
            ensure!(
                id.0 != 0
                    && id.0 <= blocks[0].count
                    && !entry.name.0.is_empty()
                    && names.insert(entry.name.clone())
                    && entries.insert(id, entry).is_none(),
                "invalid or duplicate declaration at index {i}"
            );
        }
        r.end()?;
        for e in entries.values() {
            ensure!(
                e.ty.0 < blocks[2].count
                    && e.params.iter().all(|n| n.0 <= blocks[0].count)
                    && e.value.is_some() == matches!(e.kind, 2..=4)
                    && e.value
                        .is_none_or(|v| v.0 < blocks[2].count + blocks[3].count)
                    && e.group.is_some() == matches!(e.kind, 6..=8)
                    && e.group
                        .iter()
                        .chain(&e.direct)
                        .all(|n| entries.contains_key(n)),
                "invalid index references for {}",
                e.name.display()
            );
        }
        Ok(Self {
            path: path.to_owned(),
            file,
            metadata,
            input_hash,
            directory_hash,
            blocks,
            entries,
        })
    }

    pub fn entries(&self) -> impl Iterator<Item = &Entry> {
        self.entries.values()
    }
    pub fn dependencies<'a>(&'a self, entry: &'a Entry) -> impl Iterator<Item = &'a QualifiedName> {
        entry
            .direct
            .iter()
            .filter_map(|n| self.entries.get(n).map(|d| &d.name))
    }
    pub fn directory_bytes(&self) -> usize {
        self.blocks[0].offset
    }
    pub fn signature_bytes(&self) -> usize {
        self.blocks[3].offset
    }

    fn read_blocks(&mut self, n: usize) -> Result<Decoder> {
        let mut decoder = Decoder::new(self.metadata.clone())?;
        for b in &self.blocks[..n] {
            (|| -> Result<()> {
                let mut bytes = vec![0; b.len];
                self.file.read_exact(&mut bytes)?;
                ensure!(sha(&bytes) == b.hash, "block SHA-256 mismatch");
                decoder.block(b.kind, b.count, &bytes)
            })()
            .with_context(|| format!("block {} at byte {}", b.kind, b.offset))?;
        }
        Ok(decoder)
    }

    /// Show the shared term graph without constructing a checkable environment.
    pub fn signature(mut self, name: &str) -> Result<String> {
        use std::fmt::Write;
        let decoder = self
            .read_blocks(3)
            .with_context(|| self.path.display().to_string())?;
        let env = decoder.tables();
        let key = QualifiedName::path(name);
        let (&id, entry) = self
            .entries
            .iter()
            .find(|(_, e)| e.name == key)
            .context("unknown signature")?;
        ensure!(
            env.qualified_name(id) == entry.name,
            "signature name mismatch"
        );
        let params = entry
            .params
            .iter()
            .map(|&n| env.display_name(n))
            .collect::<Vec<_>>();
        let mut out = format!(
            "{} {name} {params:?}, type #{} (pending kernel check)\n",
            entry.kind(),
            entry.ty.0
        );
        let mut terms = env.walk(entry.ty).collect::<Vec<_>>();
        terms.sort_unstable_by_key(|(id, _)| id.0);
        for (i, e) in terms {
            write!(out, "#{} ", i.0)?;
            match e {
                Expr::Const(n, us) => writeln!(out, "{} {us:?}", env.display_name(*n))?,
                Expr::Forall(b) | Expr::Lam(b) => writeln!(
                    out,
                    "{} {:?} {} : #{} -> #{}",
                    if matches!(e, Expr::Forall(_)) {
                        "forall"
                    } else {
                        "lambda"
                    },
                    b.info,
                    env.display_name(b.name),
                    b.domain.0,
                    b.body.0
                )?,
                _ => writeln!(out, "{e:?}")?,
            }
        }
        Ok(out)
    }

    pub fn load(mut self) -> Result<Pending> {
        self.load_inner()
            .with_context(|| format!("{}: .airp", self.path.display()))
    }

    fn load_inner(&mut self) -> Result<Pending> {
        let env = self.read_blocks(BLOCKS)?.finish()?;
        ensure!(
            env.declarations.len() == self.entries.len(),
            "declaration count mismatch"
        );
        let graph = env.directory_graph(false);
        for d in env.declarations() {
            let entry = self.entries.get(&d.name).context("unindexed declaration")?;
            ensure!(
                *entry == Entry::from_decl(&env, d, &graph.nodes[&d.name], entry.public, |x| x),
                "directory mismatch for {} at line {}",
                env.display_name(d.name),
                d.line
            );
        }
        Ok(env)
    }
}

impl Pending {
    pub fn open_roots(path: impl AsRef<Path>, names: &[String]) -> Result<Self> {
        let path = path.as_ref();
        if path.extension().is_some_and(|ext| ext == "airpi") {
            Bundle::open(path)?
                .load(names)
                .with_context(|| path.display().to_string())
        } else {
            Self::open(path)
        }
    }

    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        let path = path.as_ref();
        if path.extension().is_some_and(|ext| ext == "airpi") {
            Bundle::open(path)?
                .load_all()
                .with_context(|| path.display().to_string())
        } else if path.extension().is_some_and(|ext| ext == "airp") {
            Module::open(path)?.load()
        } else {
            (|| Self::read(BufReader::new(File::open(path)?)))()
                .with_context(|| path.display().to_string())
        }
    }
}
