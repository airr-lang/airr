//! Independently packed batches cut the same dependency at different
//! boundaries. Refine the cuts at assembly time so the ordinary loader can
//! still reject every duplicate declaration in a selected closure.
use super::*;



// Two names stay together iff they occur in exactly the same input fragments.
// Keep positions in wire order, never local NameIds from another decoder.
fn partitions(
    index: &Index,
    inputs: &IndexMap<&Fragment, &Path>,
    buffer: &mut Vec<u8>,
) -> Result<Vec<Vec<usize>>> {
    let mut owners = IndexMap::<QualifiedName, Vec<usize>>::new();
    let mut positions = Vec::with_capacity(inputs.len());
    for (i, (f, dir)) in inputs.iter().enumerate() {
        let data = f.read(dir, index.capacity, buffer)?;
        let mut decoder = Decoder::new(index.metadata.clone())?;
        f.decode(i, data, &mut decoder, RECORD_LIMIT)?;
        // A fragment may refer to other fragments. Only the complete
        // per-root reload resolves those references and checks the graph.
        let env = decoder.tables();
        env.check_group_members()?;
        let mut ids = Vec::with_capacity(f.declarations);
        for d in env.declarations() {
            let name = env.qualified_name(d.name);
            let slot = owners.entry(name);
            ids.push(slot.index());
            slot.or_default().push(i);
        }
        positions.push(ids);
    }
    let mut classes = IndexSet::new();
    let ids = owners
        .into_values()
        .map(|set| classes.insert_full(set).0)
        .collect::<Vec<_>>();
    for row in &mut positions {
        for pos in row {
            *pos = ids[*pos];
        }
    }
    Ok(positions)
}

impl Fragment {
    fn split(
        &self,
        i: usize,
        base: &Index,
        raw: &[u8],
        ids: Vec<usize>,
        mut emit: impl FnMut(usize, Fragment, &[u8]) -> Result<()>,
    ) -> Result<()> {
        if ids.iter().all(|&id| id == ids[0]) {
            return emit(ids[0], self.clone(), raw);
        }
        let mut decoder = Decoder::new(base.metadata.clone())?;
        self.decode(i, raw, &mut decoder, RECORD_LIMIT)?;
        let env = decoder.tables();
        for group in env.groups() {
            let mut keys = group
                .members()
                .map(|n| ids[env.declarations.get_index_of(n).unwrap()]);
            let first = keys.next().unwrap();
            ensure!(
                keys.all(|k| k == first),
                "split inductive group in {}",
                self.module
            );
        }
        let mut subsets = IndexMap::<usize, HashSet<NameId>>::new();
        for (d, key) in env.declarations().zip(ids) {
            subsets.entry(key).or_default().insert(d.name);
        }
        for (key, names) in subsets {
            let (bytes, expressions) = env.fragment(&names)?;
            let piece = Fragment {
                module: self.module.clone(),
                declarations: names.len(),
                expressions,
                bytes: bytes.len(),
                chunks: bytes.chunks(base.capacity).map(sha).collect(),
            };
            emit(key, piece, &bytes)?;
        }
        Ok(())
    }
}

impl Index {
    // Replace each physical fragment in place. The original source,
    // transitive digests and per-root ownership are immutable.
    fn refine(
        &self,
        inputs: &IndexMap<&Fragment, &Path>,
        replacements: &[Vec<usize>],
        canonical: &HashMap<usize, Fragment>,
    ) -> Result<Self> {
        let mut seen = HashSet::new();
        let mut fragments = vec![];
        let mut ranges = vec![];
        for f in &self.fragments {
            let start = fragments.len();
            for key in &replacements[inputs.get_index_of(f).unwrap()] {
                ensure!(seen.insert(*key), "duplicate declaration in {}", f.module);
                fragments.push(canonical[key].clone());
            }
            ranges.push(start..fragments.len());
        }
        let mut roots = self.roots.clone();
        // Even a single-digit JSON reference needs at least two
        // bytes including its separator. Bound expansion before allocation.
        let mut remaining = DIRECTORY_LIMIT / 2;
        for root in roots.values_mut() {
            let mut selected = vec![];
            for id in root.fragments.drain(..) {
                let range = ranges[id].clone();
                remaining = remaining
                    .checked_sub(range.len())
                    .context("proof index too large")?;
                selected.extend(range);
            }
            root.fragments = selected;
        }
        let mut index = Index {
            source_sha256: self.source_sha256.clone(),
            string_dependencies: self.string_dependencies,
            metadata: self.metadata.clone(),
            capacity: self.capacity,
            fragments,
            roots,
        };
        if let Some((name, err)) = index
            .isolate_oversized(LoadLimits::default())
            .first_key_value()
        {
            bail!("{name}: {err}");
        }
        Ok(index)
    }
}

impl Bundle {
    /// Stage pending indexes from independent batches of the same locked
    /// export. The caller publishes the module table only after all writes
    /// succeed. No input digest, public name or theorem is re-authorized here.
    pub fn repartition_modules(
        indexes: &[Self],
        target: &Path,
        mut write: impl FnMut(&Path, &[u8]) -> Result<()>,
    ) -> Result<Vec<String>> {
        let base = &indexes.first().context("missing module indexes")?.index;
        ensure!(
            base.source_sha256.is_some(),
            "expected locked module indexes"
        );
        let mut inputs = IndexMap::new();
        let mut public = HashSet::new();
        for bundle in indexes {
            base.check_compatible(&bundle.index)?;
            for name in bundle.index.roots.keys() {
                ensure!(public.insert(name), "duplicate root across modules: {name}");
            }
            for f in &bundle.index.fragments {
                inputs.entry(f).or_insert(bundle.dir.as_path());
            }
        }
        let mut buffer = vec![];
        let positions = partitions(base, &inputs, &mut buffer)?;
        let mut canonical = HashMap::<usize, Fragment>::new();
        let mut replacements = Vec::with_capacity(inputs.len());
        let mut written = HashSet::new();
        for (i, ((f, dir), ids)) in inputs.iter().zip(positions).enumerate() {
            let raw = f.read(dir, base.capacity, &mut buffer)?;
            // Re-encode each occurrence independently. Agreement includes
            // the origin, full signatures, proof bodies and inductive blocks.
            let mut pieces = vec![];
            let emit = |key, piece: Fragment, bytes: &[u8]| -> Result<()> {
                if let Some(old) = canonical.get(&key) {
                    ensure!(
                        old == &piece,
                        "conflicting declaration in {}: fragment {i}",
                        f.module
                    );
                } else {
                    for (chunk, h) in bytes.chunks(base.capacity).zip(&piece.chunks) {
                        if written.insert(*h) {
                            write(&part(target, h), chunk)?;
                        }
                    }
                    canonical.insert(key, piece);
                }
                pieces.push(key);
                Ok(())
            };
            f.split(i, base, raw, ids, emit)?;
            replacements.push(pieces);
        }

        let mut files = vec![];
        for bundle in indexes {
            let index = bundle.index.refine(&inputs, &replacements, &canonical)?;
            let bytes = index.bytes()?;
            let file = filename(&sha(&bytes), "airpi");
            write(&target.join(&file), &bytes)?;
            files.push(file);
        }
        Ok(files)
    }
}
