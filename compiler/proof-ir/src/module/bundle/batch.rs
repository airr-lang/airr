//! The physical chunk size has no bearing on the logical import budget.
//! Plan with the index, then enforce the counts again while decoding.
use super::*;

#[derive(Clone, Copy, Debug)]
pub struct LoadLimits {
    pub bytes: usize,
    pub records: usize,
}

impl Default for LoadLimits {
    fn default() -> Self {
        Self {
            bytes: FILE_LIMIT,
            records: RECORD_LIMIT,
        }
    }
}

#[derive(Default, Clone, Copy)]
struct Usage {
    bytes: usize,
    expressions: usize,
    declarations: usize,
}

impl Usage {
    fn add(&mut self, f: &Fragment) {
        self.bytes = self.bytes.saturating_add(f.bytes);
        self.expressions = self.expressions.saturating_add(f.expressions);
        self.declarations = self.declarations.saturating_add(f.declarations);
    }

    fn validate(self, limits: LoadLimits) -> Result<()> {
        for (kind, actual, max) in [
            ("bytes", self.bytes, limits.bytes.min(FILE_LIMIT)),
            (
                "expressions",
                self.expressions,
                limits.records.min(RECORD_LIMIT),
            ),
            (
                "declarations",
                self.declarations,
                limits.records.min(RECORD_LIMIT),
            ),
        ] {
            ensure!(actual <= max, "selected {actual} {kind}, limit {max}");
        }
        Ok(())
    }
}

impl Index {
    // Limit the complete root, including all shared fragments. Dropping
    // an export must not drop any dependencies of another root.
    pub(super) fn isolate_oversized(&mut self, limits: LoadLimits) -> BTreeMap<String, String> {
        let mut errors = BTreeMap::new();
        self.roots.retain(|name, root| {
            let mut usage = Usage::default();
            for &i in &root.fragments {
                usage.add(&self.fragments[i]);
            }
            if let Err(e) = usage.validate(limits) {
                errors.insert(name.clone(), e.to_string());
                return false;
            }
            true
        });
        errors
    }
}

impl Bundle {
    pub(super) fn budget(&self, selected: &BTreeSet<usize>, limits: LoadLimits) -> Result<()> {
        let mut usage = Usage::default();
        for &i in selected {
            usage.add(&self.index.fragments[i]);
        }
        usage.validate(limits)
    }

    /// Keep roots sharing the largest fragment adjacent. An oversized
    /// individual root receives its own diagnostic without blocking others.
    pub fn batches(&self, names: &[String], limits: LoadLimits) -> Vec<Vec<String>> {
        let mut order = names.iter().collect::<Vec<_>>();
        let fragments = &self.index.fragments;
        order.sort_by_cached_key(|name| {
            self.index.roots.get(*name).and_then(|r| {
                r.fragments
                    .iter()
                    .copied()
                    .max_by_key(|&i| fragments[i].bytes)
            })
        });
        let mut batches = vec![];
        let mut rest = order.as_slice();
        while !rest.is_empty() {
            let count = self
                .loadable_prefix(rest.iter().map(|s| s.as_str()), limits)
                .max(1);
            let (batch, tail) = rest.split_at(count);
            batches.push(batch.iter().copied().cloned().collect());
            rest = tail;
        }
        batches
    }

    /// The largest prefix that fits without reordering. Count each shared
    /// fragment once. Loading still checks the decoded records and digests.
    pub fn loadable_prefix<'a>(
        &self,
        names: impl IntoIterator<Item = &'a str>,
        limits: LoadLimits,
    ) -> usize {
        let mut selected = HashSet::new();
        let mut usage = Usage::default();
        let mut count = 0;
        for name in names {
            let Some(root) = self.index.roots.get(name) else {
                break;
            };
            for &i in &root.fragments {
                if selected.insert(i) {
                    usage.add(&self.index.fragments[i]);
                }
            }
            if usage.validate(limits).is_err() {
                break;
            }
            count += 1;
        }
        count
    }
}
