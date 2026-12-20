//! A content graph describes pending input. It never certifies it.
use super::*;
use crate::record::{Hashes, Record, Refs};
use sha2::{Digest as _, Sha256};
use std::collections::{HashMap, HashSet};

mod compact;

pub type Digest = [u8; 32];

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Deserialize, serde::Serialize)]
#[serde(untagged)]
pub enum Component {
    Text(String),
    Number(u64),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Deserialize, serde::Serialize)]
pub struct QualifiedName(pub Vec<Component>);

impl QualifiedName {
    pub fn path(path: &str) -> Self {
        Self(path.split('.').map(|s| Component::Text(s.into())).collect())
    }

    pub fn display(&self) -> String {
        self.0
            .iter()
            .map(|p| match p {
                Component::Number(i) => i.to_string(),
                Component::Text(s) if s.contains('.') || s.parse::<u64>().is_ok() => {
                    format!("«{s}»")
                }
                Component::Text(s) => s.clone(),
            })
            .collect::<Vec<_>>()
            .join(".")
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Node {
    pub identity: Digest,
    pub signature: Digest,
    pub body: Digest,
    /// All members of a declaration group have the same closure digest.
    pub transitive: Digest,
    pub group: Option<NameId>,
    pub direct: Vec<NameId>,
    pub dependents: Vec<NameId>,
}

impl Node {
    /// Compare content across independently numbered inputs.
    pub fn same_content(&self, other: &Self) -> bool {
        (self.identity, self.signature, self.body, self.transitive)
            == (
                other.identity,
                other.signature,
                other.body,
                other.transitive,
            )
    }
}

pub struct DeclarationGraph<'a> {
    env: &'a Pending,
    pub nodes: IndexMap<NameId, Node>,
}

impl DeclarationGraph<'_> {
    pub fn find(&self, name: &str) -> Option<&Node> {
        self.nodes.get(&self.env.find(name)?.name)
    }
}

fn hash(domain: u8, data: &[u8]) -> Digest {
    Sha256::new()
        .chain_update([domain])
        .chain_update(data)
        .finalize()
        .into()
}

pub(crate) const STRING_SUPPORT: [&str; 4] = ["String", "String.ofList", "List.nil", "Char"];

// Optional, bound to one immutable input. Preserve order and duplicates:
// Library::task charges the complete edge list on every request.
#[derive(Debug, Default)]
pub(crate) struct DependencyIndex {
    direct: HashMap<NameId, Box<[NameId]>>,
    edges: usize,
}

impl Pending {
    /// Retain structural edges for repeated diagnostics. Each declaration
    /// can own one row. After 128 MiB of edges, compute new rows on demand.
    pub fn with_dependency_index(mut self) -> Self {
        // A resident input never appends expressions. Release spare address
        // space from the importer's growing Vec before allocating a ledger.
        self.exprs.shrink_to_fit();
        self.dependency_index = Some(Default::default());
        self
    }

    // Both the content graph and the kernel scheduler use these edges.
    // A selected-root check needs neither digests nor unrelated declarations.
    pub(crate) fn direct_edges(&self, d: &Declaration, nat: Option<NameId>) -> Vec<NameId> {
        const LIMIT: usize = (128 << 20) / size_of::<NameId>();
        let Some(index) = &self.dependency_index else {
            return self.edges(d, nat, true);
        };
        if let Some(row) = index.lock().unwrap().direct.get(&d.name) {
            return row.to_vec();
        }
        let row = self.edges(d, nat, true);
        let mut index = index.lock().unwrap();
        if row.len() <= LIMIT - index.edges && !index.direct.contains_key(&d.name) {
            index.edges += row.len();
            index.direct.insert(d.name, row.as_slice().into());
        }
        row
    }

    fn edges(&self, d: &Declaration, nat: Option<NameId>, strings: bool) -> Vec<NameId> {
        let mut direct = Vec::new();
        for root in d.roots() {
            for (_, e) in self.walk(root) {
                if matches!(e, Expr::Nat(_)) {
                    direct.extend(nat);
                }
                if strings && matches!(e, Expr::Str(_)) {
                    direct.extend(
                        STRING_SUPPORT
                            .iter()
                            .filter_map(|s| self.find(s).map(|d| d.name)),
                    );
                }
                direct.extend(e.constant());
            }
        }
        match &d.kind {
            Kind::Inductive { ctors, .. } => direct.extend(ctors),
            Kind::Constructor { induct, .. } => direct.push(*induct),
            Kind::Recursor { all, rules, .. } => {
                direct.extend(all);
                direct.extend(rules.iter().map(|r| r.ctor));
            }
            _ => {}
        }
        direct
    }

    pub fn qualified_name(&self, mut n: NameId) -> QualifiedName {
        let mut path = vec![];
        loop {
            match self.name(n) {
                Name::Anonymous => break,
                Name::Str(p, s) => {
                    path.push(Component::Text(s.to_string()));
                    n = *p;
                }
                Name::Num(p, i) => {
                    path.push(Component::Number(*i));
                    n = *p;
                }
            }
        }
        path.reverse();
        QualifiedName(path)
    }

    pub fn graph(&self) -> DeclarationGraph<'_> {
        self.directory_graph(true)
    }

    /// Lean can share alpha-equivalent subterms across unrelated roots,
    /// changing local binder names when the export selection changes.
    /// Use these digests only for scheduling positional source generation.
    /// Keep the full graph for file integrity and named arguments.
    pub fn graph_modulo_binder_names(&self) -> DeclarationGraph<'_> {
        self.content_graph(true, None, true)
    }

    // Frozen v1 directories predate string support. Their graph is used
    // only to verify file integrity, never to authorize a kernel reference.
    pub(crate) fn directory_graph(&self, strings: bool) -> DeclarationGraph<'_> {
        self.content_graph(strings, None, false)
    }

    /// Keep the original table IDs. Hash only terms reachable from the
    /// planned roots, including complete inductive groups and primitives.
    pub(crate) fn selected_graph(
        &self,
        roots: impl IntoIterator<Item = NameId>,
    ) -> DeclarationGraph<'_> {
        self.content_graph(true, Some(&self.required_declarations(roots)), false)
    }

    pub(crate) fn required_declarations(
        &self,
        roots: impl IntoIterator<Item = NameId>,
    ) -> HashSet<NameId> {
        let nat = self.find("Nat").map(|d| d.name);
        self.required_with(roots, |n, stack| {
            stack.extend(self.direct_edges(&self.declarations[&n], nat));
        })
    }

    fn content_hashes(
        &self,
        selected: Option<impl Iterator<Item = ExprId>>,
        ignore_binder_names: bool,
    ) -> Hashes {
        let mut h = Hashes {
            ignore_binder_names,
            ..Default::default()
        };
        let mut buf = Record::default();
        for n in &self.names {
            buf.0.clear();
            buf.write_name(&Refs::Content(&h), n);
            h.names.push(hash(1, &buf.0));
        }
        for u in &self.levels {
            buf.0.clear();
            buf.write_level(&Refs::Content(&h), u);
            h.levels.push(hash(2, &buf.0));
        }
        if let Some(roots) = selected {
            let mut ids = IndexSet::new();
            let mut stack = Vec::new();
            for root in roots {
                stack.push(root);
                while let Some(id) = stack.pop() {
                    if ids.insert(id) {
                        stack.extend(self.expr(id).children());
                    }
                }
            }
            ids.sort_unstable_by_key(|e| e.0);
            h.selected = Some(ids);
        }
        let count = h.selected.as_ref().map_or(self.exprs.len(), IndexSet::len);
        h.exprs.reserve_exact(count);
        for i in 0..count {
            let e = &self.exprs[h.selected.as_ref().map_or(i, |ids| ids[i].0)];
            buf.0.clear();
            buf.write_expr(&Refs::Content(&h), e);
            h.exprs.push(hash(3, &buf.0));
        }
        h
    }

    fn content_graph(
        &self,
        strings: bool,
        selected: Option<&HashSet<NameId>>,
        ignore_binder_names: bool,
    ) -> DeclarationGraph<'_> {
        let h = self.content_hashes(
            selected.map(|rows| rows.iter().flat_map(|name| self.declarations[name].roots())),
            ignore_binder_names,
        );
        let refs = Refs::Content(&h);
        let mut buf = Record::default();
        let mut groups = HashMap::new();
        for g in &self.groups {
            buf.0.clear();
            for ns in [&g.types, &g.ctors, &g.recs] {
                buf.names(&refs, ns);
            }
            let digest = hash(4, &buf.0);
            for &n in g.members() {
                groups.insert(n, (g.types[0], digest));
            }
        }
        let nat = self.find("Nat").map(|d| d.name);
        let mut nodes = IndexMap::new();
        for d in self.declarations() {
            if selected.is_some_and(|ids| !ids.contains(&d.name)) {
                continue;
            }
            buf.0.clear();
            buf.signature(&refs, d);
            let signature = hash(5, &buf.0);
            buf.0.clear();
            buf.tag(d.kind.tag());
            buf.body(&refs, &d.kind);
            if let Some((_, group)) = groups.get(&d.name) {
                buf.digest(group);
            }
            let body = hash(6, &buf.0);
            let mut direct = self.edges(d, nat, strings);
            direct.sort_unstable_by_key(|n| h.names[n.0]);
            direct.dedup();
            nodes.insert(
                d.name,
                Node {
                    identity: h.names[d.name.0],
                    signature,
                    body,
                    transitive: [0; 32],
                    group: groups.get(&d.name).map(|p| p.0),
                    direct,
                    dependents: vec![],
                },
            );
        }
        for i in 0..nodes.len() {
            let name = *nodes.get_index(i).unwrap().0;
            for j in 0..nodes[i].direct.len() {
                let dep = nodes[i].direct[j];
                nodes[&dep].dependents.push(name);
            }
        }
        for node in nodes.values_mut() {
            node.dependents.sort_unstable_by_key(|n| h.names[n.0]);
        }
        closure(&mut nodes);
        DeclarationGraph { env: self, nodes }
    }
}

impl Group {
    pub fn members(&self) -> impl Iterator<Item = &NameId> {
        self.types.iter().chain(&self.ctors).chain(&self.recs)
    }
}

// Collapse strongly connected components, including all members of each
// inductive block. Even cyclic *invalid* proofs can be indexed for diagnosis.
// The kernel must still reject such cycles. Both DFS passes are iterative.
fn closure(nodes: &mut IndexMap<NameId, Node>) {
    let mut peers: HashMap<NameId, Vec<NameId>> = HashMap::new();
    for (&n, node) in nodes.iter() {
        if let Some(g) = node.group
            && g != n
        {
            peers.entry(n).or_default().push(g);
            peers.entry(g).or_default().push(n);
        }
    }
    let mut order = vec![];
    let mut seen = HashSet::new();
    for &root in nodes.keys() {
        let mut stack = vec![(root, false)];
        while let Some((n, done)) = stack.pop() {
            if done {
                order.push(n);
            } else if seen.insert(n) {
                stack.push((n, true));
                stack.extend(
                    nodes[&n]
                        .dependents
                        .iter()
                        .chain(peers.get(&n).into_iter().flatten())
                        .map(|&m| (m, false)),
                );
            }
        }
    }
    while let Some(root) = order.pop() {
        if !seen.contains(&root) {
            continue;
        }
        let mut stack = vec![root];
        let mut members = vec![];
        while let Some(n) = stack.pop() {
            if seen.remove(&n) {
                members.push(n);
                stack.extend(&nodes[&n].direct);
                stack.extend(peers.get(&n).into_iter().flatten());
            }
        }
        members.sort_unstable_by_key(|n| nodes[n].identity);
        let mut buf = Record::default();
        buf.count(members.len());
        for n in &members {
            let node = &nodes[n];
            buf.digest(&node.signature);
            buf.digest(&node.body);
            buf.count(node.direct.len());
            for dep in &node.direct {
                buf.digest(&nodes[dep].identity);
                // An internal edge has no prior closure. Its endpoint's
                // content is already included in this same component.
                buf.digest(&nodes[dep].transitive);
            }
        }
        let digest = hash(7, &buf.0);
        for n in members {
            nodes[&n].transitive = digest;
        }
    }
}

// Build the reachable adjacency list once. Reuse dense indices for every
// 64-root window, including repeated visits through cyclic inductive groups.
// The scratch space for propagation is independent of the number of roots.
pub(crate) struct Reachability {
    names: IndexSet<NameId>,
    offsets: Vec<usize>,
    edges: Vec<usize>,
}

impl Reachability {
    // Keep only nonempty words until declarations have been partitioned.
    // The start offset is absolute, even when two inputs share a word.
    #[cfg(any(feature = "files", test))]
    pub(crate) fn users(
        self,
        roots: &[NameId],
        offset: usize,
    ) -> impl Iterator<Item = (NameId, Vec<(usize, u64)>)> {
        let mut users = vec![Vec::new(); self.names.len()];
        for (block, chunk) in roots.chunks(64).enumerate() {
            for (ids, bits) in users.iter_mut().zip(self.masks(chunk)) {
                if bits != 0 {
                    ids.push((offset + block * 64, bits));
                }
            }
        }
        self.names.into_iter().zip(users)
    }

    pub(crate) fn masks(&self, chunk: &[NameId]) -> Vec<u64> {
        assert!(chunk.len() <= 64);
        let mut masks = vec![0u64; self.names.len()];
        let mut pending = vec![0u64; self.names.len()];
        let mut queue = std::collections::VecDeque::new();
        for (i, root) in chunk.iter().enumerate() {
            let at = self.names.get_index_of(root).unwrap();
            if pending[at] == 0 {
                queue.push_back(at);
            }
            pending[at] |= 1 << i;
        }
        while let Some(at) = queue.pop_front() {
            let bits = std::mem::take(&mut pending[at]);
            masks[at] |= bits;
            for &dep in &self.edges[self.offsets[at]..self.offsets[at + 1]] {
                let new = bits & !masks[dep];
                if new != 0 && pending[dep] == 0 {
                    queue.push_back(dep);
                }
                pending[dep] |= new;
            }
        }
        masks
    }

    pub(crate) fn position(&self, name: NameId) -> Option<usize> {
        self.names.get_index_of(&name)
    }
}

impl Pending {
    // Same closure as selected_graph, without hashing the entire selection
    // just to ask a structural question about the current import.
    pub(crate) fn dependency_reachability(&self, roots: &[NameId]) -> Reachability {
        let nat = self.find("Nat").map(|d| d.name);
        self.reachable(roots, |n, next| {
            next.extend(self.direct_edges(&self.declarations[&n], nat));
        })
    }

    fn reachable(
        &self,
        roots: &[NameId],
        mut direct: impl FnMut(NameId, &mut Vec<NameId>),
    ) -> Reachability {
        let mut names = roots.iter().copied().collect::<IndexSet<_>>();
        let mut offsets = vec![0];
        let mut edges = vec![];
        let mut next = vec![];
        while offsets.len() <= names.len() {
            let name = names[offsets.len() - 1];
            self.implicit_edges(name, &mut next);
            direct(name, &mut next);
            for dep in next.drain(..) {
                edges.push(names.insert_full(dep).0);
            }
            offsets.push(edges.len());
        }
        Reachability {
            names,
            offsets,
            edges,
        }
    }

    /// Count distinct requested closures that contain each candidate.
    /// This is a scheduling hint, including group members and primitives.
    /// It never admits a declaration or predicts a successful proof.
    pub fn dependency_counts(
        &self,
        roots: &[String],
        candidates: &[String],
    ) -> anyhow::Result<Vec<usize>> {
        use anyhow::Context;
        let resolve = |n: &String| {
            self.diagnostic_root(n)
                .map(|d| d.name)
                .with_context(|| format!("unknown declaration {n}"))
        };
        let roots = roots
            .iter()
            .map(resolve)
            .collect::<anyhow::Result<IndexSet<_>>>()?;
        let candidates = candidates
            .iter()
            .map(resolve)
            .collect::<anyhow::Result<Vec<_>>>()?;
        let roots = roots.into_iter().collect::<Vec<_>>();
        let graph = self.dependency_reachability(&roots);
        let mut counts = vec![0; candidates.len()];
        for chunk in roots.chunks(64) {
            let masks = graph.masks(chunk);
            for (count, &id) in counts.iter_mut().zip(&candidates) {
                if let Some(at) = graph.position(id) {
                    *count += masks[at].count_ones() as usize;
                }
            }
        }
        Ok(counts)
    }
}

impl DeclarationGraph<'_> {
    #[cfg(any(feature = "files", test))]
    pub(crate) fn reachability(&self, roots: &[NameId]) -> Reachability {
        self.env
            .reachable(roots, |n, next| next.extend(&self.nodes[&n].direct))
    }

    #[cfg(any(feature = "files", test))]
    pub(crate) fn users(
        &self,
        roots: &[NameId],
        offset: usize,
    ) -> impl Iterator<Item = (NameId, Vec<(usize, u64)>)> {
        self.reachability(roots).users(roots, offset)
    }

    /// Kernel closure also includes recursors and their rules, unlike Lean's
    /// used-constant statistics. Never split the members of a group.
    pub fn required(&self, roots: impl IntoIterator<Item = NameId>) -> HashSet<NameId> {
        self.env
            .required_with(roots, |n, stack| stack.extend(&self.nodes[&n].direct))
    }
}

impl Pending {
    fn required_with(
        &self,
        roots: impl IntoIterator<Item = NameId>,
        mut edges: impl FnMut(NameId, &mut Vec<NameId>),
    ) -> HashSet<NameId> {
        let mut seen = HashSet::new();
        let mut stack: Vec<_> = roots.into_iter().collect();
        while let Some(n) = stack.pop() {
            if !seen.insert(n) {
                continue;
            }
            edges(n, &mut stack);
            self.implicit_edges(n, &mut stack);
        }
        seen
    }

    // Quot.lift computes on Quot.mk. Each group has a star of implicit
    // edges through its first type. These edges affect load closure only,
    // leaving the v1 signature and direct-edge hashes unchanged.
    fn implicit_edges(&self, n: NameId, stack: &mut Vec<NameId>) {
        if matches!(self.declarations[&n].kind, Kind::Quotient(QuotKind::Lift)) {
            stack.extend(self.find("Quot.mk").map(|d| d.name));
        }
        if let Some(g) = self.group(n) {
            if n == g.types[0] {
                stack.extend(g.members());
            } else {
                stack.push(g.types[0]);
            }
        }
    }
}
