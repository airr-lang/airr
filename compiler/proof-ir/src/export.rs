//! Serialize just the closed candidate and its dependencies. The source
//! theorem's value and any unused declarations must not enter the output.
use super::*;
use anyhow::{Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

struct Writer<'a> {
    env: &'a Pending,
    out: String,
    names: HashMap<NameId, usize>,
    levels: HashMap<LevelId, usize>,
    terms: HashMap<ExprId, usize>,
}

impl Pending {
    fn writer(&self) -> Result<Writer<'_>> {
        let mut writer = Writer {
            env: self,
            out: String::new(),
            names: HashMap::from([(NameId(0), 0)]),
            levels: HashMap::from([(LevelId(0), 0)]),
            terms: HashMap::new(),
        };
        let mut meta = serde_json::to_value(&self.metadata)?;
        meta["exporter"] =
            json!({"name":env!("CARGO_PKG_NAME"), "version":env!("CARGO_PKG_VERSION")});
        writer.row(json!({"meta":meta}));
        Ok(writer)
    }

    // The local frontend builds a single closed theorem in emission order.
    // Preserve its stable numbering even when terms share subexpressions.
    pub(super) fn export_local(&self) -> Result<String> {
        let mut writer = self.writer()?;
        for id in 1..self.names.len() {
            writer.name(NameId(id));
        }
        for id in 0..self.exprs.len() {
            writer.expr(ExprId(id))?;
        }
        let row = writer.decl(&self.declarations[0], None)?;
        writer.row(row);
        Ok(writer.out)
    }

    pub(super) fn export_groups(&self, definition: Option<NameId>) -> Result<String> {
        let mut writer = self.writer()?;
        for group in self.groups() {
            writer.group(group)?;
        }
        if let Some(root) = definition {
            // A generated recursion step may also use Nat.add and Nat.mul.
            let checked = self.check_definition(&self.display_name(root))?;
            let deps: HashSet<_> = checked.dependencies().map(|d| d.name).collect();
            for d in self
                .declarations()
                .filter(|d| d.name == root || deps.contains(&d.name))
            {
                if matches!(d.kind, Kind::Definition { .. }) {
                    let row = writer.decl(d, None)?;
                    writer.row(row);
                }
            }
        }
        Ok(writer.out)
    }

    pub(super) fn export(
        &self,
        root: NameId,
        value: ExprId,
        deps: &HashSet<NameId>,
    ) -> Result<String> {
        let mut writer = self.write_deps(deps, false)?;
        let row = writer.decl(&self.declarations[&root], Some(value))?;
        writer.row(row);
        Ok(writer.out)
    }

    /// A named reference retains the entire telescope. It is not a replay
    /// against an independent target: the original is a real dependency.
    pub fn export_reference(&self, theorem: &str, alias: &str) -> Result<String> {
        Ok(self
            .export_reference_with_policy(theorem, alias, None, AxiomPolicy::AirrStrict)?
            .0)
    }

    pub fn export_library_reference(
        &self,
        theorem: &str,
        alias: &str,
        budget: LibraryBudget,
    ) -> Result<String> {
        Ok(self
            .export_reference_with_policy(theorem, alias, Some(budget), AxiomPolicy::AirrStrict)?
            .0)
    }

    /// Check the source, then import and check the wrapper in a fresh
    /// environment under exactly the same policy. Report the exported proof.
    pub fn export_reference_with_policy(
        &self,
        theorem: &str,
        alias: &str,
        budget: Option<LibraryBudget>,
        policy: impl Into<Authority>,
    ) -> Result<(String, AxiomReport)> {
        let policy = policy.into();
        let checked = self
            .check_reference(theorem, budget, policy.clone())
            .map_err(|e| AxiomReport::via(alias, e))?;
        let deps = checked.dependencies().map(|d| d.name).collect();
        let out = self.references(&[(theorem, alias)], deps)?;
        let imported = Pending::read(out.as_bytes())?;
        let verified = imported.check_reference(alias, budget, policy)?;
        Ok((out, verified.axiom_report()))
    }

    fn check_reference(
        &self,
        name: &str,
        budget: Option<LibraryBudget>,
        policy: Authority,
    ) -> Result<Checked<'_>> {
        match budget {
            Some(b) => self.library_with_policy(b, policy).check_named(name, true),
            None => self.checker_with_policy(policy).check_named(name, true),
        }
    }

    /// Share dependencies within one import. Check every source and every
    /// exported alias, with separate ledgers for input and fresh replay.
    pub fn export_library_references(
        &self,
        entries: &[(&str, &str)],
        budget: LibraryBudget,
        policy: impl Into<Authority>,
    ) -> Result<(String, Vec<AxiomReport>)> {
        ensure!(!entries.is_empty(), "expected theorem imports");
        let policy = policy.into();
        let mut library = self.library_with_policy(budget, policy.clone());
        let mut deps = HashSet::new();
        for &(name, alias) in entries {
            let checked = library
                .check_named(name, true)
                .map_err(|e| AxiomReport::via(alias, e))?;
            deps.extend(checked.dependencies().map(|d| d.name));
        }
        drop(library);
        let out = self.references(entries, deps)?;
        let imported = Pending::read(out.as_bytes())?;
        let mut fresh = imported.library_with_policy(budget, policy);
        let mut reports = vec![];
        for &(_, alias) in entries {
            reports.push(fresh.check_named(alias, true)?.axiom_report());
        }
        Ok((out, reports))
    }

    fn references(&self, entries: &[(&str, &str)], mut deps: HashSet<NameId>) -> Result<String> {
        let mut aliases = HashSet::new();
        for &(theorem, alias) in entries {
            ensure!(
                aliases.insert(alias)
                    && self.find(alias).is_none()
                    && alias.split('.').all(|s| !s.is_empty()),
                "invalid or conflicting theorem alias {alias}"
            );
            deps.insert(self.theorem(theorem)?.name);
        }
        self.complete_groups(&mut deps);
        let mut w = self.write_deps(&deps, true)?;
        // All declaration names and universe parameters have been emitted.
        // Allocate consecutive wire IDs outside the source ID maps.
        let mut names = w.names.len()..;
        let mut levels = w.levels.len()..;
        for (value, &(theorem, alias)) in (w.terms.len()..).zip(entries) {
            let d = self.theorem(theorem)?;
            let mut name = 0;
            for part in alias.split('.') {
                let next = names.next().unwrap();
                w.row(json!({"in":next,"str":{"pre":name,"str":part}}));
                name = next;
            }
            let params = d
                .level_params
                .iter()
                .map(|p| w.names[p])
                .collect::<Vec<_>>();
            let mut us = vec![];
            for p in &params {
                let id = levels.next().unwrap();
                w.row(json!({"il":id,"param":p}));
                us.push(id);
            }
            w.row(json!({"ie":value,"const":{"name":w.names[&d.name],"us":us}}));
            w.row(json!({"thm":{"name":name,"all":[name],"levelParams":params,"type":w.terms[&d.ty],"value":value}}));
        }
        Ok(w.out)
    }

    pub(super) fn selected(&self, deps: &HashSet<NameId>) -> Result<Pending> {
        Pending::read(self.write_deps(deps, false)?.out.as_bytes())
    }

    /// Build a small, strict input for a source port. Never copy a target
    /// theorem just because it happened to share the original export.
    pub fn export_definitions(&self, roots: &[String]) -> Result<String> {
        self.export_port_inputs(roots, &[])
    }

    /// Only separately identified inductive classes can accompany the
    /// definitions. A proof or an axiom cannot be passed as either kind.
    pub fn export_port_inputs(&self, definitions: &[String], classes: &[String]) -> Result<String> {
        ensure!(
            !definitions.is_empty() || !classes.is_empty(),
            "expected proof inputs"
        );
        let deps = self.definition_closure(
            definitions
                .iter()
                .map(|s| (s.as_str(), s.as_str(), false))
                .chain(classes.iter().map(|s| (s.as_str(), s.as_str(), true))),
            &AxiomPolicy::AirrStrict.into(),
        )?;
        Ok(self.write_deps(&deps, false)?.out)
    }

    pub(super) fn definition_closure<'a>(
        &self,
        roots: impl Iterator<Item = (&'a str, &'a str, bool)>,
        options: &ProofOptions,
    ) -> Result<HashSet<NameId>> {
        let mut checker = options.checker(self);
        let mut checked = HashSet::new();
        let mut deps = HashSet::new();
        for (path, name, class) in roots {
            if checked.insert((name, class)) {
                let root = self
                    .find(name)
                    .ok_or_else(|| anyhow::anyhow!("unknown proof input {name}"))?;
                let def = if class {
                    ensure!(
                        matches!(root.kind, Kind::Inductive { .. }),
                        "{name} is not an inductive instance class"
                    );
                    checker.check_named(name, false)
                } else {
                    checker.check_definition(name)
                }
                .map_err(|e| AxiomReport::via(path, e))?;
                deps.insert(root.name);
                deps.extend(def.dependencies().map(|d| d.name));
            }
        }
        self.complete_groups(&mut deps);
        Ok(deps)
    }

    pub(super) fn extend_selected(
        &self,
        base: Pending,
        mut deps: HashSet<NameId>,
    ) -> Result<Pending> {
        // Only share exact declarations, including their transitive groups.
        // Never allow an imported dependency to redefine a local primitive.
        let mut common = deps
            .iter()
            .filter_map(|&id| {
                let other = base.resolve(self, id).ok()?;
                base.declaration(other).map(|_| (id, other))
            })
            .collect::<Vec<_>>();
        if !common.is_empty() {
            common.sort_unstable_by_key(|(id, _)| id.0);
            let source = self.selected_graph(common.iter().map(|&(id, _)| id));
            let target = base.selected_graph(common.iter().map(|&(_, id)| id));
            for (id, other) in common {
                ensure!(
                    source.nodes[&id].same_content(&target.nodes[&other]),
                    "conflicting imported declaration {}",
                    self.display_name(id)
                );
                deps.remove(&id);
            }
        }
        Pending::read_into(self.write_deps(&deps, false)?.out.as_bytes(), Some(base))
    }

    fn write_deps(&self, deps: &HashSet<NameId>, preserve_order: bool) -> Result<Writer<'_>> {
        let mut writer = self.writer()?;
        if preserve_order {
            // Lowering visits expressions in input order. Reversing two
            // constant leaves on export can turn a checked universe
            // specialization into a deep, cold call during alias replay.
            // Mark only reachable expressions, then emit in the original
            // child-before-parent order. No checked result is serialized.
            for (i, mut word) in self.expression_mask(deps).into_iter().enumerate() {
                while word != 0 {
                    writer.expr(ExprId(i * 64 + word.trailing_zeros() as usize))?;
                    word &= word - 1;
                }
            }
        }
        for d in self.declarations().filter(|d| deps.contains(&d.name)) {
            match &d.kind {
                Kind::Inductive { .. } => {
                    let group = self
                        .group(d.name)
                        .ok_or_else(|| anyhow::anyhow!("missing inductive group"))?;
                    ensure!(
                        group.members().all(|n| deps.contains(n)),
                        "incomplete inductive group"
                    );
                    // A mutually recursive block has several type declarations
                    // but must be written exactly once, in its original order.
                    if group.types[0] == d.name {
                        writer.group(group)?;
                    }
                }
                Kind::Constructor { .. } | Kind::Recursor { .. } => (),
                _ => {
                    let row = writer.decl(d, None)?;
                    writer.row(row);
                }
            }
        }
        Ok(writer)
    }
}

impl Writer<'_> {
    fn group(&mut self, group: &Group) -> Result<()> {
        let env = self.env;
        let mut members = |ids: &[NameId]| {
            ids.iter()
                .map(|n| self.decl(&env.declarations[n], None))
                .collect::<Result<Vec<_>>>()
        };
        let block = json!({
            "types": members(&group.types)?,
            "ctors": members(&group.ctors)?,
            "recs": members(&group.recs)?,
        });
        self.row(json!({"inductive":block}));
        Ok(())
    }

    fn row(&mut self, value: Value) {
        writeln!(self.out, "{value}").unwrap();
    }

    fn name(&mut self, mut n: NameId) -> usize {
        let mut path = vec![];
        while !self.names.contains_key(&n) {
            path.push(n);
            n = match self.env.name(n) {
                Name::Str(pre, _) | Name::Num(pre, _) => *pre,
                Name::Anonymous => unreachable!(),
            };
        }
        let mut pre = self.names[&n];
        for part in path.into_iter().rev() {
            let id = self.names.len();
            self.row(match self.env.name(part) {
                Name::Str(_, s) => json!({"in":id,"str":{"pre":pre,"str":s}}),
                Name::Num(_, i) => json!({"in":id,"num":{"pre":pre,"i":i}}),
                Name::Anonymous => unreachable!(),
            });
            self.names.insert(part, id);
            pre = id;
        }
        pre
    }

    fn names(&mut self, ids: &[NameId]) -> Vec<usize> {
        ids.iter().map(|&n| self.name(n)).collect()
    }

    fn level(&mut self, root: LevelId) -> usize {
        let mut stack = vec![root];
        while let Some(u) = stack.pop() {
            if self.levels.contains_key(&u) {
                continue;
            }
            let id = self.levels.len();
            let row = match *self.env.level(u) {
                Level::Zero => unreachable!(),
                Level::Param(n) => json!({"il":id,"param":self.name(n)}),
                Level::Succ(v) => {
                    let Some(&v) = self.levels.get(&v) else {
                        stack.extend([u, v]);
                        continue;
                    };
                    json!({"il":id,"succ":v})
                }
                Level::Max(a, b) | Level::IMax(a, b) => {
                    if !self.levels.contains_key(&a) || !self.levels.contains_key(&b) {
                        stack.extend([u, b, a]);
                        continue;
                    }
                    let tag = if matches!(self.env.level(u), Level::Max(..)) {
                        "max"
                    } else {
                        "imax"
                    };
                    json!({"il":id,(tag):[self.levels[&a],self.levels[&b]]})
                }
            };
            self.row(row);
            self.levels.insert(u, id);
        }
        self.levels[&root]
    }

    fn expr(&mut self, root: ExprId) -> Result<usize> {
        let mut stack = vec![root];
        while let Some(x) = stack.pop() {
            if self.terms.contains_key(&x) {
                continue;
            }
            let e = self.env.expr(x);
            if e.children().any(|c| !self.terms.contains_key(&c)) {
                stack.push(x);
                stack.extend(e.children());
                continue;
            }
            let id = self.terms.len();
            let row = match e {
                Expr::Sort(u) => json!({"ie":id,"sort":self.level(*u)}),
                Expr::BVar(i) => json!({"ie":id,"bvar":i}),
                Expr::Proj {
                    type_name,
                    index,
                    value,
                } => {
                    json!({"ie":id,"proj":{"idx":index,"struct":self.terms[value],"typeName":self.name(*type_name)}})
                }
                Expr::Nat(digits) => json!({"ie":id,"natVal":digits}),
                Expr::Str(s) => json!({"ie":id,"strVal":s}),
                Expr::App(f, a) => json!({"ie":id,"app":{"fn":self.terms[f],"arg":self.terms[a]}}),
                Expr::Const(n, us) => {
                    let us: Vec<_> = us.iter().map(|&u| self.level(u)).collect();
                    json!({"ie":id,"const":{"name":self.name(*n),"us":us}})
                }
                Expr::Lam(b) | Expr::Forall(b) => {
                    let tag = if matches!(e, Expr::Lam(_)) {
                        "lam"
                    } else {
                        "forallE"
                    };
                    json!({"ie":id,(tag):{"binderInfo":b.info,"name":self.name(b.name),
                        "type":self.terms[&b.domain],"body":self.terms[&b.body]}})
                }
                Expr::Let {
                    name,
                    ty,
                    value,
                    body,
                } => json!({"ie":id,"letE":{
                    "name":self.name(*name),"type":self.terms[ty],"value":self.terms[value],
                    "body":self.terms[body],"nondep":false}}),
            };
            self.row(row);
            self.terms.insert(x, id);
        }
        Ok(self.terms[&root])
    }

    fn decl(&mut self, d: &Declaration, replacement: Option<ExprId>) -> Result<Value> {
        let (tag, mut fields) = match &d.kind {
            Kind::Theorem { value, all } => (
                "thm",
                json!({"value":self.expr(replacement.unwrap_or(*value))?, "all":self.names(all)}),
            ),
            Kind::Definition {
                value,
                safety,
                hints,
                all,
            } => (
                "def",
                json!({"value":self.expr(*value)?, "safety":safety, "hints":hints, "all":self.names(all)}),
            ),
            Kind::Axiom { is_unsafe: false } => ("axiom", json!({"isUnsafe":false})),
            Kind::Quotient(kind) => ("quot", json!({"kind":kind})),
            Kind::Opaque {
                value,
                is_unsafe,
                all,
            } => (
                "opaque",
                json!({"value":self.expr(*value)?, "isUnsafe":is_unsafe, "all":self.names(all)}),
            ),
            Kind::Inductive {
                num_params,
                num_indices,
                num_nested,
                is_rec,
                is_reflexive,
                is_unsafe,
                all,
                ctors,
            } => (
                "",
                json!({"numParams":num_params,"numIndices":num_indices,"numNested":num_nested,
                    "isRec":is_rec,"isReflexive":is_reflexive,"isUnsafe":is_unsafe,
                    "all":self.names(all),"ctors":self.names(ctors)}),
            ),
            Kind::Constructor {
                induct,
                index,
                num_params,
                num_fields,
                is_unsafe,
            } => (
                "",
                json!({"induct":self.name(*induct),"cidx":index,"numParams":num_params,
                    "numFields":num_fields,"isUnsafe":is_unsafe}),
            ),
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
                let mut rows = vec![];
                for rule in rules {
                    rows.push(json!({"ctor":self.name(rule.ctor),"nfields":rule.num_fields,"rhs":self.expr(rule.rhs)?}));
                }
                (
                    "",
                    json!({"numParams":num_params,"numIndices":num_indices,"numMotives":num_motives,
                    "numMinors":num_minors,"k":k,"isUnsafe":is_unsafe,"all":self.names(all),"rules":rows}),
                )
            }
            _ => bail!("unsupported declaration for proof export"),
        };
        fields["name"] = json!(self.name(d.name));
        fields["levelParams"] = json!(self.names(&d.level_params));
        fields["type"] = json!(self.expr(d.ty)?);
        Ok(if tag.is_empty() {
            fields
        } else {
            json!({(tag):fields})
        })
    }
}
