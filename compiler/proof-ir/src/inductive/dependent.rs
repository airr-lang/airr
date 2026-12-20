//! Build the source statement before running a tactic. Only the checked closure
//! of definitions and proofs mentioned by the source enters the goal.
use super::*;
use crate::frontend::Parameter::{self, *};
use anyhow::bail;
use std::collections::{BTreeMap, HashMap, HashSet};

mod instances;

struct Scope<'a> {
    eq: &'a DependentEquation<'a>,
    symbols: &'a HashMap<&'a str, NameId>,
    levels: &'a [LevelId],
    equality: NameId,
}

impl DependentEquation<'_> {
    fn explicit(&self) -> Option<&[ProofPath]> {
        match &self.evidence {
            EquationEvidence::Refl(term) => Some(term),
            _ => None,
        }
    }

    /// The host can load the union of public roots from one sharded index.
    /// Always resolve through the module namespace, even for dependencies
    /// already present in another root's closure.
    pub fn references(&self) -> Result<impl Iterator<Item = &ProofPath>> {
        Ok(self.imports()?.into_iter().map(|(path, _)| path))
    }

    fn imports(&self) -> Result<Vec<(&ProofPath, bool)>> {
        let mut imports = Vec::new();
        for nodes in [
            Some(self.lhs.as_slice()),
            Some(self.rhs.as_slice()),
            self.explicit(),
            self.premise.as_ref().map(|(_, x, _)| x.as_slice()),
            self.premise.as_ref().map(|(_, _, y)| y.as_slice()),
        ]
        .into_iter()
        .flatten()
        {
            let head = &nodes[0];
            ensure!(
                nodes.len() == head.arity + 1 && nodes[1..].iter().all(|p| p.arity == 0),
                "expected local arguments in dependent application"
            );
            if self.params.contains_key(head.text.as_str()) {
                continue;
            }
            imports.push((head, true));
        }
        imports.extend(self.classes.iter().map(|class| (class, false)));
        if let EquationEvidence::Apply(terms) = &self.evidence {
            let [rule, theorem, args @ .., h] = terms.as_slice() else {
                bail!("expected a rule, theorem application and local premise");
            };
            ensure!(
                rule.arity == 2
                    && theorem.arity == args.len()
                    && args.iter().all(|p| p.arity == 0)
                    && h.arity == 0,
                "expected rule(theorem(arguments), premise)"
            );
            imports.extend([(rule, false), (theorem, false)]);
        }
        Ok(imports)
    }

    pub fn open<'e>(
        &self,
        name: &str,
        options: impl Into<ProofOptions>,
        mut resolve: impl FnMut(&ProofPath) -> Result<(&'e Pending, &'e str)>,
    ) -> Result<(Goal, Option<Term>)> {
        let options = options.into();
        let explicit = self.explicit();
        let mut source: Option<&Pending> = None;
        let mut globals = BTreeMap::new();
        for (head, definition) in self.imports()? {
            let (env, path) = resolve(head)?;
            if let Some(previous) = source {
                ensure!(
                    std::ptr::eq(previous, env),
                    "dependent application needs one proof environment"
                );
            }
            source = Some(env);
            globals.entry(head.text.as_str()).or_insert((path, false)).1 |= definition;
        }
        let mut symbols = HashMap::new();
        let mut b = if let Some(env) = source {
            let mut checker = options.checker(env);
            let mut deps = HashSet::new();
            for &(path, definition) in globals.values() {
                let checked = if definition {
                    checker.check_definition(path)
                } else {
                    checker.check_named(path, false)
                }
                .map_err(|e| AxiomReport::via(name, e))?;
                deps.extend(checked.dependencies().map(|d| d.name));
                deps.insert(env.find(path).context("missing imported declaration")?.name);
            }
            env.complete_groups(&mut deps);
            let selected = env.selected(&deps)?;
            for (alias, (path, _)) in globals {
                symbols.insert(
                    alias,
                    selected
                        .find(path)
                        .context("missing imported declaration")?
                        .name,
                );
            }
            Builder::from(selected)
        } else {
            Builder::new()
        };

        // Each Sort(_) introduces a distinct universe, also when the family
        // domain and codomain happen to have the same universe at a use site.
        let mut levels = vec![];
        let mut names = vec![];
        let mut binders = vec![];
        for (i, (&label, &param)) in self.params.iter().enumerate() {
            let var = |b: &mut Builder, slot: usize| b.node(Expr::BVar((i - 1 - slot) as u64));
            let (ty, info) = match param {
                Sort | Family(_) => {
                    let u = b.name(NameId(0), &format!("u_{}", i + 1));
                    let level = b.level(Level::Param(u));
                    names.push(u);
                    levels.push(level);
                    let sort = b.node(Expr::Sort(level));
                    let ty = if let Family(input) = param {
                        let domain = var(&mut b, input);
                        b.pi(NameId(0), domain, sort)
                    } else {
                        sort
                    };
                    (ty, BinderInfo::Implicit)
                }
                Instance { class, input } => {
                    let head = symbols[self.classes[class].text.as_str()];
                    ensure!(
                        matches!(b.declarations[&head].kind, Kind::Inductive { .. }),
                        "expected an inductive instance class"
                    );
                    let class = b.node(Expr::Const(head, Box::new([levels[input]])));
                    let arg = var(&mut b, input);
                    (b.node(Expr::App(class, arg)), BinderInfo::InstImplicit)
                }
                Value(index) => (var(&mut b, index), BinderInfo::Default),
                Function {
                    binder,
                    input,
                    output,
                    fixed,
                } => {
                    let domain = var(&mut b, input);
                    let mut body = b.node(Expr::BVar((i - output) as u64));
                    if matches!(self.params[output], Family(_)) {
                        let arg = b.node(Expr::BVar(fixed.map_or(0, |j| (i - j) as u64)));
                        body = b.node(Expr::App(body, arg));
                    }
                    let binder = binder.map_or(NameId(0), |s| b.name(NameId(0), s));
                    (b.pi(binder, domain, body), BinderInfo::Default)
                }
            };
            binders.push((b.name(NameId(0), label), ty, info));
        }
        if self.premise.is_some() {
            let equality = b.path("Eq")?;
            ensure!(
                b.declarations.contains_key(&equality),
                "missing equality declaration"
            );
            let scope = Scope {
                eq: self,
                symbols: &symbols,
                levels: &levels,
                equality,
            };
            return scope.implication(name, options, b, names, binders);
        }
        let var = |b: &mut Builder, slot: usize| {
            b.node(Expr::BVar((self.params.len() - 1 - slot) as u64))
        };
        let mut expression = |nodes: &[ProofPath]| -> Result<_> {
            let head = nodes[0].text.as_str();
            let args = nodes[1..]
                .iter()
                .map(|p| {
                    self.params
                        .get_index_of(p.text.as_str())
                        .with_context(|| format!("unknown argument {}", p.text))
                })
                .collect::<Result<Vec<_>>>()?;
            let mut values = args.iter().map(|&i| var(&mut b, i)).collect::<Vec<_>>();
            if let Some((i, _, &param)) = self.params.get_full(head) {
                let (ty, level) = match (param, values.as_slice()) {
                    (Value(t), []) => (var(&mut b, t), levels[t]),
                    (Function { output, fixed, .. }, [x]) => {
                        let codomain = var(&mut b, output);
                        let ty = if matches!(self.params[output], Family(_)) {
                            let index = fixed.map_or(*x, |j| var(&mut b, j));
                            b.node(Expr::App(codomain, index))
                        } else {
                            codomain
                        };
                        (ty, levels[output])
                    }
                    _ => bail!("invalid value application {head}"),
                };
                let f = var(&mut b, i);
                return Ok((b.apply(f, &values), Some((ty, level))));
            }
            let global = symbols[head];
            let (us, implicit, _) = b.infer_arguments(global, &self.params, &levels, &args)?;
            let f = b.node(Expr::Const(global, us.into()));
            let mut all = implicit
                .into_iter()
                .map(|i| var(&mut b, i))
                .collect::<Vec<_>>();
            all.append(&mut values);
            Ok((b.apply(f, &all), None))
        };
        let (lhs, left) = expression(&self.lhs)?;
        let (rhs, right) = expression(&self.rhs)?;
        let carrier = left
            .or(right)
            .context("expected a local side to infer the equality type")?;
        let candidate = explicit
            .map(|nodes| expression(nodes).map(|p| p.0))
            .transpose()?;
        b.equation_with_policy(
            name,
            names,
            binders,
            carrier,
            [lhs, rhs],
            candidate,
            options,
        )
    }
}

impl Builder {
    // Match leading implicit types and families against the explicit argument
    // domains in the imported telescope. Slots are ordered by declaration,
    // independent of the order in which the source declared its generics.
    fn infer_arguments(
        &self,
        global: NameId,
        params: &IndexMap<&str, Parameter<'_>>,
        levels: &[LevelId],
        args: &[usize],
    ) -> Result<(Vec<LevelId>, Vec<usize>, ExprId)> {
        let d = &self.declarations[&global];
        let expr = |id: ExprId| &self.exprs[id.0];
        let mut ty = d.ty;
        let mut formal = Vec::new();
        while let Expr::Forall(binder) = expr(ty) {
            if binder.info == BinderInfo::Default {
                break;
            }
            ensure!(
                binder.info != BinderInfo::InstImplicit,
                "missing type class instance"
            );
            let sort = match expr(binder.domain) {
                Expr::Forall(pi) => expr(pi.body),
                other => other,
            };
            let Expr::Sort(u) = sort else {
                bail!("unsupported implicit parameter")
            };
            let Level::Param(u) = self.levels[u.0] else {
                bail!("expected a universe parameter")
            };
            formal.push(u);
            ty = binder.body;
        }
        let mut universes = HashMap::new();
        let mut implicit = vec![None; formal.len()];
        for (i, &arg) in args.iter().enumerate() {
            let Expr::Forall(pi) = expr(ty) else {
                bail!("too many arguments")
            };
            ensure!(
                pi.info == BinderInfo::Default,
                "unexpected implicit parameter"
            );
            let mut assign = |id: ExprId, under: usize, actual: usize| -> Result<()> {
                let Expr::BVar(index) = expr(id) else {
                    bail!("expected an implicit type variable")
                };
                let slot = (formal.len() + i + under)
                    .checked_sub(1 + usize::try_from(*index)?)
                    .and_then(|j| implicit.get_mut(j))
                    .context("invalid implicit parameter")?;
                ensure!(
                    slot.replace(actual).is_none_or(|old| old == actual),
                    "inconsistent implicit type arguments"
                );
                Ok(())
            };
            match (expr(pi.domain), params[arg]) {
                (Expr::Sort(level), Sort) => {
                    let Level::Param(u) = self.levels[level.0] else {
                        bail!("expected a universe parameter")
                    };
                    let l = levels[arg];
                    ensure!(
                        universes.insert(u, l).is_none_or(|old| old == l),
                        "inconsistent universe arguments"
                    );
                }
                (Expr::BVar(_), Value(t)) => assign(pi.domain, 0, t)?,
                (
                    Expr::Forall(f),
                    Function {
                        input,
                        output,
                        fixed,
                        ..
                    },
                ) => {
                    assign(f.domain, 0, input)?;
                    match (expr(f.body), params[output]) {
                        (Expr::App(family, x), Family(_)) if matches!(expr(*x), Expr::BVar(0)) => {
                            ensure!(
                                fixed.is_none(),
                                "expected the result family at the function argument"
                            );
                            assign(*family, 1, output)?
                        }
                        (Expr::BVar(_), Sort) => assign(f.body, 1, output)?,
                        _ => bail!("incompatible function result"),
                    }
                }
                _ => bail!("unexpected dependent argument"),
            }
            ty = pi.body;
        }
        let implicit = implicit
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .context("cannot infer implicit parameter")?;
        for (u, &t) in formal.into_iter().zip(&implicit) {
            ensure!(
                universes
                    .insert(u, levels[t])
                    .is_none_or(|old| old == levels[t]),
                "inconsistent universe arguments"
            );
        }
        let us = d
            .level_params
            .iter()
            .map(|u| {
                universes
                    .get(u)
                    .copied()
                    .context("cannot infer universe parameter")
            })
            .collect::<Result<_>>()?;
        Ok((us, implicit, ty))
    }
}
