//! Elaborate a rule with two implicit propositions, an imported witness
//! and a local proof. The source fixes both propositions before selection.
//! No instance or open term is shared between theorem scopes.
use super::*;

impl Scope<'_> {
    pub(super) fn implication(
        &self,
        name: &str,
        options: ProofOptions,
        mut b: Builder,
        names: Vec<NameId>,
        mut binders: Vec<(NameId, ExprId, BinderInfo)>,
    ) -> Result<(Goal, Option<Term>)> {
        let (h, left, right) = self.eq.premise.as_ref().context("missing local premise")?;
        let EquationEvidence::Apply(terms) = &self.eq.evidence else {
            bail!("expected a rule applied to the premise")
        };
        let [rule, theorem, args @ .., proof] = terms.as_slice() else {
            bail!("expected a theorem application")
        };
        ensure!(proof.text == *h, "expected local premise {h}");
        let domain = self.equation(&mut b, left, right, 0)?;
        binders.push((b.name(NameId(0), h), domain, BinderInfo::Default));
        // Rebuild under the extra binder. In particular, h cannot occur in
        // its own domain and the equation never comes from the chosen lemma.
        let premise = self.equation(&mut b, left, right, 1)?;
        let target = self.equation(&mut b, &self.eq.lhs, &self.eq.rhs, 1)?;
        let witness = self.specialize(&mut b, theorem, args)?;
        let rule = b.node(Expr::Const(self.symbols[rule.text.as_str()], Box::new([])));
        let hypothesis = b.node(Expr::BVar(0));
        let candidate = b.apply(rule, &[premise, target, witness, hypothesis]);
        let mut ty = target;
        for (label, param, info) in binders.into_iter().rev() {
            ty = b.binder(label, param, ty, info, false);
        }
        let (goal, term) = b.open_theorem_with_policy(name, names, ty, Some(candidate), options)?;
        ensure!(
            goal.equality_sides().is_some(),
            "expected the standard Eq group"
        );
        Ok((goal, term))
    }
}

fn lookup(slots: &[usize], index: u64, under: usize) -> Result<usize> {
    let i = usize::try_from(index)?
        .checked_sub(under)
        .context("dependent result is not a type parameter")?;
    slots
        .iter()
        .rev()
        .nth(i)
        .copied()
        .context("invalid parameter index")
}

impl Scope<'_> {
    fn slot(&self, p: &ProofPath) -> Result<usize> {
        self.eq
            .params
            .get_index_of(p.text.as_str())
            .with_context(|| format!("unknown argument {}", p.text))
    }

    fn var(&self, b: &mut Builder, slot: usize, under: usize) -> ExprId {
        b.node(Expr::BVar((self.eq.params.len() + under - 1 - slot) as u64))
    }

    fn equation(
        &self,
        b: &mut Builder,
        left: &[ProofPath],
        right: &[ProofPath],
        under: usize,
    ) -> Result<ExprId> {
        let (lhs, carrier, level) = self.expression(b, left, under)?;
        let (rhs, _, _) = self.expression(b, right, under)?;
        let eq = b.node(Expr::Const(self.equality, Box::new([level])));
        Ok(b.apply(eq, &[carrier, lhs, rhs]))
    }

    // Infer a local value or the nondependent residual arrow of a partially
    // applied definition. Domain and result slots come from its telescope.
    fn expression(
        &self,
        b: &mut Builder,
        nodes: &[ProofPath],
        under: usize,
    ) -> Result<(ExprId, ExprId, LevelId)> {
        let params = &self.eq.params;
        let head = nodes[0].text.as_str();
        if let Some((i, _, kind)) = params.get_full(head) {
            let Value(t) = *kind else {
                bail!("expected a local value {head}")
            };
            ensure!(nodes.len() == 1, "unexpected arguments to {head}");
            return Ok((self.var(b, i, under), self.var(b, t, under), self.levels[t]));
        }
        let id = self.symbols[head];
        let args = nodes[1..]
            .iter()
            .map(|p| self.slot(p))
            .collect::<Result<Vec<_>>>()?;
        let (us, mut slots, ty) = b.infer_arguments(id, params, self.levels, &args)?;
        slots.extend(args);
        let Expr::Forall(pi) = &b.exprs[ty.0] else {
            bail!("expected a function result for {head}")
        };
        let (Expr::BVar(src), Expr::BVar(dst)) = (&b.exprs[pi.domain.0], &b.exprs[pi.body.0])
        else {
            bail!("expected type variables in function result")
        };
        let (input, output) = (lookup(&slots, *src, 0)?, lookup(&slots, *dst, 1)?);
        ensure!(
            matches!(params[input], Sort) && matches!(params[output], Sort),
            "expected a simple arrow"
        );
        let level = b.level(Level::IMax(self.levels[input], self.levels[output]));
        let domain = self.var(b, input, under);
        let codomain = self.var(b, output, under + 1);
        let ty = b.pi(NameId(0), domain, codomain);
        let f = b.node(Expr::Const(id, us.into()));
        let args = slots
            .into_iter()
            .map(|i| self.var(b, i, under))
            .collect::<Vec<_>>();
        Ok((b.apply(f, &args), ty, level))
    }

    fn specialize(&self, b: &mut Builder, head: &ProofPath, args: &[ProofPath]) -> Result<ExprId> {
        let name = self.symbols[head.text.as_str()];
        let d = &b.declarations[&name];
        ensure!(
            matches!(d.kind, Kind::Theorem { .. }),
            "expected an imported theorem"
        );
        let mut ty = d.ty;
        let mut args = args
            .iter()
            .map(|p| self.slot(p))
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .peekable();
        let mut slots = Vec::new();
        let mut levels = HashMap::new();
        let mut fuel = kernel::TERM_LIMIT;
        while let Expr::Forall(pi) = &b.exprs[ty.0] {
            fuel = fuel
                .checked_sub(1)
                .context("instance search limit exceeded")?;
            let actual = if pi.info == BinderInfo::InstImplicit {
                let Expr::App(f, x) = b.exprs[pi.domain.0] else {
                    bail!("expected a unary instance")
                };
                let (Expr::Const(class, _), Expr::BVar(i)) = (&b.exprs[f.0], &b.exprs[x.0]) else {
                    bail!("expected class applied to a type parameter")
                };
                let input = lookup(&slots, *i, 0)?;
                let explicit = args.next_if(|i| matches!(self.eq.params[*i], Instance { .. }));
                self.instance(b, *class, input, explicit, &mut fuel)?
            } else {
                let arg = args.next().context("missing theorem argument")?;
                if let Expr::Sort(l) = b.exprs[pi.domain.0] {
                    ensure!(
                        matches!(self.eq.params[arg], Sort),
                        "expected a type argument"
                    );
                    let Level::Param(u) = b.levels[l.0] else {
                        bail!("expected a universe parameter")
                    };
                    let level = self.levels[arg];
                    ensure!(
                        levels.insert(u, level).is_none_or(|old| old == level),
                        "inconsistent universe arguments"
                    );
                }
                arg
            };
            slots.push(actual);
            ty = pi.body;
        }
        ensure!(args.next().is_none(), "extra theorem argument");
        let us = d
            .level_params
            .iter()
            .map(|u| {
                levels
                    .get(u)
                    .copied()
                    .context("cannot infer theorem universe")
            })
            .collect::<Result<Vec<_>>>()?;
        let f = b.node(Expr::Const(name, us.into()));
        let args = slots
            .into_iter()
            .map(|i| self.var(b, i, 1))
            .collect::<Vec<_>>();
        Ok(b.apply(f, &args))
    }

    fn instance(
        &self,
        b: &Builder,
        class: NameId,
        input: usize,
        explicit: Option<usize>,
        fuel: &mut usize,
    ) -> Result<usize> {
        let params = &self.eq.params;
        let matches = |i| match params[i] {
            Instance { class: c, input: t } if t == input => {
                self.symbols[self.eq.classes[c].text.as_str()] == class
            }
            _ => false,
        };
        if let Some(i) = explicit {
            ensure!(
                matches(i),
                "wrong explicit instance {}",
                params.get_index(i).unwrap().0
            );
            return Ok(i);
        }
        *fuel = fuel
            .checked_sub(params.len())
            .context("instance search limit exceeded")?;
        let mut candidates = (0..params.len()).filter(|&i| matches(i));
        let first = candidates.next();
        let second = candidates.next();
        if let (Some(i), None) = (first, second) {
            return Ok(i);
        }
        let label = |i| *params.get_index(i).unwrap().0;
        let Name::Str(_, family) = &b.names[class.0] else {
            bail!("expected named instance class")
        };
        if let (Some(a), Some(b)) = (first, second) {
            bail!(
                "ambiguous instance {family}<{}>: {}, {}",
                label(input),
                label(a),
                label(b)
            );
        }
        bail!("missing instance {family}<{}>", label(input))
    }
}
