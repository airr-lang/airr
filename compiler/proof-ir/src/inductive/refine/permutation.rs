//! Elaborate indices and list relations in the same telescope as the proof.
use super::*;
use sets::Binding;

impl Builder {
    pub(in crate::inductive) fn scoped_term(
        &mut self,
        mut atom: &[ProofPath],
        types: &domains::Domains<'_>,
        scope: &[Binding<'_>],
        expected: ExprId,
        annotation: Option<&Annotation<'_>>,
    ) -> Result<ExprId> {
        let mut fuel = kernel::TERM_LIMIT;
        let mut a = Attempt::new(self, types.locals, types.telescope, types.nat, &mut fuel);
        a.annotation = annotation;
        let mut slots = (0..types.locals.len())
            .map(|i| a.push(Part::Local(i)))
            .collect::<Result<Vec<_>>>()?;
        let prop = a.b.node(Expr::Sort(LevelId(0)));
        for binding in scope {
            if let Some((name, ty)) = binding {
                a.bind(name, *ty, &mut slots)?;
            } else {
                // Implication premises still occupy a de Bruijn slot.
                a.bind(&format!("#{}", slots.len()), prop, &mut slots)?;
            }
        }
        let term = a.push(Part::Hole(None))?;
        // A cursor's index type List<A> can refer to an outer or local binder.
        let want = a.read(expected, &slots, 0)?;
        a.fill(term, want, &mut atom, 0, false, 0, &slots)?;
        ensure!(atom.is_empty(), "unexpected argument after scoped term");
        a.emit(term, 0)
    }
}

impl Attempt<'_> {
    pub(super) fn container_split(
        &mut self,
        split: &ProofSplit,
        i: usize,
        want: Id,
        slots: &mut Vec<Id>,
        script: &mut Script<'_, '_>,
    ) -> Result<Id> {
        let subject = slots[i];
        let ty = self.read(self.telescope[i].1, &slots[..i], 0)?;
        let error = || {
            format!(
                "expected a supported data type or list relation proof, got {}",
                split.subject
            )
        };
        let mut family = ty;
        let mut indices = Vec::new();
        while let Some((f, arg)) = self.application(family)? {
            indices.push(arg);
            family = f;
        }
        indices.reverse();
        let Part::Leaf(id) = self.parts[family] else {
            bail!("{}", error());
        };
        let Expr::Const(family_name, ref us) = self.b.exprs[id.0] else {
            bail!("{}", error());
        };
        let mut levels = us.to_vec();
        let Some(Kind::Inductive {
            num_params,
            num_indices,
            ..
        }) = self.b.declarations.get(&family_name).map(|d| &d.kind)
        else {
            bail!("{}", error())
        };
        let (arity, n) = (*num_params as usize, *num_indices as usize);
        ensure!(indices.len() == arity + n, "{}", error());
        let params = indices.drain(..arity).collect::<Vec<_>>();

        // A branch must not solve a shared metavariable with its local proof.
        let checkpoint = self.b.exprs.len();
        self.emit(want, 0)?;
        self.b.exprs.truncate(checkpoint);
        let (major, domains) = if n == 0 {
            ensure!(
                self.std_container(family)?
                    || self.named_leaf(family, "Std.Legacy.Range")?
                    || self.named_leaf(family, "List.Cursor")?
                    || matches!(
                        state::label(&self.b.names, family_name).as_str(),
                        "List" | "Option" | "Bool" | "Prod" | "Sum" | "Except" | "Vector"
                    ),
                "{}",
                error()
            );
            // Eliminate into Prop, preserving each parameter's universe.
            levels.insert(0, LevelId(0));
            (vec![subject], vec![ty])
        } else {
            // Fixed parameters (including a comparison relation) stay
            // outside the motive. Abstract the indices and the evidence.
            ensure!(levels.len() == 1 && matches!(arity, 1 | 2), "{}", error());
            let mut seen = std::collections::HashSet::new();
            let count = if n == 2 { "two".into() } else { n.to_string() };
            ensure!(
                indices
                    .iter()
                    .all(|&id| matches!(self.parts[id], Part::Local(s) if seen.insert(s))),
                "{} induction requires {count} distinct list variables",
                state::label(&self.b.names, family_name)
            );
            let predicate = self.applications(family, &params)?;
            let vars = (0..n)
                .rev()
                .map(|j| self.push(Part::Bound(j)))
                .collect::<Result<Vec<_>>>()?;
            let domain = self.applications(predicate, &vars)?;
            // Each index is a distinct local. Its telescope entry retains
            // the actual domain (A or List<A>), even in a mixed family.
            let mut domains = Vec::with_capacity(n + 1);
            for &index in &indices {
                domains.push(self.infer(index, slots, &mut vec![], 0)?);
            }
            domains.push(domain);
            indices.push(subject);
            (indices, domains)
        };
        // Abstract the indices and the evidence under quantifiers, leaving
        // all other parameters fixed. Containers abstract only the value.
        let mut motive = want;
        for (index, &local) in major.iter().rev().enumerate() {
            let var = self.push(Part::Bound(index))?;
            motive = self.replace(motive, local, var, var, 0)?.1;
        }
        for domain in domains.into_iter().rev() {
            motive = self.push(Part::Lambda(domain, motive))?;
        }
        let name = self.b.name(family_name, "rec");
        let path = state::label(&self.b.names, name).replace("::", ".");
        let rec = self.b.declarations.get(&name).context("missing recursor")?;
        let Kind::Recursor { rules, .. } = &rec.kind else {
            bail!("expected a recursor");
        };
        let shape = rules
            .iter()
            .map(|r| {
                let label = state::label(&self.b.names, r.ctor);
                (
                    label.rsplit("::").next().unwrap().to_owned(),
                    r.num_fields as usize,
                )
            })
            .collect::<Vec<_>>();
        ensure!(
            rec.level_params.len() == levels.len(),
            "invalid recursor universes for {path}"
        );
        let mut template = implicit::Implicits {
            level_params: rec.level_params.clone(),
            levels: levels.clone(),
            ..Default::default()
        };
        let forall = |b: &Builder, id: ExprId| -> Result<(ExprId, ExprId)> {
            let Expr::Forall(f) = &b.exprs[id.0] else {
                bail!("expected a recursor binder");
            };
            Ok((f.domain, f.body))
        };
        let mut ty = rec.ty;
        let outer = slots.len();
        let mut args = params;
        args.push(motive);
        for _ in &args {
            ty = forall(self.b, ty)?.1;
        }
        ensure!(
            split.branches.len() == shape.len(),
            "expected {} branches for {path}",
            shape.len()
        );
        for (branch, (label, fields_count)) in split.branches.iter().zip(shape) {
            ensure!(branch.label.text == label, "expected {label} branch");
            let (mut minor, next) = forall(self.b, ty)?;
            ty = next;
            let prefix = args.len();
            let mut fields = Vec::new();
            while let Expr::Forall(binder) = &self.b.exprs[minor.0] {
                let j = fields.len();
                let domain = binder.domain;
                minor = binder.body;
                let domain = self.read_template(domain, &args, 0, 0, &mut template)?;
                fields.push(domain);
                if split.induction || j < fields_count {
                    let param = branch
                        .params
                        .get(j)
                        .with_context(|| format!("missing {label} branch argument {}", j + 1))?;
                    let ty = self.emit(domain, 0)?;
                    self.bind(param, ty, slots)?;
                    args.push(slots[outer + j]);
                } else {
                    // In cases, the final hypotheses are ignored by the
                    // minor premise and never enter the source context.
                    args.push(self.push(Part::Hole(None))?);
                }
            }
            ensure!(
                branch.params.len() == slots.len() - outer,
                "unexpected {label} branch argument"
            );
            let target = self.read_template(minor, &args, 0, 0, &mut template)?;
            args.truncate(prefix);
            let mut value = self.block(
                target,
                &branch.steps,
                Some(&branch.label),
                Some(branch.end),
                slots,
                script,
            )?;
            self.truncate_scope(outer, slots);
            for domain in fields.into_iter().rev() {
                value = self.push(Part::Lambda(domain, value))?;
            }
            args.push(value);
        }
        args.extend(major);
        let rec = self.leaf(Expr::Const(name, levels.into_boxed_slice()))?;
        self.applications(rec, &args)
    }
}
