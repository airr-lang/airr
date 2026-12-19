//! Elaborate List.Perm in the same telescope as its proof and annotations.
use super::*;
use sets::Binding;

impl Builder {
    pub(in crate::inductive) fn list_domain(
        &mut self,
        elements: &[ProofPath],
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        scope: &[Binding<'_>],
        nat: ExprId,
        int: Option<ExprId>,
    ) -> Result<ExprId> {
        // Read prefix types from right to left. Nested List preserves the
        // universe, while a zipped pair takes the maximum of its two levels.
        let mut stack = Vec::<(LevelId, ExprId)>::new();
        for element in elements.iter().rev() {
            let item = match (element.text.as_str(), element.arity) {
                ("Nat", 0) => (LevelId(0), nat),
                ("Int", 0) => (LevelId(0), int.context("missing Int library")?),
                ("Bool", 0) => {
                    let name = self.path("Bool")?;
                    (LevelId(0), self.node(Expr::Const(name, Box::new([]))))
                }
                (ProofPath::LIST, 1) => {
                    let (u, a) = stack.pop().context("missing List element")?;
                    (u, self.list_type(u, a)?)
                }
                (ProofPath::PRODUCT, 2) => {
                    let (u, a) = stack.pop().context("missing first component")?;
                    let (v, b) = stack.pop().context("missing second component")?;
                    let name = self.path("Prod")?;
                    let prod = self.node(Expr::Const(name, Box::new([u, v])));
                    (self.product_level(u, v), self.apply(prod, &[a, b]))
                }
                (name, 0) => {
                    let (i, ty) = operators::local_type(name, locals, telescope, scope)
                        .with_context(|| format!("unknown List element type {name}"))?;
                    let Expr::Sort(sort) = self.exprs[ty.0] else {
                        bail!("expected a List element type, got {name}");
                    };
                    let Level::Succ(u) = self.levels[sort.0] else {
                        bail!("List requires a Type parameter");
                    };
                    let index = locals.len() + scope.len() - 1 - i;
                    (u, self.node(Expr::BVar(index as u64)))
                }
                _ => bail!("expected a List element type"),
            };
            stack.push(item);
        }
        let [(u, a)] = stack[..] else {
            bail!("expected a List element type")
        };
        self.list_type(u, a)
    }

    fn list_type(&mut self, u: LevelId, a: ExprId) -> Result<ExprId> {
        let name = self.path("List")?;
        let list = self.node(Expr::Const(name, Box::new([u])));
        Ok(self.node(Expr::App(list, a)))
    }

    pub(super) fn product_level(&mut self, u: LevelId, v: LevelId) -> LevelId {
        if self.levels[u.0] == self.levels[v.0] {
            u
        } else {
            self.level(Level::Max(u, v))
        }
    }

    pub(in crate::inductive) fn list_permutation(
        &mut self,
        mut atom: &[ProofPath],
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        scope: &[Binding<'_>],
        nat: ExprId,
    ) -> Result<ExprId> {
        let mut fuel = kernel::TERM_LIMIT;
        let mut a = Attempt::new(self, locals, telescope, nat, &mut fuel);
        let mut slots = (0..locals.len())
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
        let want = a.push(Part::Leaf(prop))?;
        a.fill(term, want, &mut atom, 0, false, 0, &slots)?;
        ensure!(atom.is_empty(), "unexpected List.Perm argument");
        a.emit(term, 0)
    }
}

impl Attempt<'_> {
    pub(super) fn list_split(
        &mut self,
        split: &ProofSplit,
        i: usize,
        want: Id,
        slots: &mut Vec<Id>,
        script: &mut Script<'_, '_>,
    ) -> Result<Id> {
        let subject = slots[i];
        let ty = self.read(self.telescope[i].1, &slots[..i], 0)?;
        let error = || format!("expected a list or List::Perm proof, got {}", split.subject);
        let (f, arg) = self.application(ty)?.with_context(error)?;
        let (family, carrier, indices) = if self.named_leaf(f, "List")? {
            (f, arg, None)
        } else {
            let (predicate, xs) = self.application(f)?.with_context(error)?;
            let (family, carrier) = self.application(predicate)?.with_context(error)?;
            ensure!(self.named_leaf(family, "List.Perm")?, "{}", error());
            ensure!(
                matches!((self.parts[xs], self.parts[arg]), (Part::Local(l), Part::Local(r)) if l != r),
                "List::Perm induction requires two distinct list variables"
            );
            (family, carrier, Some((predicate, xs, arg)))
        };
        let Part::Leaf(id) = self.parts[family] else {
            bail!("{}", error());
        };
        let Expr::Const(_, ref us) = self.b.exprs[id.0] else {
            bail!("{}", error());
        };
        let [level] = **us else {
            bail!("expected one List universe");
        };

        // A branch must not solve a shared metavariable with its local proof.
        let checkpoint = self.b.exprs.len();
        self.emit(want, 0)?;
        self.b.exprs.truncate(checkpoint);
        let list = self.leaf(Expr::Const(self.global("List")?, Box::new([level])))?;
        let list = self.push(Part::App(list, carrier))?;
        let mut major = vec![subject];
        let mut domains = vec![list];
        let (path, levels) = if let Some((predicate, xs, ys)) = indices {
            major = vec![xs, ys, subject];
            let l = self.push(Part::Bound(1))?;
            let r = self.push(Part::Bound(0))?;
            let domain = self.applications(predicate, &[l, r])?;
            domains.extend([list, domain]);
            ("List.Perm.rec", vec![level])
        } else {
            ("List.rec", vec![LevelId(0), level])
        };
        // Abstract the indices and the evidence under quantifiers, leaving
        // all other parameters fixed. List.rec abstracts only the list.
        let mut motive = want;
        for (index, &local) in major.iter().rev().enumerate() {
            let var = self.push(Part::Bound(index))?;
            motive = self.replace(motive, local, var, var, 0)?.1;
        }
        for domain in domains.into_iter().rev() {
            motive = self.push(Part::Lambda(domain, motive))?;
        }
        let name = self.global(path)?;
        let rec = self
            .b
            .declarations
            .get(&name)
            .context("missing list recursor")?;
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
        let &param = rec.level_params.last().context("missing list universe")?;
        let mut template = implicit::Implicits {
            universe: Some((param, level)),
            ..Default::default()
        };
        let forall = |b: &Builder, id: ExprId| -> Result<(ExprId, ExprId)> {
            let Expr::Forall(f) = &b.exprs[id.0] else {
                bail!("expected a list recursor binder");
            };
            Ok((f.domain, f.body))
        };
        let mut ty = forall(self.b, forall(self.b, rec.ty)?.1)?.1;
        let outer = slots.len();
        let mut args = vec![carrier, motive];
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
