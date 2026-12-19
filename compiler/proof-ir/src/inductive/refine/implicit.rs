//! Infer implicit arguments in a declaration's telescope.
//! Template constants are checked again at the actual universes before
//! the application can leave the refiner.
use super::*;

#[derive(Default)]
pub(super) struct Implicits {
    pub types: Vec<(LevelId, Id)>,
    pub constants: Vec<(Id, ExprId)>,
    pub universe: Option<(NameId, LevelId)>,
}

impl Builder {
    // Sort(_) appears as u. A Type(_) parameter uses u on its type
    // constructor and u + 1 in Eq, which is polymorphic over Sort.
    pub(super) fn level_parameter(&self, u: LevelId) -> Option<(NameId, bool)> {
        match self.levels[u.0] {
            Level::Param(p) => Some((p, false)),
            Level::Succ(base) if let Level::Param(p) = self.levels[base.0] => Some((p, true)),
            _ => None,
        }
    }
}

impl Attempt<'_> {
    pub(super) fn is_hole(&mut self, id: Id) -> Result<bool> {
        let id = self.root(id)?;
        Ok(matches!(self.parts[id], Part::Hole(None)))
    }

    pub(super) fn carrier_level(&mut self, ty: Id) -> Result<LevelId> {
        let mut ty = self.root(ty)?;
        // List A lives in the same universe as A, including when a
        // theorem such as length_map is instantiated with List A itself.
        while let Part::App(f, element) = self.parts[ty]
            && self.named_leaf(f, "List")?
        {
            self.tick()?;
            ty = self.root(element)?;
        }
        if let Part::Local(i) = self.parts[ty]
            && let Expr::Sort(u) = self.b.exprs[self.telescope[i].1.0]
        {
            return Ok(u);
        }
        // The elements of zip live in Type (max u v). Reuse the
        // instantiated product head, including its universe arguments.
        if let Some((partial, _)) = self.application(ty)?
            && let Some((prod, _)) = self.application(partial)?
            && self.named_leaf(prod, "Prod")?
            && let prod = self.root(prod)?
            && let Part::Leaf(id) = self.parts[prod]
            && let Expr::Const(_, levels) = &self.b.exprs[id.0]
            && let [u, v] = **levels
        {
            let level = self.b.product_level(u, v);
            return Ok(self.b.level(Level::Succ(level)));
        }
        if self.data_domain(ty)? {
            let one = self
                .b
                .levels
                .iter()
                .position(|u| matches!(u, Level::Succ(LevelId(0))))
                .context("missing Type universe")?;
            return Ok(LevelId(one));
        }
        bail!(Mismatch("cannot infer universe of implicit type".into()))
    }

    pub(super) fn fill_implicit(
        &mut self,
        site: ApplicationSite<'_>,
        name: NameId,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        let ApplicationSite {
            text,
            arity,
            depth,
            locals,
            ..
        } = site;
        let decl = &self.b.declarations[&name];
        let mut ty = decl.ty;
        let params = decl.level_params.clone();
        let mut template = Implicits::default();
        let mut args = Vec::new();
        let mut families = vec![];
        let mut named = std::collections::BTreeMap::new();
        // Keep the original argument slice unless a named argument
        // interrupts the positional arguments.
        let input = *terms;
        let mut positional = None;
        for _ in 0..arity {
            self.tick()?;
            let (arg, rest) = terms.split_at(ProofPath::term_len(terms)?);
            if let Some(key) = arg[0].argument_name() {
                ensure!(arg[0].arity == 1, "invalid argument {key}");
                ensure!(
                    named.insert(key, &arg[1..]).is_none(),
                    "duplicate argument {key}"
                );
                positional.get_or_insert_with(|| input[..input.len() - terms.len()].to_vec());
            } else if let Some(buffer) = &mut positional {
                buffer.extend_from_slice(arg);
            }
            *terms = rest;
        }
        let mut explicit = arity - named.len();
        let mut positional = positional
            .as_deref()
            .unwrap_or(&input[..input.len() - terms.len()]);
        let subtype = text == "Subtype::mk";
        let mut predicate = None;
        // A data argument may precede an inferred endpoint, as in
        // mod_lt(x, hy). Consume positional arguments up to that endpoint
        // while keeping the same slots for later premises and named values.
        let mut last_implicit = 0;
        let mut cursor = ty;
        let mut index = 0;
        while let Expr::Forall(binder) = &self.b.exprs[cursor.0] {
            index += 1;
            ensure!(index < kernel::TERM_LIMIT, "proof telescope limit exceeded");
            if binder.info == BinderInfo::Implicit {
                last_implicit = index;
            }
            cursor = binder.body;
        }
        while let Expr::Forall(binder) = self.b.exprs[ty.0].clone() {
            if binder.info != BinderInfo::Implicit {
                if args.len() >= last_implicit || explicit == 0 {
                    break;
                }
                let arg = self.push(Part::Hole(None))?;
                let expected = self.read_template(binder.domain, &args, 0, 0, &mut template)?;
                self.fill(arg, expected, &mut positional, 0, false, depth + 1, locals)?;
                explicit -= 1;
                args.push(arg);
                ty = binder.body;
                continue;
            }
            let arg = self.push(Part::Hole(None))?;
            let sort = if let Expr::Sort(u) = self.b.exprs[binder.domain.0]
                && u != LevelId(0)
            {
                template.types.push((u, arg));
                true
            } else {
                false
            };
            // An implicit family β : α → Sort v can be inferred from
            // a function type ∀ x : α, β(x). Keep the unknown codomain
            // under the binder so it can also depend on its input.
            if let Expr::Forall(family) = self.b.exprs[binder.domain.0].clone()
                && let Expr::Sort(u) = self.b.exprs[family.body.0]
                && self.b.level_parameter(u).is_some()
            {
                let domain = self.read(family.domain, &args, 0)?;
                let body = self.push(Part::Hole(None))?;
                let family = self.push(Part::Lambda(domain, body))?;
                self.assign(arg, family)?;
                families.push((u, domain, body));
            }
            let label = state::label(&self.b.names, binder.name);
            if subtype && label == "p" {
                // A predicate closure needs the type of the element first.
                predicate = named.remove(label.as_str());
            } else if let Some(mut value) = named.remove(label.as_str()) {
                let expected = if sort {
                    self.push(Part::Hole(None))?
                } else {
                    self.read_template(binder.domain, &args, 0, 0, &mut template)?
                };
                self.fill(arg, expected, &mut value, 0, false, depth + 1, locals)?;
                ensure!(value.is_empty(), "invalid argument {label}");
            }
            args.push(arg);
            ty = binder.body;
        }
        if let Some((key, _)) = named.first_key_value() {
            bail!("unknown implicit argument {key} of {text}");
        }

        let site = ApplicationSite {
            arity: explicit,
            ..site
        };
        if subtype {
            let &[carrier, p] = args.as_slice() else {
                bail!("expected implicit α and p in Subtype::mk")
            };
            if self.is_hole(site.want)? && (predicate.is_none() || explicit == 2) {
                return self.infer_subtype(site, &mut positional, carrier, predicate);
            }
            if self.application(site.want)?.is_some() {
                let (a, expected) = self.subtype_parts(site.want)?;
                self.unify(a, carrier)?;
                self.unify(expected, p)?;
            }
            if let Some(value) = predicate {
                self.fill_subtype_predicate(p, carrier, value, depth + 1, locals)?;
            }
        }

        // The same holes occur in the types of the supplied proofs and in
        // the expected result, including when a premise is still unapplied.
        let actual = self.read_template(ty, &args, 0, 0, &mut template)?;
        let head = self.push(Part::Hole(None))?;
        let result = self.applications(head, &args)?;
        self.finish_application(site, result, actual, &mut positional)?;

        let mut levels = Vec::new();
        for (u, arg) in template.types {
            let actual = self.carrier_level(arg)?;
            if let Some((p, successor)) = self.b.level_parameter(u) {
                let base = if successor {
                    let Level::Succ(level) = self.b.levels[actual.0] else {
                        bail!(Mismatch(format!(
                            "type mismatch: expected Type(_) in {text}"
                        )));
                    };
                    level
                } else {
                    actual
                };
                levels.push((p, base));
            } else if self.b.levels[u.0] != self.b.levels[actual.0] {
                bail!(Mismatch(format!("type mismatch: expected Type in {text}")));
            }
        }
        for (u, domain, body) in families {
            let kind = self.infer(body, locals, &mut vec![domain], 0)?;
            let level = self.sort_of(kind)?;
            let (param, _) = self
                .b
                .level_parameter(u)
                .context("expected family universe")?;
            levels.push((param, level));
        }
        let resolve = |p: &NameId| {
            levels
                .iter()
                .find(|(q, _)| p == q)
                .map(|&(_, u)| u)
                .with_context(|| format!("unknown universe of {text}"))
        };
        let us = params.iter().map(resolve).collect::<Result<Vec<_>>>()?;
        for (hole, id) in template.constants {
            let Expr::Const(c, mut args) = self.b.exprs[id.0].clone() else {
                unreachable!()
            };
            for u in &mut args {
                *u = self.substitute_level(*u, &params, &us, 0)?;
            }
            let value = self.leaf(Expr::Const(c, args))?;
            self.unify(hole, value)?;
        }
        // In Iff::mp(lemma, h), h and the outer goal can still determine
        // lemma's arguments. Emission rejects any holes left in the term.
        if depth == 0 {
            let mut ty = self.b.declarations[&name].ty;
            for arg in args {
                let open = self.is_hole(arg)?;
                let Expr::Forall(binder) = &self.b.exprs[ty.0] else {
                    unreachable!()
                };
                if open {
                    bail!(Mismatch(format!(
                        "cannot infer implicit parameter {} of {text}",
                        state::label(&self.b.names, binder.name)
                    )));
                }
                ty = binder.body;
            }
        }
        let c = self.leaf(Expr::Const(name, us.into_boxed_slice()))?;
        self.assign(head, c)
    }
}
