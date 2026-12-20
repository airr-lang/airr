//! Infer implicit arguments in a declaration's telescope.
//! Template constants are checked again at the actual universes before
//! the application can leave the refiner.
use super::*;

pub(super) enum Head {
    Constant(NameId),
    Inline(ExprId),
}

#[derive(Default)]
pub(super) struct Implicits {
    pub types: Vec<(LevelId, Id, NameId)>,
    pub constants: Vec<(Id, ExprId)>,
    pub level_params: Vec<NameId>,
    pub levels: Vec<LevelId>,
}

impl Builder {
    pub(in crate::inductive) fn family_type(&self, ty: ExprId) -> Option<(ExprId, LevelId)> {
        let Expr::Forall(f) = &self.exprs[ty.0] else {
            return None;
        };
        let Expr::Sort(u) = self.exprs[f.body.0] else {
            return None;
        };
        Some((f.domain, u))
    }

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
    pub(super) fn vector_family(&mut self, f: Id) -> Result<bool> {
        if let Some((head, _)) = self.application(f)? {
            return self.named_leaf(head, "Vector");
        }
        Ok(false)
    }

    // Match an unknown family at an index, e.g. ?B(x) = U(t). Infer
    // fun a => U(a) and check x = t separately. All assignments still
    // pass through the occurs check and the caller's rollback log.
    pub(super) fn match_family(
        &mut self,
        f: Id,
        index: Id,
        actual: Id,
        work: &mut Vec<(Id, Id)>,
    ) -> Result<bool> {
        let f = self.root(f)?;
        let Part::Lambda(_, body) = self.parts[f] else {
            return Ok(false);
        };
        if !matches!(self.parts[body], Part::Hole(_)) {
            return Ok(false);
        }
        if !self.is_hole(body)? {
            work.push((self.instantiate(body, index, 0, 0)?, actual));
        } else if let Some((head, arg)) = self.application(actual)?
            && let head = self.root(head)?
            && let Part::Lambda(_, inner) = self.parts[head]
        {
            // A nested call can return a family application created before
            // its arguments were known. Open it before inferring the outer
            // family, otherwise we would freeze its index as a constant.
            if self.is_hole(inner)? {
                work.extend([(index, arg), (f, head)]);
            } else {
                let applied = self.push(Part::App(f, index))?;
                work.push((applied, self.instantiate(inner, arg, 0, 0)?));
            }
        } else if let Part::App(g, arg) = self.parts[actual]
            && let g = self.root(g)?
            && (matches!(self.parts[g], Part::Local(i) if self.b.family_type(self.telescope[i].1).is_some())
                || self.vector_family(g)?)
        {
            let g = self.under_binder(g, 0)?;
            let var = self.push(Part::Bound(0))?;
            work.push((body, self.push(Part::App(g, var))?));
            work.push((index, arg));
        } else {
            // A nondependent codomain such as Nat is a constant family.
            work.push((body, actual));
        }
        Ok(true)
    }

    pub(super) fn is_hole(&mut self, id: Id) -> Result<bool> {
        let id = self.root(id)?;
        Ok(matches!(self.parts[id], Part::Hole(None)))
    }

    pub(super) fn carrier_level(&mut self, ty: Id) -> Result<LevelId> {
        let mut ty = self.root(ty)?;
        // List A, Option A and Set A live in the same universe as A, even when a
        // theorem such as length_map is instantiated with List A itself.
        while let Part::App(f, element) = self.parts[ty]
            && (self.named_leaf(f, "List")?
                || self.named_leaf(f, "Array")?
                || self.named_leaf(f, "Option")?
                || self.named_leaf(f, "Set")?
                || self.named_leaf(f, "AirR.HashSet")?
                || self.std_container(f)?)
        {
            self.tick()?;
            ty = self.root(element)?;
        }
        if let Part::Local(i) = self.parts[ty]
            && let Expr::Sort(u) = self.b.exprs[self.telescope[i].1.0]
        {
            return Ok(u);
        }
        // A callback returning a relation can instantiate a result type
        // with Prop itself. Sort u lives in Sort (u + 1).
        if let Part::Leaf(id) = self.parts[ty]
            && let Expr::Sort(u) = self.b.exprs[id.0]
        {
            return Ok(self.b.level(Level::Succ(u)));
        }
        if let Part::App(f, _) = self.parts[ty]
            && let f = self.root(f)?
            && let Part::Local(i) = self.parts[f]
            && let Some((_, u)) = self.b.family_type(self.telescope[i].1)
        {
            return Ok(u);
        }
        // Subtype.{u} A p : Sort (max 1 u). For A : Type v this is Type v.
        if let Some((partial, _)) = self.application(ty)?
            && let Some((subtype, _)) = self.application(partial)?
            && self.named_leaf(subtype, "Subtype")?
            && let subtype = self.root(subtype)?
            && let Part::Leaf(id) = self.parts[subtype]
            && let Expr::Const(_, levels) = &self.b.exprs[id.0]
            && let [u] = **levels
        {
            if matches!(self.b.levels[u.0], Level::Succ(_)) {
                return Ok(u);
            }
            let one = self.b.level(Level::Succ(LevelId(0)));
            return Ok(self.b.level(Level::Max(one, u)));
        }
        // A value index (length or original list) contributes no universe.
        if let Some((partial, _)) = self.application(ty)?
            && let Some((vector, _)) = self.application(partial)?
            && (self.named_leaf(vector, "Vector")? || self.named_leaf(vector, "List.Cursor")?)
            && let vector = self.root(vector)?
            && let Part::Leaf(id) = self.parts[vector]
            && let Expr::Const(_, levels) = &self.b.exprs[id.0]
            && let [u] = **levels
        {
            return Ok(self.b.level(Level::Succ(u)));
        }
        // The elements of zip live in Type (max u v). Reuse the
        // instantiated product head, including its universe arguments.
        if let Some((partial, _)) = self.application(ty)?
            && let Some((prod, _)) = self.application(partial)?
            && (self.named_leaf(prod, "Prod")?
                || self.named_leaf(prod, "Sum")?
                || self.named_leaf(prod, "Except")?
                || self.named_leaf(prod, "Sigma")?
                || self.named_leaf(prod, "AirR.HashMap")?)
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

    // Once a pair is known to denote a type, its children are also type
    // arguments. Keep that information for nested tuples in explicit calls.
    pub(super) fn type_argument(
        &mut self,
        terms: &mut &[ProofPath],
        depth: usize,
        locals: &[Id],
    ) -> Result<(Id, LevelId)> {
        ensure!(
            depth < APPLICATION_DEPTH,
            "proof application depth limit exceeded"
        );
        self.tick()?;
        let (p, rest) = terms.split_first().context("missing type argument")?;
        let family = match (p.text.as_str(), p.arity) {
            (ProofPath::RANGE, 0) => {
                *terms = rest;
                let range = self.global("Std.Legacy.Range")?;
                return Ok((self.leaf(Expr::Const(range, Box::new([])))?, LevelId(0)));
            }
            (_, 1) if p.slice_family().is_some() => p.slice_family().unwrap(),
            (ProofPath::LIST, 1) => "List",
            (ProofPath::SET, 1) => "Set",
            (ProofPath::ARRAY, 1) => "Array",
            (ProofPath::VECTOR, 2) => "Vector",
            (ProofPath::QUEUE, 1) => "Std.Queue",
            (ProofPath::CURSOR, 2) => "List.Cursor",
            (ProofPath::OPTION, 1) => "Option",
            (ProofPath::SUM, 2) => "Sum",
            (ProofPath::EXCEPT, 2) => "Except",
            (ProofPath::HASH_MAP, 2) => "AirR.HashMap",
            (ProofPath::HASH_SET, 1) => "AirR.HashSet",
            (ProofPath::PRODUCT | ProofPath::PAIR, 2) => "Prod",
            _ => {
                let arg = self.push(Part::Hole(None))?;
                let sort = self.push(Part::Hole(None))?;
                self.fill(arg, sort, terms, 0, false, depth, locals)?;
                let level = self.carrier_level(arg)?;
                let Level::Succ(u) = self.b.levels[level.0] else {
                    bail!("expected a container element type")
                };
                return Ok((arg, u));
            }
        };
        *terms = rest;
        let name = self.global(family)?;
        let (first, u) = self.type_argument(terms, depth + 1, locals)?;
        if p.has_value_index() {
            let n = self.push(Part::Hole(None))?;
            let expected = if family == "Vector" {
                self.push(Part::Leaf(self.nat))?
            } else {
                let list = self.leaf(Expr::Const(self.global("List")?, Box::new([u])))?;
                self.push(Part::App(list, first))?
            };
            self.fill(n, expected, terms, 0, false, depth + 1, locals)?;
            let f = self.leaf(Expr::Const(name, Box::new([u])))?;
            return Ok((self.applications(f, &[first, n])?, u));
        }
        if p.arity == 1 {
            let f = self.leaf(Expr::Const(name, Box::new([u])))?;
            Ok((self.push(Part::App(f, first))?, u))
        } else {
            let (second, v) = self.type_argument(terms, depth + 1, locals)?;
            let f = self.leaf(Expr::Const(name, Box::new([u, v])))?;
            Ok((
                self.applications(f, &[first, second])?,
                self.b.product_level(u, v),
            ))
        }
    }

    // Resolve the built-in Nat index instances from the elaborated
    // receiver. Instantiating its declaration determines both output
    // parameters, including the exact bound needed for a total read.
    pub(super) fn fill_index(
        &mut self,
        site: ApplicationSite<'_>,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        ensure!(site.arity > 0, "{} requires a container", site.text);
        let data = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        self.fill(data, ty, terms, 0, false, site.depth + 1, site.locals)?;
        let (data, ty) = self.slice_data(data, ty)?.unwrap_or((data, ty));
        let optional = site.text == "GetElem::get_elem_opt";
        let missing = |a: &Self| Mismatch(format!("no GetElem instance for {}", a.describe(ty)));
        let Some((head, arg)) = self.application(ty)? else {
            bail!(missing(self));
        };
        let (head, path, element, length) = if let Some((vector, element)) =
            self.application(head)?
            && self.named_leaf(vector, "Vector")?
        {
            let path = if optional {
                "AirR.Vector.getElemOpt"
            } else {
                "AirR.Vector.getElem"
            };
            (vector, path, element, Some(arg))
        } else if self.named_leaf(head, "List")? {
            let path = if optional {
                "AirR.List.getElemOpt"
            } else {
                "AirR.List.getElem"
            };
            (head, path, arg, None)
        } else if self.named_leaf(head, "Array")? {
            let path = if optional {
                "AirR.Array.getElemOpt"
            } else {
                "AirR.Array.getElem"
            };
            (head, path, arg, None)
        } else {
            bail!(missing(self))
        };
        let head = self.root(head)?;
        let Part::Leaf(id) = self.parts[head] else {
            bail!(missing(self));
        };
        let Expr::Const(_, levels) = &self.b.exprs[id.0] else {
            bail!(missing(self));
        };
        let op = self.leaf(Expr::Const(self.global(path)?, levels.clone()))?;
        let result = if let Some(n) = length {
            self.applications(op, &[element, n, data])?
        } else {
            self.applications(op, &[element, data])?
        };
        let actual = self.infer(result, site.locals, &mut vec![], 0)?;
        let site = ApplicationSite {
            arity: site.arity - 1,
            ..site
        };
        self.finish_application(site, result, actual, terms)
    }

    pub(super) fn fill_implicit(
        &mut self,
        site: ApplicationSite<'_>,
        name: NameId,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        let decl = &self.b.declarations[&name];
        self.fill_template(
            site,
            terms,
            decl.ty,
            decl.level_params.clone(),
            Head::Constant(name),
        )
    }

    // When the result is itself a function, f(x, h) and the legacy
    // f(A, x) can have the same arity. Only the latter starts with a type.
    fn positional_type(&self, head: &ProofPath) -> bool {
        if let Some(&i) = self.locals.get(&head.text) {
            return match head.arity {
                0 => matches!(self.b.exprs[self.telescope[i].1.0], Expr::Sort(_)),
                1 => self.local_type_family(&head.text),
                _ => false,
            };
        }
        head.is_domain_marker()
            || head.is_prop_operand()
            || (head.arity == 0
                && self
                    .global(&head.text)
                    .ok()
                    .and_then(|id| self.b.declarations.get(&id))
                    .is_some_and(|d| matches!(self.b.exprs[d.ty.0], Expr::Sort(_))))
    }

    pub(super) fn fill_template(
        &mut self,
        site: ApplicationSite<'_>,
        terms: &mut &[ProofPath],
        declared: ExprId,
        params: Vec<NameId>,
        definition: Head,
    ) -> Result<()> {
        let ApplicationSite {
            text,
            arity,
            depth,
            locals,
            ..
        } = site;
        let mut ty = declared;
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
        // A constructor supplies only one side of the sum. When the expected
        // type is unknown, the first argument can specify the other side.
        let opposite = ProofPath::branch_constructor(text).map(|(_, i)| ["β", "α"][i]);
        if explicit == 2
            && let Some(key) = opposite
        {
            let (ty, rest) = positional.split_at(ProofPath::term_len(positional)?);
            ensure!(named.insert(key, ty).is_none(), "duplicate argument {key}");
            positional = rest;
            explicit -= 1;
        }
        let subtype = text == "Subtype::mk";
        let mut predicate = None;
        // A data argument may precede an inferred endpoint, as in
        // mod_lt(x, hy). Consume positional arguments up to that endpoint
        // while keeping the same slots for later premises and named values.
        // Explicit type arguments can also determine a universe, e.g.
        // Function.const {β : Sort u} (α : Sort v) (y : β).
        let mut last_slot = 0;
        let mut leading_implicit = 0;
        let mut cursor = ty;
        let mut index = 0;
        while let Expr::Forall(binder) = &self.b.exprs[cursor.0] {
            index += 1;
            ensure!(index < kernel::TERM_LIMIT, "proof telescope limit exceeded");
            if binder.info == BinderInfo::Implicit && leading_implicit + 1 == index {
                leading_implicit = index;
            }
            if matches!(
                binder.info,
                BinderInfo::Implicit | BinderInfo::StrictImplicit
            ) || matches!(self.b.exprs[binder.domain.0], Expr::Sort(u)
                if self.b.level_parameter(u).is_some())
            {
                last_slot = index;
            }
            cursor = binder.body;
        }
        // A caller can still supply the entire telescope positionally when
        // an AirR lemma generalizes its leading type arguments to Type(_).
        // Legacy apply(f, A, x, y, z) may also supply the whole implicit
        // prefix and leave premises as goals. Prefer normal inference if
        // the arguments would fit the explicit parameters alone.
        let all_explicit = named.is_empty()
            && self
                .b
                .implicit_claims
                .get(text)
                .copied()
                .flatten()
                .is_some_and(|total| {
                    // The declared parameter count excludes binders from
                    // `ensures`. They also consume positional arguments.
                    if index > total
                        && explicit <= index - leading_implicit
                        && leading_implicit > 0
                        && matches!(&self.b.exprs[declared.0], Expr::Forall(b)
                            if matches!(self.b.exprs[b.domain.0], Expr::Sort(_)))
                        && !positional.first().is_some_and(|p| self.positional_type(p))
                    {
                        return false;
                    }
                    explicit == total
                        || (site.apply
                            && leading_implicit == last_slot
                            && explicit >= last_slot
                            && explicit < total
                            && explicit > total - last_slot)
                });
        while let Expr::Forall(binder) = self.b.exprs[ty.0].clone() {
            // Strict implicits are inserted only when a later argument
            // is supplied. A bare function can retain its strict binder.
            if binder.info == BinderInfo::StrictImplicit && explicit == 0 && named.is_empty() {
                break;
            }
            if all_explicit
                || !matches!(
                    binder.info,
                    BinderInfo::Implicit | BinderInfo::StrictImplicit
                )
            {
                if args.len() >= last_slot || explicit == 0 {
                    break;
                }
                let arg = self.push(Part::Hole(None))?;
                let expected = if let Expr::Sort(u) = self.b.exprs[binder.domain.0]
                    && self.b.level_parameter(u).is_some()
                {
                    template.types.push((u, arg, binder.name));
                    self.push(Part::Hole(None))?
                } else {
                    self.read_template(binder.domain, &args, 0, 0, &mut template)?
                };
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
                template.types.push((u, arg, binder.name));
                true
            } else {
                false
            };
            let label = state::label(&self.b.names, binder.name);
            // An implicit family β : α → Sort v can be inferred from
            // a function type ∀ x : α, β(x). Keep the unknown codomain
            // under the binder so it can also depend on its input.
            if let Some((input, u)) = self.b.family_type(binder.domain)
                && self.b.level_parameter(u).is_some()
            {
                let domain = self.read(input, &args, 0)?;
                let body = if let Some(value) = named.remove(label.as_str()) {
                    let [p] = value else {
                        bail!("expected a local type family for {label}")
                    };
                    let Some(&i) = self.locals.get(&p.text) else {
                        bail!("unknown type family {}", p.text)
                    };
                    ensure!(
                        self.b.family_type(self.telescope[i].1).is_some(),
                        "expected a type family, got {}",
                        p.text
                    );
                    let var = self.push(Part::Bound(0))?;
                    self.push(Part::App(locals[i], var))?
                } else {
                    self.push(Part::Hole(None))?
                };
                let family = self.push(Part::Lambda(domain, body))?;
                self.assign(arg, family)?;
                families.push((u, vec![domain], body, binder.name));
            } else if let Expr::Forall(f) = &self.b.exprs[binder.domain.0]
                && let Some((inner, u)) = self.b.family_type(f.body)
                && self.b.level_parameter(u).is_some()
            {
                // A binary relation can fill a dependent function slot
                // (x : A) → (y : B) → φ x y with the constant family Prop.
                // Keep both lambdas in the application sent to the kernel.
                let outer = self.read(f.domain, &args, 0)?;
                let inner = self.read_under(inner, &args, 0, 1)?;
                ensure!(
                    !self.uses_binder(inner)?,
                    "dependent second input of {label}"
                );
                let body = self.push(Part::Hole(None))?;
                let tail = self.push(Part::Lambda(inner, body))?;
                let family = self.push(Part::Lambda(outer, tail))?;
                self.assign(arg, family)?;
                families.push((u, vec![outer, inner], body, binder.name));
            }
            if subtype && label == "p" {
                // A predicate closure needs the type of the element first.
                predicate = named.remove(label.as_str());
            } else if let Some(mut value) = named.remove(label.as_str()) {
                // In a named type argument such as Set::ofPred(α = (A, B), …)
                // the tuple is a product type, even before its level is known.
                if sort
                    && (opposite.is_some()
                        || value.first().is_some_and(|p| p.text == ProofPath::PAIR))
                {
                    let (ty, _) = self.type_argument(&mut value, depth + 1, locals)?;
                    self.unify(arg, ty)?;
                } else {
                    let expected = if sort {
                        self.push(Part::Hole(None))?
                    } else {
                        self.read_template(binder.domain, &args, 0, 0, &mut template)?
                    };
                    self.fill(arg, expected, &mut value, 0, false, depth + 1, locals)?;
                }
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
        // The second field can itself be a polymorphic application. Pass
        // down the expected family before its result universes are known.
        if text == "Sigma::mk"
            && let [carrier, family] = args.as_slice()
            && let Some((partial, expected)) = self.application(site.want)?
            && let Some((sigma, index)) = self.application(partial)?
            && self.named_leaf(sigma, "Sigma")?
            && self.vector_family(expected)?
        {
            self.unify(*carrier, index)?;
            self.unify(*family, expected)?;
        }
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
        let result = match definition {
            Head::Constant(_) => self.applications(head, &args)?,
            Head::Inline(_) => head,
        };
        let start = self.diagnostic_constants.len();
        self.diagnostic_constants
            .extend_from_slice(&template.constants);
        let checked = self.finish_application(site, result, actual, &mut positional);
        self.diagnostic_constants.truncate(start);
        checked?;

        // With only y : B(x) supplied, the domain of the inferred family
        // may be the sole source of the type and universe of x.
        for (_, domains, body, _) in &families {
            if let &[domain] = domains.as_slice()
                && let Some((head, _)) = self.application(*body)?
                && let head = self.root(head)?
                && let Part::Local(i) = self.parts[head]
                && let Some((input, _)) = self.b.family_type(self.telescope[i].1)
            {
                let input = self.read(input, &locals[..i], 0)?;
                self.unify(domain, input)?;
            }
        }

        let mut levels = Vec::new();
        for (u, arg, label) in template.types {
            if opposite.is_some() && self.is_hole(arg)? {
                bail!(Mismatch(format!(
                    "cannot infer the other branch type of {text}, supply {text}(Type, value)"
                )));
            }
            if text == "Option::none" && self.is_hole(arg)? {
                bail!(Mismatch(
                    "cannot infer the element type of Option::none".into()
                ));
            }
            if self.is_hole(arg)? {
                bail!(Mismatch(format!(
                    "cannot infer implicit parameter {} of {text} (cannot infer universe)",
                    state::label(&self.b.names, label)
                )));
            }
            // Equality endpoints can themselves be functions. In particular
            // the sort of A → A → Prop depends on the universe of A.
            let root = self.root(arg)?;
            let actual = if matches!(self.parts[root], Part::Arrow(..) | Part::Quantified(..)) {
                let kind = self.infer(root, locals, &mut vec![], 0)?;
                self.sort_of(kind)?
            } else {
                self.carrier_level(arg)?
            };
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
        for (u, mut domains, body, label) in families {
            if self.is_hole(body)? {
                bail!(Mismatch(format!(
                    "cannot infer implicit parameter {} of {text}",
                    state::label(&self.b.names, label)
                )));
            }
            if let &[_, inner] = domains.as_slice() {
                let tail = self.push(Part::Lambda(inner, body))?;
                ensure!(
                    !self.uses_binder(body)? && !self.uses_binder(tail)?,
                    "expected a constant binary result family in {text}"
                );
            }
            let kind = self.infer(body, locals, &mut domains, 0)?;
            let level = self.sort_of(kind)?;
            let (param, successor) = self
                .b
                .level_parameter(u)
                .context("expected family universe")?;
            let level = if successor {
                let Level::Succ(base) = self.b.levels[level.0] else {
                    bail!(Mismatch(format!(
                        "type mismatch: expected Type(_) in {text}"
                    )));
                };
                base
            } else {
                level
            };
            levels.push((param, level));
        }
        let resolve = |p: &NameId| {
            let mut candidates = levels.iter().filter_map(|&(q, u)| (q == *p).then_some(u));
            let level = candidates
                .next()
                .with_context(|| format!("unknown universe of {text}"))?;
            if !candidates.all(|other| self.same_level(level, other)) {
                bail!(Mismatch(format!(
                    "conflicting arguments for a shared universe of {text}"
                )));
            }
            Ok(level)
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
            let mut ty = declared;
            for &arg in &args {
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
        let c = match definition {
            Head::Constant(name) => self.leaf(Expr::Const(name, us.into_boxed_slice()))?,
            Head::Inline(value) => self.read_template(
                value,
                &args,
                0,
                0,
                &mut Implicits {
                    level_params: params,
                    levels: us,
                    ..Implicits::default()
                },
            )?,
        };
        self.assign(head, c)
    }
}
