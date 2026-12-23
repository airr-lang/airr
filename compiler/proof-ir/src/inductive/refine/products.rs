//! Reduce projections after opening a quantifier. Keep the original statement
//! in the kernel, which independently checks each definitional equality.
use super::*;

const PAIRS: [(&str, &str, &str); 2] = [
    ("Prod.mk", "Prod.fst", "Prod.snd"),
    ("Sigma.mk", "Sigma.fst", "Sigma.snd"),
];

impl Attempt<'_> {
    // Specialize the projection from the receiver before inferring its
    // result. Then fst (mk x y) can reduce to x even inside the type of snd.
    pub(super) fn fill_projection(
        &mut self,
        site: ApplicationSite<'_>,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        ensure!(site.arity == 1, "{} expects one pair", site.text);
        let (kind, path) = match site.text {
            ".0" => ("Prod", "Prod.fst"),
            ".1" => ("Prod", "Prod.snd"),
            ".fst" | "Sigma::fst" => ("Sigma", "Sigma.fst"),
            _ => ("Sigma", "Sigma.snd"),
        };
        let pair = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        self.fill(pair, ty, terms, 0, false, site.depth + 1, site.locals)?;
        if let Some((f, family)) = self.application(ty)?
            && let Some((op, carrier)) = self.application(f)?
            && self.named_leaf(op, kind)?
            && let op = self.root(op)?
            && let Part::Leaf(id) = self.parts[op]
            && let Expr::Const(_, levels) = &self.b.exprs[id.0]
        {
            let proj = self.leaf(Expr::Const(self.global(path)?, levels.clone()))?;
            let result = self.applications(proj, &[carrier, family, pair])?;
            let actual = self.infer(result, site.locals, &mut vec![], 0)?;
            self.unify(site.want, actual)?;
            return self.assign(site.slot, result);
        }
        bail!(Mismatch(format!(
            "expected a {kind} pair, got {}",
            self.describe(ty)
        )))
    }

    fn projection_of(
        &mut self,
        term: Id,
        name: &str,
        constants: &[(Id, ExprId)],
    ) -> Result<Option<Id>> {
        if let Some((f, pair)) = self.application(term)?
            && let Some((f, _)) = self.application(f)?
            && let Some((op, _)) = self.application(f)?
            && self.template_named_leaf(op, name, constants)?
        {
            return Ok(Some(pair));
        }
        Ok(None)
    }

    fn fin_projection_of(&mut self, term: Id, name: &str, limit: Id) -> Result<Option<Id>> {
        if let Some((f, index)) = self.application(term)?
            && let Some((op, n)) = self.application(f)?
            && self.named_leaf(op, name)?
            && self.identical(limit, n)?
        {
            return Ok(Some(index));
        }
        Ok(None)
    }

    pub(super) fn data_app(&mut self, f: Id, x: Id, depth: usize) -> Result<Id> {
        self.template_app(f, x, depth, &mut Vec::new())
    }

    // A fully applied reverse comparison may first appear when a closure
    // is opened. Its forward projection shares the same universe arguments.
    fn forward_order(&mut self, op: Id, constants: &mut Vec<(Id, ExprId)>) -> Result<Option<Id>> {
        let Some(expr) = self.template_leaf(op, constants)? else {
            return Ok(None);
        };
        let Expr::Const(name, levels) = &self.b.exprs[expr.0] else {
            return Ok(None);
        };
        let Name::Str(parent, field) = &self.b.names[name.0] else {
            return Ok(None);
        };
        let path = match field.as_ref() {
            "gt" if self.global("GT").ok() == Some(*parent) => "LT.lt",
            "ge" if self.global("GE").ok() == Some(*parent) => "LE.le",
            _ => return Ok(None),
        };
        let rel = self.b.node(Expr::Const(self.global(path)?, levels.clone()));
        if self.is_hole(op)? {
            // Delay substitution until the caller fixes the carrier.
            let hole = self.push(Part::Hole(None))?;
            constants.push((hole, rel));
            return Ok(Some(hole));
        }
        self.push(Part::Leaf(rel)).map(Some)
    }

    pub(super) fn template_app(
        &mut self,
        f: Id,
        x: Id,
        depth: usize,
        constants: &mut Vec<(Id, ExprId)>,
    ) -> Result<Id> {
        let op = self.root(f)?;
        if let Part::Lambda(_, body) = self.parts[op] {
            // Reducing (fun a => ?B) x now would discard x. Keep the
            // application until unification determines the family.
            if self.is_hole(body)? {
                return self.push(Part::App(f, x));
            }
            return self.open_template(body, x, depth + 1, constants);
        }
        // A Range case supplies the step proof at the constructor field.
        // Reduce the projections of this constructor before matching it.
        if let Part::Leaf(id) = self.parts[op]
            && let Expr::Const(name, _) = self.b.exprs[id.0]
            && let Name::Str(parent, field) = &self.b.names[name.0]
            && let Some(i) = ["start", "stop", "step", "step_pos"]
                .iter()
                .position(|&s| s == field.as_ref())
            && self.global("Std.Legacy.Range").ok() == Some(*parent)
            && let Some((mk, proof)) = self.application(x)?
            && let Some((mk, step)) = self.application(mk)?
            && let Some((mk, stop)) = self.application(mk)?
            && let Some((mk, start)) = self.application(mk)?
            && self.named_leaf(mk, "Std.Legacy.Range.mk")?
        {
            return Ok([start, stop, step, proof][i]);
        }
        if self.named_leaf(f, "Not")? {
            let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
            return self.push(Part::Arrow(x, bottom));
        }
        if let Some((g, a)) = self.application(f)? {
            if !self.b.native_operators.is_empty()
                && let Some(field) = self.parent_field(g, a, x, constants)?
            {
                return Ok(field);
            }
            // Make the two bounds and the alignment available to And
            // elimination, keeping the checked definition in the statement.
            if self.named_leaf(g, "AirR.Range.mem")? {
                let name = self.global("AirR.Range.mem")?;
                if let Some(Kind::Definition { value, .. }) =
                    self.b.declarations.get(&name).map(|d| &d.kind)
                    && let Expr::Lam(outer) = &self.b.exprs[value.0]
                    && let Expr::Lam(inner) = &self.b.exprs[outer.body.0]
                {
                    return self.read(inner.body, &[a, x], depth + 1);
                }
                bail!("expected a range membership definition")
            }
            if let Some((ne, carrier)) = self.application(g)?
                && self.named_leaf(ne, "Ne")?
            {
                let eq = self.b.exists_const("Eq")?;
                let op = self.push(Part::Leaf(eq))?;
                let same = self.applications(op, &[carrier, a, x])?;
                let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
                return self.push(Part::Arrow(same, bottom));
            }
            // A polymorphic theorem can expose both Set.Mem and Set.ofPred
            // before their universe arguments are fixed by the caller.
            if let Some((mem, _)) = self.application(g)?
                && self.template_named_leaf(mem, "Set.Mem", constants)?
                && let Some(body) = self.template_set_predicate(a, constants)?
            {
                return self.open_template(body, x, depth + 1, constants);
            }
            let operand = self.root(x)?;
            // Opening a closure can expose getD (some value) fallback.
            if let Some((get, ty)) = self.application(g)?
                && self.named_leaf(get, "Option.getD")?
                && let Some((ctor, arg)) = self.application(a)?
            {
                if self.named_leaf(ctor, "Option.none")? && self.identical(ty, arg)? {
                    return Ok(x);
                }
                if let Some((some, element)) = self.application(ctor)?
                    && self.named_leaf(some, "Option.some")?
                    && self.identical(ty, element)?
                {
                    return Ok(arg);
                }
            }
            if (self.named_leaf(g, "Fin.val")? || self.named_leaf(g, "Fin.is_lt")?)
                && let Some((mk, proof)) = self.application(x)?
                && let Some((mk, value)) = self.application(mk)?
                && let Some((mk, n)) = self.application(mk)?
                && self.named_leaf(mk, "Fin.mk")?
                && self.identical(a, n)?
            {
                return Ok(if self.named_leaf(g, "Fin.val")? {
                    value
                } else {
                    proof
                });
            }
            // Set.ofPred (fun p => Set.Mem R p) reduces to R. A theorem
            // argument can already be assigned to a telescope local.
            // Only such a local can move unchanged across this lambda.
            if self.template_named_leaf(g, "Set.ofPred", constants)?
                && let Part::Lambda(_, body) = self.parts[operand]
                && let Some((mem, var)) = self.application(body)?
                && matches!(self.parts[var], Part::Bound(0))
                && let Some((applied, set)) = self.application(mem)?
                && let Some((op, _)) = self.application(applied)?
                && self.template_named_leaf(op, "Set.Mem", constants)?
                && let set = self.root(set)?
                && matches!(self.parts[set], Part::Local(_))
            {
                return Ok(set);
            }
            if let Some((op, _)) = self.application(g)?
                && let Some((mk, b)) = self.application(x)?
                && let Some((mk, a)) = self.application(mk)?
                && let Some((mk, _)) = self.application(mk)?
                && let Some((mk, _)) = self.application(mk)?
            {
                if self.named_leaf(mk, "Subtype.mk")? {
                    if self.named_leaf(op, "Subtype.val")? {
                        return Ok(a);
                    }
                    if self.named_leaf(op, "Subtype.property")? {
                        return Ok(b);
                    }
                }
                for (ctor, fst, snd) in PAIRS {
                    if self.template_named_leaf(mk, ctor, constants)? {
                        if self.template_named_leaf(op, fst, constants)? {
                            return Ok(a);
                        }
                        if self.template_named_leaf(op, snd, constants)? {
                            return Ok(b);
                        }
                    }
                }
            }
            if let Some((mk, n)) = self.application(g)?
                && self.named_leaf(mk, "Fin.mk")?
                && let Some(i) = self.fin_projection_of(a, "Fin.val", n)?
                && let Some(j) = self.fin_projection_of(x, "Fin.is_lt", n)?
                && self.identical(i, j)?
            {
                return Ok(i);
            }
            if let Some((h, inst)) = self.application(g)?
                && let Some((op, ty)) = self.application(h)?
            {
                if let Some(forward) = self.forward_order(op, constants)? {
                    return self.applications(forward, &[ty, inst, x, a]);
                }
                // Pair eta requires both fields of the very same pair.
                for (ctor, fst, snd) in PAIRS {
                    if self.template_named_leaf(op, ctor, constants)?
                        && let Some(p) = self.projection_of(a, fst, constants)?
                        && let Some(q) = self.projection_of(x, snd, constants)?
                        && self.identical(p, q)?
                    {
                        return Ok(p);
                    }
                }
            }
        }
        self.push(Part::App(f, x))
    }
}
