//! Infer implicit arguments in a declaration's telescope.
//! Template constants are checked again at the actual universes before
//! the application can leave the refiner.
use super::*;

pub(super) enum Head {
    Constant(NameId),
    OrderLaw(NameId, usize),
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

// Follow only declared parent projections. Stored parents can precede
// a computed one (e.g. AddGroup -> SubNegMonoid -> AddMonoid -> AddZeroClass).
fn parent_path(mut child: &str, target: &str) -> Option<Vec<&'static str>> {
    let mut path = Vec::new();
    while child != target {
        let step = match (child, target) {
            ("Lattice", "SemilatticeInf") => "Lattice.toSemilatticeInf",
            ("Lattice", "PartialOrder") => "Lattice.toSemilatticeSup",
            ("SemilatticeSup", "PartialOrder") => "SemilatticeSup.toPartialOrder",
            ("SemilatticeInf", "PartialOrder") => "SemilatticeInf.toPartialOrder",
            ("Monoid", "Semigroup") => "Monoid.toSemigroup",
            ("Monoid", "MulOneClass") => "Monoid.toMulOneClass",
            ("CommGroup", "DivisionCommMonoid") => "CommGroup.toDivisionCommMonoid",
            ("CommGroup", "CommMonoid" | "CommSemigroup" | "CommMagma") => "CommGroup.toCommMonoid",
            ("CommGroup", _) => "CommGroup.toGroup",
            ("Group", "DivisionMonoid" | "InvolutiveInv") => "Group.toDivisionMonoid",
            ("Group", _) => "Group.toDivInvMonoid",
            ("DivisionCommMonoid", "CommMonoid" | "CommSemigroup" | "CommMagma") => {
                "DivisionCommMonoid.toCommMonoid"
            }
            ("DivisionCommMonoid", _) => "DivisionCommMonoid.toDivisionMonoid",
            ("CommMonoid", "CommSemigroup" | "CommMagma") => "CommMonoid.toCommSemigroup",
            ("CommMonoid", _) => "CommMonoid.toMonoid",
            ("DivisionMonoid", "InvolutiveInv") => "DivisionMonoid.toInvolutiveInv",
            ("DivisionMonoid", _) => "DivisionMonoid.toDivInvMonoid",
            ("DivInvOneMonoid", "InvOneClass") => "DivInvOneMonoid.toInvOneClass",
            ("DivInvOneMonoid", _) => "DivInvOneMonoid.toDivInvMonoid",
            ("DivInvMonoid", _) => "DivInvMonoid.toMonoid",
            ("CommSemigroup", "Semigroup") => "CommSemigroup.toSemigroup",
            ("CommSemigroup", "CommMagma") => "CommSemigroup.toCommMagma",
            ("AddCommGroup", "SubtractionCommMonoid") => "AddCommGroup.toDivisionAddCommMonoid",
            ("AddCommGroup", "AddCommMonoid" | "AddCommSemigroup" | "AddCommMagma") => {
                "AddCommGroup.toAddCommMonoid"
            }
            ("AddCommGroup", _) => "AddCommGroup.toAddGroup",
            ("SubtractionCommMonoid", "AddCommMonoid" | "AddCommSemigroup" | "AddCommMagma") => {
                "SubtractionCommMonoid.toAddCommMonoid"
            }
            ("SubtractionCommMonoid", _) => "SubtractionCommMonoid.toSubtractionMonoid",
            ("AddCommMonoid", "AddCommSemigroup" | "AddCommMagma") => {
                "AddCommMonoid.toAddCommSemigroup"
            }
            ("AddCommMonoid", _) => "AddCommMonoid.toAddMonoid",
            ("AddCommSemigroup", "AddSemigroup") => "AddCommSemigroup.toAddSemigroup",
            ("AddCommSemigroup", "AddCommMagma") => "AddCommSemigroup.toAddCommMagma",
            ("AddGroup", "SubtractionMonoid" | "InvolutiveNeg") => "AddGroup.toSubtractionMonoid",
            ("SubtractionMonoid", "InvolutiveNeg") => "SubtractionMonoid.toInvolutiveNeg",
            ("SubtractionMonoid", _) => "SubtractionMonoid.toSubNegMonoid",
            ("AddGroup", _) => "AddGroup.toSubNegMonoid",
            ("SubNegZeroMonoid", "NegZeroClass") => "SubNegZeroMonoid.toNegZeroClass",
            ("SubNegZeroMonoid", _) => "SubNegZeroMonoid.toSubNegMonoid",
            ("SubNegMonoid", _) => "SubNegMonoid.toAddMonoid",
            ("AddMonoid", "AddSemigroup") => "AddMonoid.toAddSemigroup",
            ("AddMonoid", "AddZeroClass") => "AddMonoid.toAddZeroClass",
            _ => return None,
        };
        child = match step {
            "AddCommGroup.toDivisionAddCommMonoid" => "SubtractionCommMonoid",
            _ => step.split_once(".to")?.1,
        };
        path.push(step);
    }
    Some(path)
}

impl Attempt<'_> {
    // Both the operation and its laws can occupy positional instance slots.
    // Match the head of the entire application, including multi-parameter
    // classes. Stay within the same depth limit as read_template.
    fn instance_class(&self, mut domain: ExprId) -> Option<NameId> {
        for _ in 0..64 {
            match self.b.exprs[domain.0] {
                Expr::App(f, _) => domain = f,
                Expr::Const(c, _) => return Some(c),
                _ => return None,
            }
        }
        None
    }

    // A mixin such as IsLeftCancelAdd A op is tied to the exact operation
    // in the telescope. Compare the instantiated domain only after the
    // operands have fixed the carrier, the operation and its universe.
    fn indexed_instance(
        &mut self,
        class: NameId,
        expected: Id,
        locals: &[Id],
        text: &str,
    ) -> Result<Option<Id>> {
        let mut candidate = None;
        for (i, &local) in locals.iter().enumerate() {
            self.tick()?;
            let domain = self.telescope[i].1;
            if self.shadowed(i) || self.instance_class(domain) != Some(class) {
                continue;
            }
            let actual = self.read(domain, &locals[..i], 0)?;
            if self.identical(expected, actual)? {
                if candidate.is_some() {
                    bail!(Mismatch(format!(
                        "ambiguous instance for {text}, supply it explicitly"
                    )));
                }
                candidate = Some(local);
            }
        }
        Ok(candidate)
    }

    // A computed parent projects differently from a stored one. Materialize
    // a unique candidate before reading the lemma so its fields reduce to
    // those of the original witness. A competing local must not be hidden.
    // Once the carrier is fixed a reversed rewrite may expose no
    // operations at all on its matching side. Also allow the local
    // instance itself at that point, including PartialOrder for apply.
    fn local_instance(
        &mut self,
        domain: ExprId,
        args: &[Id],
        locals: &[Id],
        early: bool,
    ) -> Result<Option<Id>> {
        let Expr::App(head, carrier) = self.b.exprs[domain.0] else {
            return Ok(None);
        };
        let Expr::Const(class, _) = self.b.exprs[head.0] else {
            return Ok(None);
        };
        let Name::Str(NameId(0), label) = &self.b.names[class.0] else {
            return Ok(None);
        };
        if early
            && !matches!(
                label.as_ref(),
                "SemilatticeInf"
                    | "Semigroup"
                    | "CommMagma"
                    | "CommSemigroup"
                    | "CommMonoid"
                    | "Group"
                    | "Monoid"
                    | "DivInvMonoid"
                    | "DivisionMonoid"
                    | "DivisionCommMonoid"
                    | "InvolutiveInv"
                    | "InvOneClass"
                    | "MulOneClass"
                    | "AddSemigroup"
                    | "AddCommMagma"
                    | "AddCommSemigroup"
                    | "AddCommMonoid"
                    | "AddGroup"
                    | "SubtractionMonoid"
                    | "SubtractionCommMonoid"
                    | "AddZeroClass"
                    | "AddMonoid"
                    | "SubNegMonoid"
                    | "InvolutiveNeg"
                    | "NegZeroClass"
            )
        {
            return Ok(None);
        }
        let label = label.clone();
        let ty = self.read(carrier, args, 0)?;
        if !early && self.is_hole(ty)? {
            return Ok(None);
        }
        let mut candidate = None;
        for (i, &local) in locals.iter().enumerate() {
            if self.shadowed(i) {
                continue;
            }
            let Expr::App(head, a) = self.b.exprs[self.telescope[i].1.0] else {
                continue;
            };
            let Expr::Const(name, ref us) = self.b.exprs[head.0] else {
                continue;
            };
            let Name::Str(NameId(0), child) = &self.b.names[name.0] else {
                continue;
            };
            let Some(path) = parent_path(child, &label) else {
                continue;
            };
            let &[u] = us.as_ref() else { continue };
            let a = self.read(a, &locals[..i], 0)?;
            if !self.is_hole(ty)? && !self.identical(ty, a)? {
                continue;
            }
            if (early && name == class) || candidate.is_some() {
                return Ok(None);
            }
            candidate = Some((a, local, u, path));
        }
        let Some((a, mut local, u, path)) = candidate else {
            return Ok(None);
        };
        self.unify(ty, a)?;
        for step in path {
            let op = self.leaf(Expr::Const(self.global(step)?, Box::new([u])))?;
            local = self.applications(op, &[a, local])?;
        }
        Ok(Some(local))
    }

    // Reduce a field of an explicitly constructed parent to its stored
    // projection. Keep the actual carrier and witness for kernel checking.
    pub(super) fn parent_field(
        &mut self,
        op: Id,
        ty: Id,
        inst: Id,
        constants: &[(Id, ExprId)],
    ) -> Result<Option<Id>> {
        let Some((f, witness)) = self.application(inst)? else {
            return Ok(None);
        };
        let Some((parent, carrier)) = self.application(f)? else {
            return Ok(None);
        };
        let Some(p) = self.template_leaf(parent, constants)? else {
            return Ok(None);
        };
        let Expr::Const(parent, ref levels) = self.b.exprs[p.0] else {
            return Ok(None);
        };
        let &[u] = levels.as_ref() else {
            return Ok(None);
        };
        let Some(field) = self.template_leaf(op, constants)? else {
            return Ok(None);
        };
        let Expr::Const(field, _) = self.b.exprs[field.0] else {
            return Ok(None);
        };
        let projection = |id: NameId| {
            let Name::Str(scope, field) = &self.b.names[id.0] else {
                return None;
            };
            let Name::Str(NameId(0), class) = &self.b.names[scope.0] else {
                return None;
            };
            Some((class.as_ref(), field.as_ref()))
        };
        let (Some(parent), Some(field)) = (projection(parent), projection(field)) else {
            return Ok(None);
        };
        let path: &[&str] = match (parent, field) {
            (("Lattice", "toSemilatticeInf"), ("SemilatticeInf", "inf")) => &["Lattice.inf"],
            (("Lattice", "toSemilatticeInf"), ("SemilatticeInf", "toPartialOrder")) => {
                &["Lattice.toSemilatticeSup", "SemilatticeSup.toPartialOrder"]
            }
            (("CommSemigroup", "toCommMagma"), ("CommMagma", "toMul")) => {
                &["CommSemigroup.toSemigroup", "Semigroup.toMul"]
            }
            (("CommMonoid", "toCommSemigroup"), ("CommSemigroup", "toSemigroup")) => {
                &["CommMonoid.toMonoid", "Monoid.toSemigroup"]
            }
            (("CommGroup", "toCommMonoid"), ("CommMonoid", "toMonoid")) => &[
                "CommGroup.toGroup",
                "Group.toDivInvMonoid",
                "DivInvMonoid.toMonoid",
            ],
            (("CommGroup", "toDivisionCommMonoid"), ("DivisionCommMonoid", "toDivisionMonoid")) => {
                &["CommGroup.toGroup", "Group.toDivisionMonoid"]
            }
            (("Group", "toDivisionMonoid"), ("DivisionMonoid", "toDivInvMonoid")) => {
                &["Group.toDivInvMonoid"]
            }
            (("DivisionCommMonoid", "toCommMonoid"), ("CommMonoid", "toMonoid")) => &[
                "DivisionCommMonoid.toDivisionMonoid",
                "DivisionMonoid.toDivInvMonoid",
                "DivInvMonoid.toMonoid",
            ],
            (("DivisionMonoid", "toInvolutiveInv"), ("InvolutiveInv", "toInv")) => {
                &["DivisionMonoid.toDivInvMonoid", "DivInvMonoid.toInv"]
            }
            (("DivInvOneMonoid", "toInvOneClass"), ("InvOneClass", "toOne")) => &[
                "DivInvOneMonoid.toDivInvMonoid",
                "DivInvMonoid.toMonoid",
                "Monoid.toOne",
            ],
            (("DivInvOneMonoid", "toInvOneClass"), ("InvOneClass", "toInv")) => {
                &["DivInvOneMonoid.toDivInvMonoid", "DivInvMonoid.toInv"]
            }
            (("AddCommSemigroup", "toAddCommMagma"), ("AddCommMagma", "toAdd")) => {
                &["AddCommSemigroup.toAddSemigroup", "AddSemigroup.toAdd"]
            }
            (("AddCommMonoid", "toAddCommSemigroup"), ("AddCommSemigroup", "toAddSemigroup")) => {
                &["AddCommMonoid.toAddMonoid", "AddMonoid.toAddSemigroup"]
            }
            (("AddCommGroup", "toAddCommMonoid"), ("AddCommMonoid", "toAddMonoid")) => &[
                "AddCommGroup.toAddGroup",
                "AddGroup.toSubNegMonoid",
                "SubNegMonoid.toAddMonoid",
            ],
            (("SubtractionCommMonoid", "toAddCommMonoid"), ("AddCommMonoid", "toAddMonoid")) => &[
                "SubtractionCommMonoid.toSubtractionMonoid",
                "SubtractionMonoid.toSubNegMonoid",
                "SubNegMonoid.toAddMonoid",
            ],
            (
                ("AddCommGroup", "toDivisionAddCommMonoid"),
                ("SubtractionCommMonoid", "toSubtractionMonoid"),
            ) => &["AddCommGroup.toAddGroup", "AddGroup.toSubtractionMonoid"],
            (("AddGroup", "toSubtractionMonoid"), ("SubtractionMonoid", "toSubNegMonoid")) => {
                &["AddGroup.toSubNegMonoid"]
            }
            (("AddMonoid", "toAddSemigroup"), ("AddSemigroup", "toAdd"))
            | (("AddMonoid", "toAddZeroClass"), ("AddZeroClass", "toAdd")) => &["AddMonoid.toAdd"],
            (("AddMonoid", "toAddZeroClass"), ("AddZeroClass", "toZero")) => &["AddMonoid.toZero"],
            (("SubtractionMonoid", "toInvolutiveNeg"), ("InvolutiveNeg", "toNeg")) => {
                &["SubtractionMonoid.toSubNegMonoid", "SubNegMonoid.toNeg"]
            }
            (("SubNegZeroMonoid", "toNegZeroClass"), ("NegZeroClass", "toZero")) => &[
                "SubNegZeroMonoid.toSubNegMonoid",
                "SubNegMonoid.toAddMonoid",
                "AddMonoid.toZero",
            ],
            (("SubNegZeroMonoid", "toNegZeroClass"), ("NegZeroClass", "toNeg")) => {
                &["SubNegZeroMonoid.toSubNegMonoid", "SubNegMonoid.toNeg"]
            }
            (("Monoid", "toSemigroup"), ("Semigroup", "toMul"))
            | (("Monoid", "toMulOneClass"), ("MulOneClass", "toMul")) => &["Monoid.toMul"],
            (("Monoid", "toMulOneClass"), ("MulOneClass", "toOne")) => &["Monoid.toOne"],
            _ => return Ok(None),
        };
        self.unify(ty, carrier)?;
        let mut result = witness;
        for &name in path {
            let proj = self.leaf(Expr::Const(self.global(name)?, Box::new([u])))?;
            // A computed parent may itself be built from another computed
            // parent. Each reduction follows the stored side of that diamond.
            result = match self.parent_field(proj, ty, result, constants)? {
                Some(reduced) => reduced,
                None => self.applications(proj, &[ty, result])?,
            };
        }
        Ok(Some(result))
    }

    pub(super) fn vector_family(&mut self, f: Id) -> Result<bool> {
        if let Some((head, _)) = self.application(f)? {
            return self.named_leaf(head, "Vector");
        }
        Ok(false)
    }

    // A subset premise may expose the source set only as a predicate:
    // ∀ x, x ∈ ?s → ... against ∀ x, (x ∈ t ∧ p x) → ...
    // Recover the set at the bound variable, never at an arbitrary point.
    // Later membership arguments must still match that same predicate.
    pub(super) fn match_membership(
        &mut self,
        f: Id,
        x: Id,
        actual: Id,
        work: &mut Vec<(Id, Id)>,
    ) -> Result<bool> {
        let Some((partial, set)) = self.application(f)? else {
            return Ok(false);
        };
        if !matches!(self.parts[set], Part::Hole(_)) {
            return Ok(false);
        }
        let Some((op, carrier)) = self.application(partial)? else {
            return Ok(false);
        };
        let op = self.root(op)?;
        if !self.named_leaf(op, "Set.Mem")?
            && !self
                .pending_constant(op)
                .is_some_and(|n| Some(n) == self.global("Set.Mem").ok())
        {
            return Ok(false);
        }
        if let Some(body) = self.set_predicate(set)? {
            work.push((self.instantiate(body, x, 0, 0)?, actual));
            return Ok(true);
        }
        if !self.is_hole(set)? || !matches!(self.parts[x], Part::Bound(0)) {
            return Ok(false);
        }
        let Some((left, _)) = self.application(actual)? else {
            return Ok(false);
        };
        let Some((op, _)) = self.application(left)? else {
            return Ok(false);
        };
        if !(self.named_leaf(op, "And")? || self.named_leaf(op, "Or")?) {
            return Ok(false);
        }
        let mut closed = true;
        self.visit_proof(actual, |_, part| {
            closed &= !matches!(part, Part::Bound(i) if i > 0);
            Ok(())
        })?;
        if !closed || self.is_hole(carrier)? {
            return Ok(false);
        }
        let level = self.carrier_level(carrier)?;
        let Level::Succ(u) = self.b.levels[level.0] else {
            return Ok(false);
        };
        let pred = self.push(Part::Lambda(carrier, actual))?;
        let ctor = self.leaf(Expr::Const(self.global("Set.ofPred")?, Box::new([u])))?;
        work.push((set, self.applications(ctor, &[carrier, pred])?));
        Ok(true)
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
        self.carrier_level_at(ty, 0)
    }

    fn carrier_level_at(&mut self, ty: Id, depth: usize) -> Result<LevelId> {
        ensure!(depth < 64, "implicit type nesting limit exceeded");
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
        // While matching membership against a nested proof such as
        // Nonempty.prod hs ht, its Prod constant still awaits instantiation.
        // The two argument types are already known from hs and ht.
        if let Some((partial, right)) = self.application(ty)?
            && let Some((head, left)) = self.application(partial)?
            && let head = self.root(head)?
            && let Some(name) = self.pending_constant(head)
            && name == self.global("Prod")?
        {
            let a = self.carrier_level_at(left, depth + 1)?;
            let b = self.carrier_level_at(right, depth + 1)?;
            let (Level::Succ(u), Level::Succ(v)) = (&self.b.levels[a.0], &self.b.levels[b.0])
            else {
                bail!(Mismatch("product components must live in Type".into()));
            };
            let level = self.b.product_level(*u, *v);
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
        bail!(Mismatch(format!(
            "cannot infer universe of implicit type {}",
            self.describe(ty)
        )))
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

    // Both rw(comm(inst, x)) and rw(comm(x, y)) have two arguments.
    // Leave partial applications alone when the first argument is a
    // dictionary or when we cannot distinguish it from one.
    fn rewrite_starts_with_value(&self, terms: &[ProofPath], domain: ExprId) -> bool {
        let Some(head) = terms.first() else {
            return false;
        };
        // A projected operation such as -x or an applied proof is a
        // value, too. Keep explicit dictionary projections positional.
        if head.arity > 0 {
            return self
                .b
                .native_operators
                .contains_key(ProofPath::operator_key(&head.text))
                || self.b.implicit_claims.contains_key(&head.text);
        }
        let Some(&slot) = self.locals.get(&head.text) else {
            return false;
        };
        let Some(class) = self.instance_class(domain) else {
            return false;
        };
        let ty = self.telescope[slot].1;
        self.instance_class(ty) != Some(class) && !self.positional_type(head)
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
        let mut implicit_domains = Vec::new();
        let mut indexed_instances = Vec::new();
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
        let mut defaults = 0;
        while let Expr::Forall(binder) = &self.b.exprs[cursor.0] {
            index += 1;
            defaults += usize::from(binder.info == BinderInfo::Default);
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
            // A bare rule or a complete proof such as le_sup_of_le_left(h)
            // can infer its instance from the premises and conclusion.
            // A partial rewrite such as add_comm(c) can fix the first
            // operand. An explicit witness still occupies its own slot.
            let infer = match definition {
                Head::OrderLaw(_, count) => args.len() < count,
                Head::Constant(_) => {
                    binder.info == BinderInfo::InstImplicit
                        && self.b.implicit_claims.contains_key(text)
                        && (arity == 0
                            || !all_explicit
                                && ((!site.apply && arity == defaults)
                                    || (site.rewrite.is_some()
                                        && arity <= defaults
                                        && self
                                            .rewrite_starts_with_value(positional, binder.domain))))
                }
                Head::Inline(_) => false,
            };
            // Strict implicits are inserted only when a later argument
            // is supplied. A bare function can retain its strict binder.
            if binder.info == BinderInfo::StrictImplicit && explicit == 0 && named.is_empty() {
                break;
            }
            if !infer
                && (all_explicit
                    || !matches!(
                        binder.info,
                        BinderInfo::Implicit | BinderInfo::StrictImplicit
                    ))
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
            // Structure projections bind the structure's own class
            // parameters as ordinary implicits, e.g. SemigroupAction.mul_smul.
            if matches!(binder.info, BinderInfo::InstImplicit | BinderInfo::Implicit)
                && !sort
                && self.is_hole(arg)?
                && let Some(parent) = self.local_instance(binder.domain, &args, locals, true)?
            {
                self.assign(arg, parent)?;
            }
            if binder.info == BinderInfo::InstImplicit
                && self.is_hole(arg)?
                && let Expr::App(head, _) = self.b.exprs[binder.domain.0]
                && matches!(self.b.exprs[head.0], Expr::App(..))
                && let Some(class) = self.instance_class(head)
            {
                let expected = self.read_template(binder.domain, &args, 0, 0, &mut template)?;
                indexed_instances.push((arg, class, expected));
            }
            if !sort
                && self.is_hole(arg)?
                && (site.rewrite.is_some()
                    || !template.types.is_empty()
                        && matches!(self.b.exprs[binder.domain.0], Expr::Forall(_)))
            {
                implicit_domains.push((args.len(), binder.domain));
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
            Head::Constant(_) | Head::OrderLaw(..) => self.applications(head, &args)?,
            Head::Inline(_) => head,
        };
        let start = self.active_constants.len();
        self.active_constants.extend_from_slice(&template.constants);
        let before = self.goals.len();
        let rewrite = site.rewrite;
        let want = site.want;
        let checked = self.finish_application(site, result, actual, &mut positional);
        self.active_constants.truncate(start);
        checked?;

        // A premise g(f(x)) = x fixes the functions and the type of x.
        // The intermediate type may be visible only in f's local signature.
        let mut missing_type = false;
        for &(_, arg, _) in &template.types {
            missing_type |= self.is_hole(arg)?;
        }
        let mut inferred_inputs = Vec::new();
        for (index, domain) in implicit_domains {
            let arg = self.root(args[index])?;
            if missing_type && let Part::Local(i) = self.parts[arg] {
                let expected = self.read_template(domain, &args[..index], 0, 0, &mut template)?;
                let actual = self.read(self.telescope[i].1, &locals[..i], 0)?;
                self.unify(expected, actual)?;
            } else if rewrite.is_some() && self.is_hole(arg)? {
                let expected = self.read_template(domain, &args[..index], 0, 0, &mut template)?;
                inferred_inputs.push((arg, expected));
            }
        }
        // Bare polymorphic rules can also get their arguments from the
        // occurrence. Resolve the constants at the inferred levels below.
        if let Some(target) = rewrite
            && (missing_type || !inferred_inputs.is_empty())
        {
            inferred_inputs.extend_from_slice(&self.goals[before..]);
            self.match_rewrite(target, want, locals, &inferred_inputs, &template.constants)?;
        }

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
        for (arg, class, expected) in indexed_instances {
            if self.is_hole(arg)?
                && let Some(local) = self.indexed_instance(class, expected, locals, text)?
            {
                self.unify(arg, local)?;
            }
        }
        // In Iff::mp(lemma, h), h and the outer goal can still determine
        // lemma's arguments. Emission rejects any holes left in the term.
        if depth == 0 {
            let mut ty = declared;
            for (i, &arg) in args.iter().enumerate() {
                let Expr::Forall(binder) = self.b.exprs[ty.0].clone() else {
                    unreachable!()
                };
                if binder.info == BinderInfo::InstImplicit
                    && self.is_hole(arg)?
                    && let Some(inst) =
                        self.local_instance(binder.domain, &args[..i], locals, false)?
                {
                    self.unify(arg, inst)?;
                }
                let open = self.is_hole(arg)?;
                if open && self.infer_from_premises {
                    // An apply may infer this argument from a pending
                    // premise, just like a nested exact application.
                    let mut deferred = false;
                    let root = self.root(arg)?;
                    for i in before..self.goals.len() {
                        self.visit_proof(self.goals[i].1, |id, _| {
                            deferred |= id == root;
                            Ok(())
                        })?;
                    }
                    if deferred {
                        ty = binder.body;
                        continue;
                    }
                }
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
            Head::Constant(name) | Head::OrderLaw(name, _) => {
                self.leaf(Expr::Const(name, us.into_boxed_slice()))?
            }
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
