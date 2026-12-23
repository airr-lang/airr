//! Reopen dependent domains in the same telescope as proof applications.
//! In particular the type of f(x) can contain x, and neither a predicate
//! nor the elements of a subtype have a fixed universe.
use super::*;

impl Builder {
    pub(in crate::inductive) fn polymorphic_atom(
        &mut self,
        atom: &[ProofPath],
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        scope: &[sets::Binding<'_>],
        nat: ExprId,
        annotation: Option<&Annotation<'_>>,
    ) -> Result<Option<ExprId>> {
        let head = &atom[0];
        if matches!(head.text.as_str(), "<" | "<=")
            && atom.iter().any(|p| p.is_sigma_term() || p.is_list_term())
        {
            // Ordered terms are elaborated by typed_relation, including
            // projections such as i.val < size(to_array(v)).
            return Ok(None);
        }
        let subtype = head.subtype_name();
        let eq = head.text == "==";
        let member = head.text == ProofPath::MEMBER;
        // The native set parser handles local predicates. A comprehension
        // needs closure elaboration in the current telescope. Fill only its
        // operands, since filling subset itself recurses through annotation.
        let subset = head.text == ProofPath::SUBSET;
        if subset && !atom.iter().any(|p| p.text == "Set::ofPred" && p.arity == 2) {
            return Ok(None);
        }
        let projected = atom
            .iter()
            .any(|p| p.is_sigma_term() || matches!(p.text.as_str(), ".val" | "Classical::choose"));
        let function = |p: &ProofPath| {
            operators::local_type(&p.text, locals, telescope, scope)
                .is_some_and(|(_, ty)| matches!(self.exprs[ty.0], Expr::Forall(_) | Expr::App(..)))
        };
        if !member
            && !subset
            && head.text != "Range::mem"
            && !projected
            && subtype.is_none()
            && !(eq
                && (atom.get(1).is_some_and(function)
                    || atom.iter().any(|p| {
                        p.imported_definition().is_some()
                            || p.source_function().is_some()
                            || p.builtin_application().is_some()
                            || p.is_prop_operand()
                            || p.is_partial_set_map()
                            || p.is_list_term()
                            || p.is_variant_term()
                            || p.is_pair_term()
                            || matches!(p.text.as_str(), "Nat::beq" | "Prod::beq")
                            || p.word_operation().is_some()
                            || p.table_operation().is_some()
                            || p.text.starts_with("Bool::")
                    })))
            && !(head.arity != 0
                && (function(head)
                    || head.builtin_application().is_some()
                    || head.source_function().is_some()))
        {
            return Ok(None);
        }
        let mut fuel = kernel::TERM_LIMIT;
        let mut a = Attempt::new(self, locals, telescope, nat, &mut fuel);
        a.annotation = annotation;
        let mut slots = (0..locals.len())
            .map(|i| a.push(Part::Local(i)))
            .collect::<Result<Vec<_>>>()?;
        for (i, binding) in scope.iter().enumerate() {
            if let Some((name, ty)) = binding {
                a.bind(name, *ty, &mut slots)?;
            } else {
                a.bind(&format!("#premise{i}"), nat, &mut slots)?;
            }
        }
        let mut args = if eq || member || subset {
            &atom[1..]
        } else {
            atom
        };
        let term = if let Some(p) = subtype {
            let &i = locals.get(p).context("unknown subtype predicate")?;
            let ty = a.read(telescope[i].1, &slots[..i], 0)?;
            let Part::Arrow(domain, _) = a.parts[ty] else {
                return Ok(None);
            };
            let u = a.carrier_level(domain)?;
            let op = a.leaf(Expr::Const(a.global("Subtype")?, Box::new([u])))?;
            args = &[];
            a.applications(op, &[domain, slots[i]])?
        } else if member {
            // The element fixes the type of the set, including when the
            // second argument is Set::empty and has no type of its own.
            let ty = a.push(Part::Hole(None))?;
            let x = a.push(Part::Hole(None))?;
            a.fill(x, ty, &mut args, 0, false, 0, &slots)?;
            let kind = a.infer(ty, &slots, &mut vec![], 0)?;
            let level = a.sort_of(kind)?;
            let u = match a.b.levels[level.0] {
                Level::Succ(u) => u,
                // Prod A B has sort max (u+1) (v+1), i.e. Type (max u v).
                Level::Max(x, y)
                    if let (Level::Succ(u), Level::Succ(v)) =
                        (&a.b.levels[x.0], &a.b.levels[y.0]) =>
                {
                    a.b.product_level(*u, *v)
                }
                _ => bail!("set elements must live in Type"),
            };
            let set = a.leaf(Expr::Const(a.global("Set")?, Box::new([u])))?;
            let set_ty = a.push(Part::App(set, ty))?;
            let s = a.push(Part::Hole(None))?;
            a.fill(s, set_ty, &mut args, 0, false, 0, &slots)?;
            let mem = a.leaf(Expr::Const(a.global("Set.Mem")?, Box::new([u])))?;
            a.applications(mem, &[ty, s, x])?
        } else if subset {
            let ty = a.push(Part::Hole(None))?;
            let lhs = a.push(Part::Hole(None))?;
            let rhs = a.push(Part::Hole(None))?;
            // A typed predicate can also give the other operand its type.
            let (mut left, right) = args.split_at(ProofPath::term_len(args)?);
            args = right;
            if left[0].text == "Set::empty" {
                a.fill(rhs, ty, &mut args, 0, false, 0, &slots)?;
                a.fill(lhs, ty, &mut left, 0, false, 0, &slots)?;
            } else {
                a.fill(lhs, ty, &mut left, 0, false, 0, &slots)?;
                a.fill(rhs, ty, &mut args, 0, false, 0, &slots)?;
            }
            ensure!(left.is_empty(), "unexpected left operand");
            let domain = a.set_element(ty)?;
            let src = a.membership_body(domain, lhs)?;
            let dst = a.membership_body(domain, rhs)?;
            // On the right, the membership evidence consumes a binder too.
            let dst = a.under_binder(dst, 0)?;
            let implication = a.push(Part::Arrow(src, dst))?;
            let x = a.b.name(NameId(0), "x");
            a.push(Part::Quantified(Quantifier::Forall, x, domain, implication))?
        } else if eq {
            let ty = a.push(Part::Hole(None))?;
            let paired = a.opposite_branches(ty, &mut args, &slots)?;
            let mut operand = |ty: Id, terms: &mut &[ProofPath]| {
                let x = a.push(Part::Hole(None))?;
                a.fill(x, ty, terms, 0, false, 0, &slots)?;
                Ok::<_, anyhow::Error>(x)
            };
            // Either side of an equation can provide the expected type.
            // Keep the original argument order in the emitted equality.
            // A literal on the left of 0 == xs[i] also needs the element
            // type first, otherwise it defaults to Nat even for Array<Int>.
            let indexed_literal = args
                .first()
                .is_some_and(|p| p.text.as_bytes().first().is_some_and(u8::is_ascii_digit))
                && args.iter().any(ProofPath::checked_read);
            let (x, y) = if let Some(pair) = paired {
                pair
            } else if ProofPath::needs_element_type(args)
                || args
                    .first()
                    .is_some_and(|p| p.closure_parameter().is_some())
                || indexed_literal
            {
                let (mut left, right) = args.split_at(ProofPath::term_len(args)?);
                args = right;
                let y = operand(ty, &mut args)?;
                let x = operand(ty, &mut left)?;
                ensure!(left.is_empty(), "unexpected left operand");
                (x, y)
            } else {
                (operand(ty, &mut args)?, operand(ty, &mut args)?)
            };
            let kind = a.infer(ty, &slots, &mut vec![], 0)?;
            let level = a.sort_of(kind)?;
            let eq = a.leaf(Expr::Const(a.global("Eq")?, Box::new([level])))?;
            a.applications(eq, &[ty, x, y])?
        } else {
            let term = a.push(Part::Hole(None))?;
            let ty = a.push(Part::Hole(None))?;
            a.fill(term, ty, &mut args, 0, false, 0, &slots)?;
            term
        };
        ensure!(args.is_empty(), "unexpected argument");
        Ok(Some(a.emit(term, 0)?))
    }
}

impl Attempt<'_> {
    // In inl(x) == inr(y) neither side alone fixes the type. Infer both
    // payloads before instantiating the constructors at the shared levels.
    fn opposite_branches(
        &mut self,
        ty: Id,
        args: &mut &[ProofPath],
        slots: &[Id],
    ) -> Result<Option<(Id, Id)>> {
        let constructor = |p: &ProofPath| {
            (p.arity == 1)
                .then(|| ProofPath::branch_constructor(&p.text))
                .flatten()
        };
        let Some((family, side)) = args.first().and_then(constructor) else {
            return Ok(None);
        };
        let (left, right) = args.split_at(ProofPath::term_len(args)?);
        if right.first().and_then(constructor) != Some((family, 1 - side)) {
            return Ok(None);
        }
        let mut payload = |args: &mut &[ProofPath]| -> Result<_> {
            *args = args.get(1..).context("missing constructor")?;
            let value = self.push(Part::Hole(None))?;
            let ty = self.push(Part::Hole(None))?;
            self.fill(value, ty, args, 0, false, 1, slots)?;
            let sort = self.carrier_level(ty)?;
            let Level::Succ(u) = self.b.levels[sort.0] else {
                bail!("expected a constructor argument in Type")
            };
            Ok((value, ty, u))
        };
        let (x, a, u) = payload(args)?;
        let (y, b, v) = payload(args)?;
        let (params, levels) = if side == 1 {
            ([b, a], [v, u])
        } else {
            ([a, b], [u, v])
        };
        let mut apply = |name: &str| -> Result<_> {
            let name = self.global(&name.replace("::", "."))?;
            let head = self.leaf(Expr::Const(name, Box::new(levels)))?;
            self.applications(head, &params)
        };
        let carrier = apply(family)?;
        let l = apply(&left[0].text)?;
        let r = apply(&right[0].text)?;
        self.assign(ty, carrier)?;
        Ok(Some((
            self.push(Part::App(l, x))?,
            self.push(Part::App(r, y))?,
        )))
    }
}
