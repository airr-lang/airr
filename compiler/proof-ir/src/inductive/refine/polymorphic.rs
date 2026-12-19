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
    ) -> Result<Option<ExprId>> {
        let head = &atom[0];
        let subtype = head.subtype_name();
        let eq = head.text == "==";
        let member = head.text == ProofPath::MEMBER;
        let projected = atom
            .iter()
            .any(|p| matches!(p.text.as_str(), ".val" | "Classical::choose"));
        let function = |p: &ProofPath| {
            locals.get(&p.text).is_some_and(|&i| {
                matches!(
                    self.exprs[telescope[i].1.0],
                    Expr::Forall(_) | Expr::App(..)
                )
            })
        };
        if !member
            && !projected
            && subtype.is_none()
            && !(eq
                && (atom.get(1).is_some_and(function)
                    || atom
                        .iter()
                        .any(|p| p.is_list_term() || p.text.starts_with("Bool::"))))
            && !(head.arity != 0 && function(head))
        {
            return Ok(None);
        }
        let mut fuel = kernel::TERM_LIMIT;
        let mut a = Attempt::new(self, locals, telescope, nat, &mut fuel);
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
        let mut args = if eq || member { &atom[1..] } else { atom };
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
        } else if eq || member {
            let ty = a.push(Part::Hole(None))?;
            let set_ty = a.push(Part::Hole(None))?;
            let mut operand = |ty: Id| {
                let x = a.push(Part::Hole(None))?;
                a.fill(x, ty, &mut args, 0, false, 0, &slots)?;
                Ok::<_, anyhow::Error>(x)
            };
            let x = operand(ty)?;
            let y = operand(if member { set_ty } else { ty })?;
            let kind = a.infer(ty, &slots, &mut vec![], 0)?;
            let level = a.sort_of(kind)?;
            if member {
                let Level::Succ(u) = a.b.levels[level.0] else {
                    bail!("set elements must live in Type")
                };
                let mem = a.leaf(Expr::Const(a.global("Set.Mem")?, Box::new([u])))?;
                a.applications(mem, &[ty, y, x])?
            } else {
                let eq = a.leaf(Expr::Const(a.global("Eq")?, Box::new([level])))?;
                a.applications(eq, &[ty, x, y])?
            }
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
