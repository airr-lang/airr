//! Function applications and arithmetic use the same elaborator in
//! statements and evidence. Exponents and indices keep their own types.
use super::*;

impl Builder {
    pub(in crate::inductive) fn is_real(&self, id: ExprId) -> bool {
        matches!(self.exprs[id.0], Expr::Const(name, _)
            if matches!(&self.names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Real"))
    }

    pub(in crate::inductive) fn real_type(&mut self) -> Result<ExprId> {
        let name = self.path("Real")?;
        ensure!(
            self.declarations.contains_key(&name),
            "missing Real library"
        );
        Ok(self.node(Expr::Const(name, Box::new([]))))
    }

    pub(in crate::inductive) fn order_relation(
        &mut self,
        ty: ExprId,
        strict: bool,
    ) -> Result<ExprId> {
        if self.is_real(ty) {
            let name = self.path(if strict { "AirRReal.lt" } else { "AirRReal.le" })?;
            return Ok(self.node(Expr::Const(name, Box::new([]))));
        }
        let instance = match (self.is_int(ty), strict) {
            (true, true) => "Int.instLTInt",
            (true, false) => "Int.instLEInt",
            (false, true) => "instLTNat",
            (false, false) => "instLENat",
        };
        let op = self.path(if strict { "LT.lt" } else { "LE.le" })?;
        let op = self.node(Expr::Const(op, Box::new([LevelId(0)])));
        let instance = self.path(instance)?;
        let instance = self.node(Expr::Const(instance, Box::new([])));
        Ok(self.apply(op, &[ty, instance]))
    }

    pub(in crate::inductive) fn typed_relation(
        &mut self,
        atom: &[ProofPath],
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        scope: &[sets::Binding<'_>],
        nat: ExprId,
        eq: ExprId,
    ) -> Result<Option<ExprId>> {
        let strict = match atom[0].text.as_str() {
            "==" => None,
            "<" => Some(true),
            "<=" => Some(false),
            _ => return Ok(None),
        };
        // Choose the carrier from data, never from the first digit. Both
        // 1 + x and x + 1 have type Real when x does.
        let result_type = |p: &ProofPath| {
            self.local_result(p, locals, telescope, scope)
                .map(|(_, ty)| ty)
        };
        // In pow(x, m + n) the function determines the result type. Reopen
        // a generic carrier in the current telescope so outer quantifiers
        // are counted when resolving its de Bruijn index.
        let lhs = atom.get(1).context("missing relation operand")?;
        let real = atom[1..]
            .iter()
            .any(|p| p.uses_real_library() || result_type(p).is_some_and(|ty| self.is_real(ty)));
        let generic = strict.is_none()
            && result_type(lhs).is_some_and(|ty| matches!(self.exprs[ty.0], Expr::BVar(_)))
            && (real
                || atom[1..].iter().any(|p| {
                    p.is_arithmetic_term()
                        || p.uses_arithmetic_library()
                        || p.nat_definition().is_some()
                }));
        let carrier = if generic {
            None
        } else if real {
            Some(self.real_type()?)
        } else {
            // Look at arithmetic operands, not the arguments of a function.
            // In f(x) + 1 the result of f determines the type of 1.
            let mut rest = &atom[1..];
            let mut signed = false;
            while let Some(p) = rest.first() {
                if p.is_integer_term()
                    || p.text == "Int::pow"
                    || result_type(p).is_some_and(|ty| self.is_int(ty))
                {
                    signed = true;
                    break;
                }
                rest = if matches!(p.text.as_str(), "+" | "-" | "*" | "/" | "%") {
                    &rest[1..]
                } else {
                    &rest[ProofPath::term_len(rest)?..]
                };
            }
            if signed {
                let name = self.path("Int")?;
                Some(self.node(Expr::Const(name, Box::new([]))))
            } else if atom[1..].iter().any(|p| {
                matches!(
                    p.text.as_str(),
                    "List::length" | "List::sum" | "Int::natAbs" | "Int::toNat"
                )
            }) {
                Some(nat)
            } else if strict.is_none() && atom[1..].iter().any(|p| p.closure_parameter().is_some())
            {
                // Elaborate the closure against the function argument's domain.
                None
            } else {
                return Ok(None);
            }
        };
        let mut fuel = kernel::TERM_LIMIT;
        let mut a = Attempt::new(self, locals, telescope, nat, &mut fuel);
        let mut slots = (0..locals.len())
            .map(|i| a.push(Part::Local(i)))
            .collect::<Result<Vec<_>>>()?;
        for (i, binding) in scope.iter().enumerate() {
            if let Some((name, ty)) = binding {
                a.bind(name, *ty, &mut slots)?;
            } else {
                // Implication premises still occupy a de Bruijn slot.
                a.bind(&format!("#premise{i}"), nat, &mut slots)?;
            }
        }
        let mut args = &atom[1..];
        let ty = a.push(carrier.map_or(Part::Hole(None), Part::Leaf))?;
        let mut side = || -> Result<ExprId> {
            let slot = a.push(Part::Hole(None))?;
            a.fill(slot, ty, &mut args, 0, false, 0, &slots)?;
            a.emit(slot, 0)
        };
        let sides = [side()?, side()?];
        ensure!(args.is_empty(), "unexpected relation argument");
        let carrier = a.emit(ty, 0)?;
        let rel = if let Some(strict) = strict {
            a.b.order_relation(carrier, strict)?
        } else {
            // Arithmetic may occur only in the arguments of a function
            // returning a value in an arbitrary universe.
            let eq = if generic {
                let level = a.carrier_level(ty)?;
                let name = a.global("Eq")?;
                a.b.node(Expr::Const(name, Box::new([level])))
            } else {
                eq
            };
            a.b.apply(eq, &[carrier])
        };
        Ok(Some(a.b.apply(rel, &sides)))
    }
}
