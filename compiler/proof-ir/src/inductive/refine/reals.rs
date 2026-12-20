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
        let indexed = strict.is_some()
            && atom[1..].iter().any(|p| {
                p.checked_read()
                    || p.is_sigma_term()
                    || p.text == "Vector::size"
                    || p.cursor_operation().is_some()
                    || p.is_range_operation()
            });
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
            } else if indexed {
                // The index is Nat, but a checked read can return e.g. Int.
                // Let the receiver supply the type for the order relation.
                None
            } else if atom[1..].iter().any(|p| {
                matches!(
                    p.text.as_str(),
                    "List::length" | "List::sum" | "Array::size" | "Int::natAbs" | "Int::toNat"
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
        let ty = a.push(carrier.map_or(Part::Hole(None), Part::Leaf))?;
        let mut side = |args: &mut &[ProofPath]| -> Result<ExprId> {
            let slot = a.push(Part::Hole(None))?;
            a.fill(slot, ty, args, 0, false, 0, &slots)?;
            a.emit(slot, 0)
        };
        let mut args = &atom[1..];
        let sides = if indexed && lhs.text.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            // In 0 ≤ xs[i] infer the element type before fixing the numeral.
            let (mut left, right) = args.split_at(1);
            args = right;
            let y = side(&mut args)?;
            [side(&mut left)?, y]
        } else {
            [side(&mut args)?, side(&mut args)?]
        };
        ensure!(args.is_empty(), "unexpected relation argument");
        let inferred = carrier.is_none();
        let carrier = a.emit(ty, 0)?;
        let rel = if let Some(strict) = strict {
            ensure!(
                !indexed || a.named_leaf(ty, "Nat")? || a.b.is_int(carrier) || a.b.is_real(carrier),
                "expected an ordered numeric element, got {}",
                a.describe(ty)
            );
            a.b.order_relation(carrier, strict)?
        } else {
            // Both a function applied to arithmetic arguments and an image
            // of a closure may return a value in an arbitrary universe.
            let eq = if inferred {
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
