//! Unsuffixed literals acquire the standard Nat type from the enclosing
//! declaration, a parameter, or an adjacent operand. No machine conversion
//! is performed when reading the decimal digits.
use super::{
    Compiler, Diagnostic, Expr, Instruction, Item, Locals, Position, Statement, Ty, TypeName,
    Value, signature,
};

impl<'a> Compiler<'_, 'a> {
    pub(super) fn nat_literal(
        digits: &str,
        negative: bool,
        pos: Position,
    ) -> Result<Value, Diagnostic> {
        if negative || digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "expected a nonnegative Nat literal",
            ));
        }
        let digits = digits.trim_start_matches('0');
        Ok(Value::Nat(
            if digits.is_empty() { "0" } else { digits }.into(),
        ))
    }

    fn nat_type(&self, module: usize, ty: Option<&TypeName>, pos: Position) -> bool {
        let Some(TypeName::Named(name)) = ty else {
            return false;
        };
        matches!(self.project.type_item(module, name, pos, None),
            Ok(Some(Item::Enum(m, i))) if self.project.is_std_enum(m, i, "Nat"))
    }

    pub(super) fn nat_expression(
        &self,
        module: usize,
        statement: &Statement<'a>,
        keep_result: bool,
    ) -> bool {
        if !statement
            .expression
            .iter()
            .any(|(node, _)| matches!(node, Expr::Number { .. }))
            || !statement.expression.iter().all(|(node, _)| {
                matches!(node, Expr::Number { .. } | Expr::Name(_) | Expr::Binary(_))
            })
        {
            return false;
        }
        if let Some(ty) = &statement.annotation {
            return self.nat_type(module, Some(ty), Position::START);
        }
        // The last expression of a function has an expected result type
        // even when its caller does not need to move the result.
        if keep_result
            && statement.binding.is_none()
            && let Some(id) = self.calls.last().and_then(|c| c.function)
        {
            let (m, f) = self.project.function(id);
            return !f.is_indexed() && self.nat_type(m, f.returns.as_ref(), f.pos);
        }
        false
    }

    pub(super) fn nat_operand(
        &self,
        module: usize,
        rest: &[(Expr<'a>, Position)],
        stack: &[usize],
        names: &Locals,
    ) -> bool {
        // The first operand in Fin(3, 1 + 1) has no typed neighbour yet.
        // Look only through the arithmetic of this argument, never through
        // an inner call or a subscript with its own expected type.
        if matches!(rest.first(), Some((Expr::Number { .. }, _))) {
            let end = rest.iter().position(|(e, _)| {
                !matches!(e, Expr::Number { .. } | Expr::Name(_) | Expr::Binary(_))
            });
            if let Some(end) = end
                && let (Expr::ArgumentValue(_), pos) = rest[end]
                && let Some((
                    Expr::Call {
                        name,
                        dotted: false,
                        ..
                    },
                    _,
                    _,
                )) = signature::enclosing_call(&rest[end..])
                && let Ok(Some(Item::Struct(m, i) | Item::RefinementCheck(m, i))) =
                    self.project.resolve_item(module, name, pos, self.imports())
            {
                return self.project.modules[m].file.structs[i]
                    .nat_bound()
                    .is_some();
            }
        }
        match rest {
            [(Expr::Binary(_), _), ..] => {
                stack.last().is_some_and(|&id| self.steps[id].ty == Ty::Nat)
            }
            [(Expr::Name(name), pos), (Expr::Binary(_), _), ..] => {
                if let Some(&id) = names.values.get(name) {
                    return self.steps[id].ty == Ty::Nat;
                }
                match self
                    .project
                    .resolve_item(module, name, *pos, self.imports())
                {
                    Ok(Some(Item::Constant(m, i))) => {
                        self.nat_type(m, Some(&self.project.modules[m].file.constants[i].ty), *pos)
                    }
                    Ok(Some(Item::Variant(m, i, _))) => self.project.is_std_enum(m, i, "Nat"),
                    _ => false,
                }
            }
            [(Expr::ArgumentValue(1), pos), ..] => {
                let Some((
                    Expr::Call {
                        name,
                        dotted: false,
                        ..
                    },
                    args,
                    slot,
                )) = signature::enclosing_call(rest)
                else {
                    return false;
                };
                match self
                    .project
                    .resolve_item(module, name, *pos, self.imports())
                {
                    Ok(Some(Item::Variant(m, i, _))) => self.project.is_std_enum(m, i, "Nat"),
                    Ok(Some(Item::Struct(m, i) | Item::RefinementCheck(m, i))) => {
                        self.project.modules[m].file.structs[i]
                            .nat_bound()
                            .is_some()
                    }
                    Ok(Some(Item::Function(m, i))) => {
                        let f = &self.project.modules[m].file.functions[i];
                        if f.is_indexed() {
                            return false;
                        }
                        let param = f.parameter_for_argument(args, slot);
                        self.nat_type(m, param.and_then(|p| p.ty.as_ref()), *pos)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub(super) fn nat_constructor(
        &mut self,
        module: usize,
        ids: &[usize],
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let instruction = if let [n] = ids {
            self.require_type(Some(Ty::Nat), *n, pos, "successor")?;
            Instruction::Apply(
                super::Operator::Nat(crate::value::NatOp::Succ),
                ids.to_vec(),
            )
        } else {
            Instruction::Literal(Value::Nat("0".into()))
        };
        self.push(module, instruction, pos)
    }
}
