use super::{Call, Compiler, Diagnostic, Instruction, Operator, Position, Ty, TypeName};
use std::collections::HashSet;

impl Compiler<'_, '_> {
    pub(super) fn missing_element(
        &mut self,
        module: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let variable = self.type_variable();
        let option = self.option_of(variable, pos)?;
        self.push(
            module,
            Instruction::Apply(Operator::Variant(option, 1), vec![]),
            pos,
        )
    }

    pub(super) fn nullable_vector(
        &mut self,
        module: usize,
        call: Call<'_>,
        mut ids: Vec<usize>,
        missing: &mut HashSet<usize>,
        expected: Option<&TypeName>,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        call.check_read_arguments()?;
        if call.arguments.iter().any(|a| a.label.is_some()) || call.types.len() > 1 {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "a nullable vector takes positional values and at most one element type",
            ));
        }
        let mut element = if let Some(t) = call.types.first() {
            Some(
                self.project
                    .bound_type(module, t, &self.type_arguments, self.imports(), pos)?,
            )
        } else if let Some(hint) = expected {
            self.project
                .bound_type(module, hint, &self.type_arguments, self.imports(), pos)?
                .vector_element()
        } else {
            None
        };
        if let Some(Ty::Enum(e)) = &element
            && let [value] = e.0.arguments.as_slice()
            && self.option_of(value.clone(), pos)? == *e
        {
            element = Some(value.clone());
        }
        let ty = match element {
            Some(ty) => ty,
            None => {
                let Some(&first) = ids.iter().find(|i| !missing.contains(i)) else {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "cannot infer the element type of only NA values. Use c::<i64>(NA)",
                    ));
                };
                self.argument_type(first, pos)?
            }
        };
        if ty == Ty::Null {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "NULL is not an NA vector element",
            ));
        }
        let option = self.option_of(ty.clone(), pos)?;
        for id in &mut ids {
            if missing.remove(id) {
                self.require_type(Some(Ty::Enum(option.clone())), *id, pos, "NA")?;
            } else {
                self.require_owned_slice(module, *id, pos)?;
                self.require_type(Some(ty.clone()), *id, pos, "nullable vector element")?;
                *id = self.push(
                    module,
                    Instruction::Apply(Operator::Variant(option.clone(), 0), vec![*id]),
                    pos,
                )?;
            }
        }
        self.push(module, Instruction::Apply(Operator::Vector, ids), pos)
    }
}
