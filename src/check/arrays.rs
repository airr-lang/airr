use super::{
    Compiler, Diagnostic, Instruction, Locals, Operator, Position, Statement, Ty, Value, constants,
};
use crate::parser::{ConstLiteral, Function, TypeName};
use crate::value::RecordType;
use indexmap::IndexMap;
use std::borrow::Cow;

// Keep type and value parameters separate. Substitute only in length
// positions, including nested array and tuple signatures.
pub(crate) fn specialize_lengths<'t>(
    ty: &'t TypeName,
    resolve: impl Fn(&str, bool) -> Result<Option<TypeName>, Diagnostic>,
) -> Result<Cow<'t, TypeName>, Diagnostic> {
    fn has_array(ty: &TypeName) -> bool {
        match ty {
            TypeName::Applied {
                constructor,
                arguments,
            } => {
                matches!(constructor.as_str(), "Array" | "#index")
                    || arguments.iter().any(has_array)
            }
            TypeName::Tuple(items) => items.iter().any(has_array),
            TypeName::SourcedRef { item, .. } => has_array(item),
            _ => false,
        }
    }
    #[derive(Clone, Copy)]
    enum Slot {
        Type,
        ArrayLength,
        Index,
    }

    fn visit(
        ty: &mut TypeName,
        slot: Slot,
        resolve: &impl Fn(&str, bool) -> Result<Option<TypeName>, Diagnostic>,
    ) -> Result<(), Diagnostic> {
        match ty {
            TypeName::Named(name) if !matches!(slot, Slot::Type) => {
                if let Some(value) = resolve(name, matches!(slot, Slot::Index))? {
                    *ty = value;
                }
            }
            TypeName::Applied {
                constructor,
                arguments,
            } => {
                for (i, t) in arguments.iter_mut().enumerate() {
                    let child = match constructor.as_str() {
                        "#sum" => slot,
                        "#index" => Slot::Index,
                        "Array" if i == 1 => Slot::ArrayLength,
                        _ => Slot::Type,
                    };
                    visit(t, child, resolve)?;
                }
            }
            TypeName::Tuple(items) => {
                for t in items {
                    visit(t, Slot::Type, resolve)?;
                }
            }
            TypeName::SourcedRef { item, .. } => visit(item, Slot::Type, resolve)?,
            _ => {}
        }
        Ok(())
    }
    if !has_array(ty) {
        return Ok(Cow::Borrowed(ty));
    }
    let mut result = ty.clone();
    visit(&mut result, Slot::Type, &resolve)?;
    Ok(Cow::Owned(result))
}

impl Locals {
    pub(super) fn with_lengths<'t>(
        &self,
        ty: &'t TypeName,
        pos: Position,
    ) -> Result<Cow<'t, TypeName>, Diagnostic> {
        specialize_lengths(ty, |name, index| {
            if index && let Some((_, n)) = self.indices.get(name) {
                return Ok(Some(TypeName::Const(ConstLiteral::Integer(i128::from(*n)))));
            }
            Ok(match self.const_args.get(name) {
                Some(Value::Nat(n)) if index => return Ok(Some(TypeName::NatLiteral(n.as_str().into()))),
                Some(Value::Usize(n)) => Some(ConstLiteral::Integer(*n as i128)),
                Some(Value::I64(n)) => Some(ConstLiteral::Integer(i128::from(*n))),
                Some(Value::Bool(v)) => Some(ConstLiteral::Bool(*v)),
                _ if self.location(name).is_some() || self.runtime_names.contains(name) => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("array length cannot use runtime binding {name}"),
                    ));
                }
                _ => None,
            }
            .map(TypeName::Const))
        })
    }
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn array_index(
        &self,
        id: usize,
        len: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        // A runtime parameter is not a constant just because a particular
        // caller supplied a literal.
        if id < self.first_local_step() && !names.is_const_arg(id) {
            return Ok(None);
        }
        let Instruction::Literal(index @ (Value::I64(_) | Value::Usize(_))) =
            &self.steps[id].instruction
        else {
            return Ok(None);
        };
        index.array_slot(len).map(Some).ok_or_else(|| {
            Diagnostic::new(
                "IndexError",
                pos,
                format!("index {index} outside array of length {len}"),
            )
        })
    }

    pub(super) fn infer_lengths(
        &self,
        function: &Function<'_>,
        ids: &[usize],
        pos: Position,
    ) -> Result<IndexMap<String, Value>, Diagnostic> {
        fn collect(
            annotation: &TypeName,
            ty: &Ty,
            lengths: &mut IndexMap<String, usize>,
            pos: Position,
        ) -> Result<(), Diagnostic> {
            match annotation {
                TypeName::Applied {
                    constructor,
                    arguments,
                } if constructor == "Array" => {
                    if let ([item, n], Some((element, len))) =
                        (arguments.as_slice(), ty.array_parts())
                    {
                        if let TypeName::Named(name) = n
                            && let Some(old) = lengths.insert(name.clone(), len)
                            && old != len
                        {
                            return Err(Diagnostic::new(
                                "ShapeError",
                                pos,
                                format!("conflicting lengths for {name}: {old} and {len}"),
                            ));
                        }
                        collect(item, element, lengths, pos)?;
                    }
                }
                TypeName::Tuple(items) => {
                    if let Some(fields) = ty.tuple_fields() {
                        for (hint, actual) in items.iter().zip(fields) {
                            collect(hint, actual, lengths, pos)?;
                        }
                    }
                }
                TypeName::Applied { arguments, .. } => {
                    let args = match ty {
                        Ty::Struct(s) => &s.0.arguments,
                        Ty::Enum(e) => &e.0.arguments,
                        _ => return Ok(()),
                    };
                    for (hint, actual) in arguments.iter().zip(args) {
                        collect(hint, actual, lengths, pos)?;
                    }
                }
                _ => {}
            }
            Ok(())
        }
        let mut lengths = IndexMap::new();
        for (parameter, &id) in function.parameters.iter().zip(ids) {
            if let Some(hint) = &parameter.ty {
                collect(hint, &self.steps[id].ty, &mut lengths, pos)?;
            }
        }
        let mut values = IndexMap::new();
        for param in &function.const_parameters {
            let value = match (param.ty, lengths.get(param.name)) {
                ("usize", Some(&n)) => Value::Usize(n),
                ("i64", Some(&n)) => Value::I64(n as i64),
                _ => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!(
                            "cannot infer const parameter {} for {}. Supply explicit generic arguments",
                            param.name, function.name
                        ),
                    ));
                }
            };
            values.insert(param.name.into(), value);
        }
        Ok(values)
    }

    pub(super) fn array_literal(
        &mut self,
        module: usize,
        mut ids: Vec<usize>,
        repeat: Option<&Statement<'a>>,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        for &id in &ids {
            self.require_owned_slice(module, id, pos)?;
        }
        let ty = if let Some((&first, rest)) = ids.split_first() {
            for &id in rest {
                let at = self.steps[id].pos;
                self.unify_values(first, id, at, "array element")?;
            }
            self.argument_type(first, pos)?
        } else {
            self.type_variable()
        };
        let len = if let Some(count) = repeat {
            let value = self.nested_const(
                module,
                std::slice::from_ref(count),
                constants::Purpose::Value,
                pos,
                names,
            )?;
            match value {
                Value::Usize(n) => n,
                Value::I64(n) if n >= 0 => n as usize,
                _ => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "expected a nonnegative constant array length",
                    ));
                }
            }
        } else {
            ids.len()
        };
        if repeat.is_some() && len > 1 && (self.moves_data(&ty) || ty.owns_resources()) {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "array repeat requires a Copy element",
            ));
        }
        let array =
            RecordType::array(ty, len).map_err(|why| Diagnostic::new("CompileError", pos, why))?;
        if repeat.is_some() {
            ids.resize(len, ids[0]);
        }
        self.push(
            module,
            Instruction::Apply(Operator::Construct(array), ids),
            pos,
        )
    }
}
