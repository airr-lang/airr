//! Only the final by-value parameter can collect arguments. Resolve its
//! standard-library identity in the declaration, including imported aliases.
use super::{
    Argument, BorrowInput, Call, Callee, Compiler, Diagnostic, Expr, Instruction, Item, Locals,
    Operator, Position, Ty, TypeName, Value, Values,
};
use crate::{modules::FunctionId, parser::Parameter, value::RecordType};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Named,
    Positional,
}

pub(super) struct Tail<'t> {
    pub start: usize,
    pub ty: &'t TypeName,
    kind: Kind,
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn argument_tail<'t>(
        &self,
        owner: usize,
        params: &'t [Parameter<'_>],
        pos: Position,
    ) -> Result<Option<Tail<'t>>, Diagnostic> {
        let Some(param) = params.last() else {
            return Ok(None);
        };
        let Some(ty @ TypeName::Applied { constructor, .. }) = &param.ty else {
            return Ok(None);
        };
        if param.mutable || param.reference {
            return Ok(None);
        }
        let Some(item @ Item::Struct(..)) =
            self.project.type_item(owner, constructor, pos, None)?
        else {
            return Ok(None);
        };
        let kind = if item == self.project.std_item(&["table", "Positional"], pos)? {
            Kind::Positional
        } else if item == self.project.std_item(&["table", "Named"], pos)? {
            Kind::Named
        } else {
            return Ok(None);
        };
        Ok(Some(Tail {
            start: params.len() - 1,
            ty,
            kind,
        }))
    }

    pub(super) fn pack_arguments(
        &mut self,
        module: usize,
        nodes: &[(Expr<'a>, Position)],
        callee: Option<&Callee>,
        receiver: Option<usize>,
        ids: &mut Vec<usize>,
        places: &mut Vec<Option<BorrowInput>>,
        names: &mut Locals,
    ) -> Result<Option<Vec<Argument<'a>>>, Diagnostic> {
        let Some((
            node @ (Expr::Method {
                arguments, types, ..
            }
            | Expr::Call {
                arguments, types, ..
            }),
            pos,
        )) = nodes.last()
        else {
            return Ok(None);
        };
        let pos = *pos;
        let first = ids.first().map(|&id| &self.steps[id].ty);
        let Ok((id, receiver)) = self.argument_function(module, node, callee, receiver, first, pos)
        else {
            // Let normal overload resolution diagnose calls with no unique declaration.
            return Ok(None);
        };
        let (owner, function) = self.project.function(id);
        let skip = usize::from(receiver.is_some());
        let Some(tail) = self.argument_tail(owner, &function.parameters[skip..], pos)? else {
            return Ok(None);
        };
        let start = tail.start;
        if arguments.len() < start
            || (tail.kind == Kind::Named
                && arguments.len() > start
                && !arguments.iter().any(|a| a.label.is_some()))
        {
            return Ok(None);
        }
        let call = Call {
            name: function.name,
            arguments,
            places,
            types,
            pos,
        };
        let record = self.tail_record(module, id, receiver, &tail, call, ids)?;
        if arguments.len() == start + 1 && self.steps[ids[start]].ty == Ty::Struct(record.clone()) {
            return Ok(None);
        }
        let element = record.0.arguments[0].clone();
        // Recover each argument's position while skipping nested calls.
        let mut positions = Vec::with_capacity(arguments.len() - start);
        let mut cursor = nodes.len() - 1;
        for _ in start..arguments.len() {
            let (Expr::ArgumentValue(len), at) = &nodes[cursor - 1] else {
                return Err(Diagnostic::compiler("missing argument boundary"));
            };
            positions.push(*at);
            cursor -= len + 1;
        }
        positions.reverse();
        let mut labels = HashSet::new();
        // Check the whole label list before asking for conversions. A missing
        // From implementation must not obscure the second occurrence.
        for (arg, &at) in arguments[start..].iter().zip(&positions) {
            if tail.kind == Kind::Positional {
                if arg.label.is_some() {
                    return Err(Diagnostic::new(
                        "ArgumentError",
                        at,
                        "expected a positional argument",
                    ));
                }
                if arg.access != crate::parser::Access::Read {
                    return Err(Diagnostic::new(
                        "ArgumentError",
                        at,
                        "positional arguments take values",
                    ));
                }
                continue;
            }
            let Some(label) = arg.label else {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    at,
                    "expected a named output",
                ));
            };
            if !labels.insert(label) {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    at,
                    format!("duplicate output {label}"),
                ));
            }
            if arg.access != crate::parser::Access::Read {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    at,
                    "named outputs take values",
                ));
            }
        }
        let pair = (tail.kind == Kind::Named)
            .then(|| RecordType::tuple(vec![Ty::String, element.clone()]));
        let mut entries = Vec::with_capacity(positions.len());
        for (i, at) in (start..arguments.len()).zip(positions) {
            let mut value = ids[i];
            self.require_owned_slice(module, value, at)?;
            if tail.kind == Kind::Positional || self.steps[value].ty == element {
                self.check_owner_argument(module, value, places[i].as_ref(), names, at)?;
            } else {
                let call = Call {
                    name: "from",
                    arguments: &[Argument::default()],
                    places: &places[i..=i],
                    types: &[],
                    pos: at,
                };
                value = self.from_call(module, &element, call, vec![value], names)?;
            }
            let label = arguments[i].label;
            self.require_type(
                Some(element.clone()),
                value,
                at,
                label.unwrap_or(function.name),
            )?;
            let Some((label, pair)) = label.zip(pair.as_ref()) else {
                entries.push(value);
                continue;
            };
            let key = self.push(
                module,
                Instruction::Literal(Value::String(label.into())),
                at,
            )?;
            entries.push(self.push(
                module,
                Instruction::Apply(Operator::Construct(pair.clone()), vec![key, value]),
                at,
            )?);
        }
        let vector = if entries.is_empty() {
            let item = pair.map(Ty::Struct).unwrap_or(element);
            let el = item.element().ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("unsupported vector element type {item:?}"),
                )
            })?;
            self.push(
                module,
                Instruction::Literal(Value::Vector(el, Values(vec![]))),
                pos,
            )?
        } else {
            self.push(module, Instruction::Apply(Operator::Vector, entries), pos)?
        };
        let value = self.push(
            module,
            Instruction::Apply(Operator::Construct(record), vec![vector]),
            pos,
        )?;
        ids.truncate(start);
        ids.push(value);
        places.truncate(start);
        places.push(None);
        let mut packed = arguments[..start].to_vec();
        packed.push(Argument::default());
        Ok(Some(packed))
    }

    fn tail_record(
        &mut self,
        module: usize,
        id: FunctionId,
        receiver: Option<usize>,
        tail: &Tail<'_>,
        call: Call<'_>,
        ids: &[usize],
    ) -> Result<RecordType, Diagnostic> {
        let pos = call.pos;
        let (owner, function) = self.project.function(id);
        let mut bindings = self.tail_bindings(module, id, receiver, call.types, pos)?;
        let unresolved = |name: &str, bindings: &HashMap<String, Ty>| {
            function.generics.contains(&name) && !bindings.contains_key(name)
        };
        if tail.kind == Kind::Positional && tail.ty.any_name(&|n| unresolved(n, &bindings)) {
            // A fixed parameter can determine T even when the tail is empty.
            let end = function.parameters.len() - 1;
            let fixed = &function.parameters[end - tail.start..end];
            let labels: Vec<_> = fixed.iter().map(|p| p.name).collect();
            let order = super::bind_arguments(
                call.name,
                &labels,
                &call.arguments[..tail.start],
                &ids[..tail.start],
                pos,
            )?;
            for (parameter, id) in fixed.iter().zip(order) {
                if let Some(hint) = &parameter.ty
                    && hint.any_name(&|n| unresolved(n, &bindings))
                {
                    let actual = self.argument_type(id, pos)?;
                    self.infer_parameter(hint, &actual, &function.generics, &mut bindings, pos)?;
                }
            }
            let values = &ids[tail.start..];
            if let TypeName::Applied { arguments, .. } = tail.ty
                && let [element] = arguments.as_slice()
                && element.any_name(&|n| unresolved(n, &bindings))
                && let Some(&first) = values.first()
            {
                let actual = self.argument_type(first, pos)?;
                let prepacked = values.len() == 1
                    && self.project.nominal_item(&actual)
                        == Some(self.project.std_item(&["table", "Positional"], pos)?);
                self.infer_parameter(
                    if prepacked { tail.ty } else { element },
                    &actual,
                    &function.generics,
                    &mut bindings,
                    pos,
                )?;
            }
            for &name in &function.generics {
                if unresolved(name, &bindings) && tail.ty.any_name(&|n| n == name) {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("cannot infer type parameter {name} for {}", call.name),
                    ));
                }
            }
        }
        let Ty::Struct(record) = self
            .project
            .bound_type(owner, tail.ty, &bindings, None, pos)?
        else {
            return Err(Diagnostic::compiler("invalid argument collector"));
        };
        Ok(record)
    }

    // Column hints and argument packing must see the same specialization.
    pub(super) fn tail_bindings(
        &mut self,
        module: usize,
        id: FunctionId,
        receiver: Option<usize>,
        types: &[TypeName],
        pos: Position,
    ) -> Result<HashMap<String, Ty>, Diagnostic> {
        let project = self.project;
        let (_, function) = project.function(id);
        let mut bindings = HashMap::new();
        if let Some(receiver) = receiver {
            let ty = self.steps[receiver].ty.clone();
            if let Some(block) = project.inherent_block(id) {
                self.infer_parameter(&block.receiver, &ty, &block.generics, &mut bindings, pos)?;
            } else if let FunctionId::Default(tr, _) = id
                && let [index] = project.candidates(tr, &ty, None, pos)?.as_slice()
            {
                bindings.extend(project.trait_bindings(&project.instance(*index)));
            }
            bindings.insert("Self".into(), ty);
        }
        for (name, ty) in function.generics.iter().zip(types) {
            let ty = project.bound_type(module, ty, &self.type_arguments, self.imports(), pos)?;
            bindings.insert(name.to_string(), ty);
        }
        Ok(bindings)
    }
}
