//! A dot column is meaningful only in an explicitly typed Expr context.
//! Calls go through the ordinary AirR checker, including privacy and ownership.
use super::{
    BorrowInput, Call, Callee, Compiler, Diagnostic, Expr, Item, Locals, Position, Target, Ty,
    TypeName, bind_arguments,
};
use crate::{modules::FunctionId, parser::Argument, value::Operator};

pub(super) fn missing_context(pos: Position) -> Diagnostic {
    Diagnostic::new(
        "TypeError",
        pos,
        "a dot column requires an Expr parameter or type annotation",
    )
}

impl<'a> Compiler<'_, 'a> {
    fn column_method(
        &self,
        module: usize,
        ty: &Ty,
        name: &str,
        pos: Position,
    ) -> Result<FunctionId, Diagnostic> {
        let methods = self.dot_methods(module, ty, name, pos)?;
        let mut selected = None;
        for (id, slot) in methods.traits {
            let f = &self.project.trait_decl(id).methods[slot].function;
            let rank = super::methods::receiver_rank(f);
            if selected.is_some_and(|(r, _)| r < rank) {
                break;
            }
            if self.project.candidates(id, ty, None, pos)?.is_empty() {
                continue;
            }
            if selected
                .replace((rank, FunctionId::Default(id, slot)))
                .is_some()
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("ambiguous method {name} for {ty:?}"),
                ));
            }
        }
        selected
            .map(|(_, id)| id)
            .or(methods.inherent)
            .ok_or_else(|| {
                let message = if methods.private {
                    format!("private method {name}")
                } else {
                    format!("{ty:?} has no method {name}")
                };
                Diagnostic::new("TypeError", pos, message)
            })
    }

    pub(super) fn argument_function(
        &self,
        module: usize,
        node: &Expr<'a>,
        callee: Option<&Callee>,
        receiver: Option<usize>,
        first: Option<&Ty>,
        pos: Position,
    ) -> Result<(FunctionId, Option<usize>), Diagnostic> {
        Ok(match node {
            Expr::Call { name, .. } => match callee {
                Some(Callee::Named(Some(Target::Item(Item::Function(m, i))))) => {
                    (FunctionId::Free(*m, *i), None)
                }
                Some(Callee::Named(Some(Target::Item(Item::Inherent(id))))) => (*id, None),
                Some(Callee::Named(Some(Target::Item(Item::TraitMethod(id, slot))))) => {
                    (FunctionId::Default(*id, *slot), None)
                }
                Some(Callee::Receiver(receiver, _)) => {
                    let method = name.rsplit("::").next().unwrap();
                    (
                        self.column_method(module, &self.steps[*receiver].ty, method, pos)?,
                        Some(*receiver),
                    )
                }
                _ => return Err(missing_context(pos)),
            },
            Expr::Method { name, .. } => {
                let receiver = receiver.ok_or_else(|| missing_context(pos))?;
                let name = self.query_method(module, receiver, name, first, pos)?;
                (
                    self.column_method(module, &self.steps[receiver].ty, name, pos)?,
                    Some(receiver),
                )
            }
            _ => return Err(missing_context(pos)),
        })
    }

    pub(super) fn column_type(
        &mut self,
        module: usize,
        hint: Option<&TypeName>,
        tail: &[(Expr<'a>, Position)],
        callee: Option<&Callee>,
        stack: &[usize],
        pos: Position,
    ) -> Result<Ty, Diagnostic> {
        let project = self.project;
        let ty = if let Some(hint) = hint {
            project.bound_type(module, hint, &self.type_arguments, self.imports(), pos)?
        } else if matches!(tail.first(), Some((Expr::Return, _))) {
            let id = self
                .calls
                .last()
                .and_then(|frame| frame.function)
                .ok_or_else(|| missing_context(pos))?;
            let (owner, function) = project.function(id);
            let hint = function
                .returns
                .as_ref()
                .ok_or_else(|| missing_context(pos))?;
            project.bound_type(owner, hint, &self.type_arguments, None, pos)?
        } else {
            let (node, arguments, index) =
                super::signature::enclosing_call(tail).ok_or_else(|| missing_context(pos))?;
            let receiver = stack.iter().rev().nth(index).copied();
            let (definition, receiver) =
                self.argument_function(module, node, callee, receiver, None, pos)?;
            let (owner, function) = project.function(definition);
            let skip = usize::from(receiver.is_some());
            let mut parameters = &function.parameters[skip..];
            let mut arguments = arguments;
            if let Some(tail) = self.argument_tail(owner, parameters, pos)? {
                if index >= tail.start {
                    let types = match node {
                        Expr::Call { types, .. } | Expr::Method { types, .. } => types,
                        _ => return Err(missing_context(pos)),
                    };
                    let bindings = self.tail_bindings(module, definition, receiver, types, pos)?;
                    let Ty::Struct(record) =
                        project.bound_type(owner, tail.ty, &bindings, None, pos)?
                    else {
                        return Err(missing_context(pos));
                    };
                    return Self::check_column_type(record.0.arguments[0].clone(), pos);
                }
                parameters = &parameters[..tail.start];
                arguments = &arguments[..arguments.len().min(tail.start)];
            }
            let labels: Vec<_> = parameters.iter().map(|p| p.name).collect();
            let indices: Vec<_> = (0..arguments.len()).collect();
            let order = bind_arguments(function.name, &labels, arguments, &indices, pos)?;
            let slot = order
                .iter()
                .position(|&i| i == index)
                .ok_or_else(|| missing_context(pos))?;
            let hint = parameters[slot]
                .ty
                .as_ref()
                .ok_or_else(|| missing_context(pos))?;
            // A scalar-or-expression parameter can supply the same column
            // context as Expr. Respect explicit specialization and the identity
            // of std::convert::Into, including aliases in another package.
            if let TypeName::Named(name) = hint
                && function.generics.contains(&name.as_str())
            {
                let types = match node {
                    Expr::Call { types, .. } | Expr::Method { types, .. } => types,
                    _ => return Err(missing_context(pos)),
                };
                let bindings = self.tail_bindings(module, definition, receiver, types, pos)?;
                if let Some(ty) = bindings.get(name) {
                    return Self::check_column_type(ty.clone(), pos);
                }
                let mut target = None;
                for (param, bound) in &function.bounds {
                    if *param == name
                        && let [to] = bound.arguments.as_slice()
                        && Item::Trait(project.trait_id(owner, bound, pos)?)
                            == project.std_item(&["convert", "Into"], pos)?
                    {
                        let ty = project.bound_type(owner, to, &bindings, None, pos)?;
                        if let Ok(ty) = Self::check_column_type(ty, pos)
                            && target.replace(ty).is_some()
                        {
                            return Err(missing_context(pos));
                        }
                    }
                }
                return target.ok_or_else(|| missing_context(pos));
            }
            project.resolve_type(owner, hint, pos, None)?
        };
        Self::check_column_type(ty, pos)
    }

    pub(super) fn is_column_type(ty: &Ty) -> bool {
        matches!(ty, Ty::Struct(s) if s.0.name == "Expr")
            || matches!(ty, Ty::Enum(e) if e.0.name == "Expr")
    }

    fn check_column_type(ty: Ty, pos: Position) -> Result<Ty, Diagnostic> {
        Self::is_column_type(&ty)
            .then_some(ty)
            .ok_or_else(|| missing_context(pos))
    }

    pub(super) fn column_operand(
        &mut self,
        module: usize,
        ty: &Ty,
        name: &str,
        input: (usize, Option<BorrowInput>),
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let (value, place) = input;
        if name == "lit" && &self.steps[value].ty == ty {
            return Ok(value);
        }
        let item = self
            .project
            .nominal_item(ty)
            .ok_or_else(|| missing_context(pos))?;
        let method = self
            .project
            .associated_function(module, item, name, self.imports().is_some())
            .map_err(|why| Diagnostic::new("TypeError", pos, why))?
            .ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("column expression requires Expr::{name}"),
                )
            })?;
        let call = Call {
            name,
            arguments: &[Argument::default()],
            places: &[place],
            types: &[],
            pos,
        };
        let result = self.call(
            module,
            Some(Target::Item(Item::Inherent(method))),
            call,
            vec![value],
            names,
        )?;
        self.require_type(Some(ty.clone()), result, pos, name)?;
        Ok(result)
    }

    pub(super) fn column_binary(
        &mut self,
        module: usize,
        ty: &Ty,
        op: &Operator,
        operands: (usize, usize),
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let name = match op {
            Operator::Eq => "eq",
            Operator::Ne => "ne",
            Operator::Ge => "ge",
            Operator::Gt => "gt",
            Operator::Le => "le",
            Operator::Lt => "lt",
            Operator::Add => "add",
            Operator::Sub => "sub",
            Operator::Mul => "mul",
            Operator::Div => "div",
            Operator::Rem => "rem",
            _ => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "unsupported column operation",
                ));
            }
        };
        let call = Call {
            name,
            arguments: &[Argument::default()],
            places: &[None],
            types: &[],
            pos,
        };
        let result = self.method_call(
            module,
            (operands.0, None, false),
            None,
            call,
            vec![operands.1],
            names,
        )?;
        self.require_type(Some(ty.clone()), result, pos, name)?;
        Ok(result)
    }
}
