use super::{Compiler, Diagnostic, Expr, Position, Ty, TypeName};
use crate::parser::{Argument, DefaultArgument, Function, InherentImpl};
use std::collections::HashMap;

impl<'a> Function<'a> {
    /// Match the explicit arguments first so named vector arguments may
    /// appear in any order. The implicit length always occupies slot zero.
    pub(crate) fn length_source<T: Copy>(
        &self,
        vector: usize,
        arguments: &[Argument<'_>],
        args: &[T],
        pos: Position,
    ) -> Result<T, Diagnostic> {
        let params = self.parameters[1..]
            .iter()
            .map(|p| p.name)
            .collect::<Vec<_>>();
        let supplied = bind_arguments(self.name, &params, arguments, args, pos)?;
        Ok(supplied[vector - 1])
    }

    /// Find a parameter before argument evaluation, when a literal needs
    /// its context. Named arguments reserve their slots first.
    pub(super) fn parameter_for_argument(
        &self,
        args: &[Argument<'_>],
        slot: usize,
    ) -> Option<&crate::parser::Parameter<'a>> {
        match args.get(slot)?.label {
            Some(label) => self.parameters.iter().find(|p| p.name == label),
            None => self
                .parameters
                .iter()
                .filter(|p| {
                    args.len() >= self.parameters.len()
                        || !matches!(
                            p.default.as_deref(),
                            Some(DefaultArgument::VectorLength { .. })
                        )
                })
                .filter(|p| !args.iter().any(|a| a.label == Some(p.name)))
                .nth(args[..slot].iter().filter(|a| a.label.is_none()).count()),
        }
    }

    /// Reserve positional inputs for all required slots, including ones after
    /// an optional prefix (e.g. range(start = 0, stop, step = 1)). Insert only
    /// omitted literals. Explicit arguments keep their source evaluation order.
    pub(crate) fn omitted_defaults<'s>(
        &self,
        labels: impl ExactSizeIterator<Item = Option<&'s str>> + Clone,
        implicit_self: bool,
    ) -> Vec<(usize, &'a str, &DefaultArgument)> {
        let parameters = &self.parameters[usize::from(implicit_self)..];
        if labels.len() >= parameters.len() {
            return Vec::new();
        }
        let positional = labels.clone().filter(Option::is_none).count();
        let supplied = |name| labels.clone().any(|label| label == Some(name));
        let required = parameters
            .iter()
            .filter(|p| p.default.is_none() && !supplied(p.name))
            .count();
        let mut extra = positional.saturating_sub(required);
        let mut omitted = Vec::new();
        for (i, p) in parameters.iter().enumerate() {
            if let Some(value) = p.default.as_deref()
                && !supplied(p.name)
            {
                if extra == 0 {
                    omitted.push((i, p.name, value));
                } else {
                    extra -= 1;
                }
            }
        }
        omitted
    }
}

// Walk backwards over argument boundaries. Nested calls in later arguments
// cannot supply a type for the current argument.
pub(super) fn enclosing_call<'s, 'a>(
    tail: &'s [(Expr<'a>, Position)],
) -> Option<(&'s Expr<'a>, &'s [Argument<'a>], usize)> {
    for (end, (node, _)) in tail.iter().enumerate().skip(1) {
        let (Expr::Call { arguments, .. }
        | Expr::Method { arguments, .. }
        | Expr::Invoke(arguments)) = node
        else {
            continue;
        };
        let mut cursor = end;
        for i in (0..arguments.len()).rev() {
            if cursor == 1 {
                return Some((node, arguments, i));
            }
            let Some((Expr::ArgumentValue(len), _)) =
                cursor.checked_sub(1).and_then(|n| tail.get(n))
            else {
                break;
            };
            let Some(start) = cursor.checked_sub(1 + len) else {
                break;
            };
            cursor = start;
        }
    }
    None
}

// Expressions have already been evaluated in source order. Only their SSA
// references are rearranged when matching exact names to parameters or fields.
pub(crate) fn bind_arguments<T: Clone>(
    callee: &str,
    parameters: &[&str],
    arguments: &[Argument<'_>],
    ids: &[T],
    pos: Position,
) -> Result<Vec<T>, Diagnostic> {
    let error =
        |message: String| Diagnostic::new("ArgumentError", pos, format!("{callee}: {message}"));
    let mut slots = vec![None; parameters.len()];
    for (argument, id) in arguments.iter().zip(ids) {
        if let Some(name) = argument.label {
            let at = parameters
                .iter()
                .position(|p| *p == name)
                .ok_or_else(|| error(format!("unknown argument {name}")))?;
            if slots[at].replace(id.clone()).is_some() {
                return Err(error(format!("duplicate argument {name}")));
            }
        }
    }
    let mut empty = slots.iter_mut().filter(|s| s.is_none());
    for (_, id) in arguments.iter().zip(ids).filter(|(a, _)| a.label.is_none()) {
        *empty.next().ok_or_else(|| {
            error(format!(
                "expects {} arguments, received {}",
                parameters.len(),
                ids.len()
            ))
        })? = Some(id.clone());
    }
    slots
        .into_iter()
        .zip(parameters)
        .map(|(slot, name)| slot.ok_or_else(|| error(format!("missing argument {name}"))))
        .collect()
}

impl Compiler<'_, '_> {
    pub(super) fn constructor_arguments<'t>(
        &mut self,
        module: usize,
        call: super::Call<'_>,
        parameters: &[&str],
        fields: impl IntoIterator<Item = &'t TypeName>,
        ids: &[usize],
    ) -> Result<Vec<Ty>, Diagnostic> {
        if parameters.is_empty() && call.types.is_empty() {
            return Ok(vec![]);
        }
        if call.types.is_empty() {
            let mut bindings = HashMap::new();
            for (hint, &id) in fields.into_iter().zip(ids) {
                if self.steps[id].empty_group.is_none() {
                    self.infer_parameter(
                        hint,
                        &self.steps[id].ty.clone(),
                        parameters,
                        &mut bindings,
                        call.pos,
                    )?;
                }
            }
            Ok(parameters
                .iter()
                .map(|p| bindings.remove(*p).unwrap_or_else(|| self.type_variable()))
                .collect())
        } else {
            if call.types.len() != parameters.len() {
                return Err(Diagnostic::new(
                    "TypeError",
                    call.pos,
                    format!("{} expects {} type arguments", call.name, parameters.len()),
                ));
            }
            call.types
                .iter()
                .map(|t| {
                    self.project.bound_type(
                        module,
                        t,
                        &self.type_arguments,
                        self.imports(),
                        call.pos,
                    )
                })
                .collect()
        }
    }

    pub(super) fn infer_types(
        &mut self,
        owner: usize,
        function: &Function<'_>,
        block: Option<&InherentImpl<'_>>,
        ids: &[usize],
        explicit: Vec<Ty>,
        pos: Position,
    ) -> Result<HashMap<String, Ty>, Diagnostic> {
        if !explicit.is_empty() && explicit.len() != function.generics.len() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "{} expects {} type arguments, received {}",
                    function.name,
                    function.generics.len(),
                    explicit.len()
                ),
            ));
        }
        let mut bindings: HashMap<_, _> = function
            .generics
            .iter()
            .map(|s| s.to_string())
            .zip(explicit)
            .collect();
        let mut generics = function.generics.clone();
        if let Some(block) = block {
            generics.extend(&block.generics);
        }
        for (parameter, argument) in function.parameters.iter().zip(ids) {
            let Some(annotation) = &parameter.ty else {
                continue;
            };
            let annotation = match (block, annotation) {
                (Some(block), TypeName::Named(name)) if name == "Self" => &block.receiver,
                _ => annotation,
            };
            if self.steps[*argument].empty_group.is_some()
                && !annotation.any_name(&|n| generics.contains(&n))
            {
                continue;
            }
            let actual = self.argument_type(*argument, pos)?;
            self.infer_parameter(annotation, &actual, &generics, &mut bindings, pos)?;
        }
        for value in bindings.values_mut() {
            *value = self.resolve_inference(value, pos)?;
        }
        for &missing in &generics {
            if bindings.contains_key(missing) {
                continue;
            }
            // A callback can be the sole source of a method's output type.
            // Its signature is checked once the receiver's projections are in scope.
            let mut from_callback = false;
            for (_, bound) in &function.bounds {
                if bound
                    .arguments
                    .last()
                    .is_some_and(|ty| ty.any_name(&|n| n == missing))
                    && Some(self.project.trait_id(owner, bound, pos)?) == self.project.callable
                {
                    from_callback = true;
                    break;
                }
            }
            if from_callback {
                bindings.insert(missing.into(), self.type_variable());
                continue;
            }
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "cannot infer type parameter {missing} for {}",
                    function.name
                ),
            ));
        }
        Ok(bindings)
    }
    pub(super) fn infer_parameter(
        &mut self,
        hint: &TypeName,
        actual: &Ty,
        generics: &[&str],
        bindings: &mut HashMap<String, Ty>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        match hint {
            TypeName::Named(name) if generics.contains(&name.as_str()) => {
                if let Some(previous) = bindings.get(name) {
                    self.constrain_types(previous, actual, pos, name)?;
                } else {
                    bindings.insert(name.clone(), actual.clone());
                }
            }
            TypeName::Tuple(items) => {
                let Some(fields) = actual.tuple_fields() else {
                    if matches!(actual, Ty::Infer(_)) {
                        return Ok(());
                    }
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("expected {hint}, received {actual:?}"),
                    ));
                };
                if fields.len() != items.len() {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("expected {hint}, received {actual:?}"),
                    ));
                }
                for (hint, actual) in items.iter().zip(fields) {
                    self.infer_parameter(hint, actual, generics, bindings, pos)?;
                }
            }
            TypeName::Applied { arguments, .. } => {
                let args = match actual {
                    Ty::Struct(s) if s.is_box() => {
                        vec![self.project.expand_box_key(&s.0.arguments[0], pos)?]
                    }
                    Ty::Hash(t) => t.0.clone(),
                    Ty::Vector(el) => vec![el.ty()],
                    Ty::InferredVector(i) => vec![Ty::Infer(*i)],
                    Ty::Enum(e) => e.0.arguments.clone(),
                    Ty::Struct(s) => s.0.arguments.clone(),
                    Ty::Infer(_) => return Ok(()),
                    _ => {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("expected {hint}, received {actual:?}"),
                        ));
                    }
                };
                for (hint, actual) in arguments.iter().zip(&args) {
                    self.infer_parameter(hint, actual, generics, bindings, pos)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}
