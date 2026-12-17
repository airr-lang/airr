//! Static calls that return a borrow must forward the place, including the
//! lifetime declared by the callee, without materializing an owned result.
use super::*;
use crate::{
    check::NativeCall,
    modules::FunctionId,
    value::{ClosureType, Code},
};

struct Projection<'p, 'a> {
    id: FunctionId,
    function: &'p Function<'a>,
    inputs: Vec<Ty>,
    output: &'p Ty,
}

impl<'p, 'a> Emitter<'p, 'a> {
    pub(super) fn borrowed_callback(&self, m: usize, i: usize) -> Option<Value> {
        let f = &self.project.modules[m].file.functions[i];
        let inputs = self.callback_inputs(m, f)?;
        let (name, _, false) = self.helper(m, i, &inputs, None)? else {
            return None;
        };
        let ty = self.checked.steps.iter().find_map(|step| {
            let Ty::Closure(c) = &step.ty else {
                return None;
            };
            (c.0.module == self.project.modules[m].identity
                && matches!(&c.0.code, Code::Named(n) if n == f.name))
            .then(|| step.ty.clone())
        })?;
        // Explicit outlives bounds on the concrete function are early-bound.
        // Instantiate them inside each call to the higher-ranked callback.
        let args = (0..inputs.len())
            .map(|i| format!("arg{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        Some(Value::new(format!("|{args}| self::{name}({args})"), ty))
    }

    fn callback_inputs(&self, m: usize, f: &Function<'_>) -> Option<Vec<Ty>> {
        if m != self.module
            || f.is_generic()
            || f.is_async
            || f.raises.is_some()
            || f.infer_raises
            || f.return_origins.is_reference()
        {
            return None;
        }
        let output = self
            .project
            .resolve_type(m, f.returns.as_ref()?, f.pos, None)
            .ok()?;
        if !matches!(&output, Ty::Struct(s) if s.is_borrow()) {
            return None;
        }
        f.parameters
            .iter()
            .map(|p| {
                if p.mutable || p.reference {
                    return None;
                }
                self.project
                    .resolve_type(m, p.ty.as_ref()?, f.pos, None)
                    .ok()
            })
            .collect()
    }

    pub(super) fn borrowed_callback_bound(&self, callback: &ClosureType) -> Option<String> {
        let Code::Named(name) = &callback.0.code else {
            return None;
        };
        let (Item::Function(m, i), _) = self.project.direct(self.module, name)? else {
            return None;
        };
        let f = &self.project.modules[m].file.functions[i];
        let inputs = self.callback_inputs(m, f)?;
        let checked = crate::check::typed_entry(self.project, name, &inputs).ok()?;
        let fields = self.module_types?.field_sources(f, &checked)?;
        let params = inputs
            .iter()
            .map(|t| self.rust_type(t))
            .collect::<Option<_>>()?;
        let output = self.rust_type(&checked.steps[*checked.outputs.first()?].ty)?;
        fields.callback_bound(params, &output)
    }

    pub(super) fn shared_type(&self, ty: &Ty) -> Option<String> {
        Some(match ty {
            Ty::String => "&str".into(),
            Ty::Vector(item) => format!("&[{}]", self.rust_type(&item.ty())?),
            _ => format!("&{}", self.rust_type(ty)?),
        })
    }

    // One source site can be checked more than once. Only share a Rust
    // implementation if all its checked instantiations agree.
    fn projection(&self, matches: impl Fn(&NativeCall) -> bool) -> Option<Projection<'p, 'a>> {
        let mut calls = self.checked.frames().flat_map(|frame| {
            frame.native_calls.iter().filter_map(|c| {
                let id = c.reference_target?;
                if !matches(c) || c.module != self.module {
                    return None;
                }
                let inputs = c
                    .inputs
                    .iter()
                    .map(|&id| frame.steps[id].ty.clone())
                    .collect::<Vec<_>>();
                Some((id, inputs, &frame.steps[c.output].ty))
            })
        });
        let selected = calls.next()?;
        if calls.any(|other| other != selected) {
            return None;
        }
        let (id, inputs, output) = selected;
        let (_, function) = self.project.function(id);
        (inputs.len() == function.parameters.len()).then_some(Projection {
            id,
            function,
            inputs,
            output,
        })
    }

    // The callback's input lifetime is fresh for each invocation, independent
    // of the environment and of the enclosing function's own 'src lifetime.
    pub(super) fn projection_bound(&self, callback: &ClosureType) -> Option<String> {
        let Code::Named(name) = &callback.0.code else {
            return None;
        };
        if callback.0.module != self.project.modules[self.module].identity {
            return None;
        }
        let (Item::Function(m, i), _) = self.project.direct(self.module, name)? else {
            return None;
        };
        let projection = self.projection(|c| c.reference_target == Some(FunctionId::Free(m, i)))?;
        let f = projection.function;
        let mut params = Vec::new();
        for (i, (p, ty)) in f.parameters.iter().zip(&projection.inputs).enumerate() {
            if p.mutable {
                return None;
            }
            let mut param = if p.reference {
                self.shared_type(ty)?
            } else {
                self.rust_type(ty)?
            };
            if f.return_origins.parameters().contains(&i) {
                param = param.replacen('&', "&'call ", 1);
            }
            params.push(param);
        }
        if f.return_origins.is_static() {
            return Some(format!("impl Fn({}) -> &'static str", params.join(", ")));
        }
        let output = self
            .shared_type(projection.output)?
            .replacen('&', "&'call ", 1);
        Some(format!(
            "impl for<'call> Fn({}) -> {output}",
            params.join(", ")
        ))
    }

    pub(super) fn reference_call(
        &self,
        nodes: &'p [(Expr<'a>, Position)],
        scope: &Scope,
    ) -> Option<String> {
        let ((call, pos), mut rest) = nodes.split_last()?;
        let target = self.projection(|c| c.caller == (self.module, *pos))?;
        let params = &target.function.parameters;
        let (arguments, receiver) = match call {
            Expr::Call {
                arguments,
                dotted,
                name,
                ..
            } => {
                let receiver = if *dotted && arguments.len() + 1 == params.len() {
                    Some(name.split_once("::")?.0)
                } else {
                    None
                };
                (arguments, receiver)
            }
            Expr::Method { arguments, .. } => (arguments, None),
            _ => return None,
        };
        if arguments
            .iter()
            .any(|a| a.label.is_some() || a.access != Access::Read)
        {
            return None;
        }
        // The parser marks each argument's span on the expression stack.
        // Gather them backwards, then lower in source order.
        let mut operands = Vec::new();
        for _ in 0..arguments.len() + usize::from(matches!(call, Expr::Method { .. })) {
            let ((Expr::ArgumentValue(len), _), before) = rest.split_last()? else {
                return None;
            };
            let (prefix, expr) = before.split_at(before.len().checked_sub(*len)?);
            let name = match expr {
                [(Expr::Name(name), _)] => Some(name.as_str()),
                _ => None,
            };
            operands.push((name, expr));
            rest = prefix;
        }
        if let Some(name) = receiver {
            operands.push((Some(name), &[]));
        }
        if operands.len() != params.len() || !matches!(rest, [] | [(Expr::Callee { .. }, _)]) {
            return None;
        }
        let mut args = Vec::new();
        for (((name, expr), p), ty) in operands.into_iter().rev().zip(params).zip(&target.inputs) {
            if p.mutable {
                return None;
            }
            if p.reference
                && let Some(name) = name
                && let Some(Binding::Indirect {
                    ty: actual,
                    mutable: false,
                }) = scope.get(name)
                && actual == ty
            {
                args.push(parameter_name(name)?.to_owned());
                continue;
            }
            let operand = if let Some(name) = name
                && let Some(binding) = scope.get(name)
            {
                binding.read(name, false)?
            } else {
                self.expression(expr, scope, true, false)?
            };
            let value = match operand {
                Operand::Function(m, i) if !p.reference && matches!(ty, Ty::Closure(_)) => {
                    let callback =
                        self.projection(|c| c.reference_target == Some(FunctionId::Free(m, i)))?;
                    args.push(self.projection_helper(&callback)?);
                    continue;
                }
                Operand::BorrowedStr { value, .. } | Operand::BorrowedSlice(value)
                    if p.reference =>
                {
                    value
                }
                other => {
                    let mut value = other.value()?;
                    if p.reference && value.local {
                        value.code = format!("&{}", value.code);
                    } else if p.reference || !rust_copy(ty) {
                        return None;
                    }
                    value
                }
            };
            if value.fallible || value.ty != *ty {
                return None;
            }
            args.push(value.code);
        }
        let name = match call {
            Expr::Call { name, .. }
                if matches!(
                    scope.get(name.as_ref()),
                    Some(Binding::Value(Ty::Closure(_)))
                ) =>
            {
                ident(name)?.into()
            }
            _ => self.projection_helper(&target)?,
        };
        Some(format!("{name}({})", args.join(", ")))
    }

    fn projection_helper(&self, target: &Projection<'p, 'a>) -> Option<String> {
        let f = target.function;
        let name = match target.id {
            FunctionId::Free(..) => ident(f.name)?.to_owned(),
            // Separate impls can use the same method name.
            _ => {
                let mut name = format!("__airr_{}_{}_{}", ident(f.name)?, f.pos.line, f.pos.column);
                while self.project.direct(self.module, &name).is_some() {
                    name.push('_');
                }
                name
            }
        };
        if self
            .definitions
            .instances
            .borrow_mut()
            .insert(name.clone(), target.inputs.clone())
            .is_some_and(|prior| prior != target.inputs)
        {
            return None;
        }
        if !self.definitions.items.borrow().contains_key(&name) {
            self.definitions
                .items
                .borrow_mut()
                .insert(name.clone(), None);
            let mut emit = Emitter::new(
                self.project,
                self.checked,
                self.module,
                self.definitions,
                self.diagnostics,
                &f.body,
            );
            emit.module_types = self.module_types;
            let (code, false) =
                emit.function(&name, Some(f), &target.inputs, &f.body, target.output, true)?
            else {
                return None;
            };
            let code = format!(
                "{}\n{code}",
                self.project.source_comment(self.module, f.pos)
            );
            self.definitions
                .items
                .borrow_mut()
                .insert(name.clone(), Some((code, false)));
        }
        Some(format!("self::{name}"))
    }
}
