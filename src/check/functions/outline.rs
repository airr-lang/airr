//! Share large native helpers after checking every inlined call. A second
//! check without caller facts must succeed, otherwise keep the original IR.
use super::{Checked, Compiler, Diagnostic, FunctionCall, FunctionId, IndexMap, Project, Ty};
use crate::parser::Function;

#[derive(Default)]
pub(in crate::check) struct Outlines {
    calls: IndexMap<FunctionId, usize>,
    last_end: usize,
}

// The host represents an opaque Rust value by a shared slot. Cloning the
// slot at a call boundary does not require the underlying type to be Clone.
pub(super) fn native_value(ty: &Ty) -> bool {
    match ty {
        Ty::Struct(s) if s.opaque_path().is_some() => true,
        Ty::Struct(s) if s.0.module != "<builtin>" || s.is_tuple() => {
            s.0.fields.iter().all(|f| native_value(&f.ty))
        }
        Ty::Enum(e) => {
            e.0.variants
                .iter()
                .flat_map(|v| &v.fields)
                .all(native_value)
        }
        Ty::Vector(e) => !e.ty().owns_resources() && native_value(&e.ty()),
        _ => matches!(
            ty,
            Ty::I64
                | Ty::Usize
                | Ty::RustNumber(_)
                | Ty::U8
                | Ty::Bool
                | Ty::String
                | Ty::Char
                | Ty::Null
                | Ty::F64
        ),
    }
}

impl Outlines {
    pub(in crate::check) fn observe(
        &mut self,
        id: FunctionId,
        f: &Function<'_>,
        start: usize,
        end: usize,
    ) {
        // Count only the innermost large body. Wrappers around it usually
        // shrink to a single call, even if they had thousands of steps.
        if end.saturating_sub(start) < 512
            || start < self.last_end
            || !matches!(id, FunctionId::Free(..))
            || f.is_generic()
            || f.is_async
            || f.const_only
            || f.allow_panic
            || f.returns.is_none()
            || f.return_origins.is_reference()
            || f.infer_raises
            || f.raises.is_some()
            || f.parameters.is_empty()
            || f.parameters
                .iter()
                .any(|p| p.ty.is_none() || !p.reference || p.mutable)
        {
            return;
        }
        *self.calls.entry(id).or_default() += 1;
        self.last_end = end;
    }

    pub(in crate::check) fn rebuild<'p, 'a>(
        &self,
        project: &'p Project<'a>,
        mut build: impl FnMut(&mut Compiler<'p, 'a>) -> Result<Option<Checked>, Diagnostic>,
    ) -> Option<Checked> {
        if !self.calls.values().any(|&count| count >= 2) {
            return None;
        }
        let mut caller = Compiler::new(project);
        let mut bodies = Vec::new();
        for (&id, &count) in &self.calls {
            if count < 2 {
                continue;
            }
            let (owner, f) = project.function(id);
            let inputs = f
                .parameters
                .iter()
                .map(|p| {
                    project
                        .resolve_type(owner, p.ty.as_ref()?, f.pos, None)
                        .ok()
                })
                .collect::<Option<Vec<_>>>()?;
            if !inputs
                .iter()
                .any(|t| matches!(t, Ty::Struct(s) if s.opaque_path().is_some()))
                || !inputs
                    .iter()
                    .all(|t| !t.carries_borrow() && native_value(t))
            {
                continue;
            }
            let mut callee = Compiler::new(project);
            callee.defining = Some(id);
            let (body, errors) = callee.check_function_body(id, &inputs, true).ok()?;
            let output = body.steps[body.outputs[0]].ty.clone();
            if !callee.functions.0.is_empty()
                || !body.workers.is_empty()
                || output.carries_borrow()
                || !native_value(&output)
            {
                continue;
            }
            let index = bodies.len();
            bodies.push(body);
            caller.functions.0.insert(
                (id, false),
                FunctionCall {
                    index,
                    inputs,
                    output,
                    errors,
                },
            );
        }
        if bodies.is_empty() {
            return None;
        }
        let mut compact = build(&mut caller).ok()??;
        if caller.functions.0.len() != bodies.len()
            || !compact.workers.is_empty()
            || compact.is_async
        {
            return None;
        }
        compact.functions = bodies;
        Some(compact)
    }
}
