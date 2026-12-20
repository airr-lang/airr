//! AirR keeps a closure's captures as slots. Only a value escaping to JS
//! needs a real function with a lifetime independent of its defining frame.
use super::{
    Checked, Diagnostic, Emitter, Position, Target, Ty, exports, external_type, type_name,
};
use crate::{
    modules::Project,
    parser::{Function, Parameter, TraitRef, TypeName},
    value::{ClosureLayout, ClosureType, Code},
};
use std::{fmt::Write, sync::Arc};

pub(super) const CALLABLE: &str = r#"function $callable<T>(f: T): T {
  if (typeof f !== "function") throw new TypeError("expected callback");
  if (Reflect.get(f, "once") === true) throw new TypeError("Fn requires a repeatable callback");
  return f;
}"#;

pub(super) const MANAGED: &str = r#"function $managed<A extends unknown[], R, Once extends boolean>(
  body: ((...args: A) => R) | undefined, once: Once
) {
  function release(): void { body = undefined; }
  const invoke = (...args: A): R => {
    const run = body;
    if (!run) throw new Error("AirR callback was released or already called");
    if (once) release();
    return run(...args);
  };
  return Object.freeze(Object.assign(invoke, { once, release }));
}"#;

pub(crate) struct Body {
    pub program: Checked,
    pub inputs: Vec<Ty>,
    pub output: Ty,
    pub once: bool,
}

// Point to the application's call when an adapter lives in a dependency.
pub(crate) fn at_caller(
    project: &Project<'_>,
    caller: Option<&crate::check::InlineSite>,
    mut error: Diagnostic,
) -> Diagnostic {
    let entry = &project.modules[0].source;
    if error.file.as_deref() != Some(entry.as_ref())
        && let Some(site) =
            std::iter::successors(caller, |s| s.parent.as_deref()).find(|s| s.file == *entry)
    {
        error.file = None;
        error.pos = site.pos;
        error = error.in_file(entry);
    }
    error
}

// A binding can be several calls below the user-facing helper. Report an
// invalid capture at its lambda, leaving errors within the body untouched.
pub(crate) fn at_definition(
    project: &Project<'_>,
    closure: &ClosureType,
    fallback: Position,
    mut error: Diagnostic,
) -> Diagnostic {
    if error.file.is_none()
        && error.pos == fallback
        && let Code::Lambda(_, line, column) = &closure.0.code
        && let Some(module) = project
            .modules
            .iter()
            .find(|m| m.identity == closure.0.module)
    {
        error.pos = Position {
            line: *line,
            column: *column,
        };
        error = error.in_file(&module.source);
    }
    error
}

impl Target {
    pub(crate) fn callback_input(&self, _index: usize) -> Option<&TypeName> {
        if _index == 0
            && let Target::Js { callback, .. } = self
        {
            return callback.as_deref();
        }
        #[cfg(feature = "compiler")]
        if let Target::Binding { callbacks, .. } = self {
            return callbacks.get(_index)?.as_ref();
        }
        None
    }
}

pub(crate) fn check_value(
    project: &Project<'_>,
    ty: &Ty,
    pos: Position,
    dynamic: bool,
) -> Result<(), Diagnostic> {
    let boundary = if dynamic {
        exports::Boundary::Standard
    } else {
        exports::Boundary::Public
    };
    exports::check_value(project, ty, pos, boundary)
}

pub(super) fn bound<'a>(f: &'a Function<'_>, p: &Parameter<'_>) -> Option<&'a TraitRef> {
    let TypeName::Named(name) = p.ty.as_ref()? else {
        return None;
    };
    f.bounds
        .iter()
        .find(|(n, b)| *n == name && b.call_signature)
        .map(|(_, b)| b)
}

// An Fn parameter with a fully specified signature has one JS representation.
// Type variables for arbitrary data would require a separate specialization policy.
pub(super) fn concrete(f: &Function<'_>) -> bool {
    !f.is_generic()
        || (!f.generics.is_empty()
            && !f.is_indexed()
            && f.const_parameters.is_empty()
            && f.generics.len() == f.bounds.len()
            && f.generics.iter().all(|name| {
                f.parameters.iter().any(|p| {
                    matches!(&p.ty, Some(TypeName::Named(n)) if n == name) && bound(f, p).is_some()
                })
            }))
}

pub(super) fn import(
    project: &Project<'_>,
    bound: &TraitRef,
    pos: Position,
) -> Result<Ty, Diagnostic> {
    if Some(project.trait_id(0, bound, pos)?) != project.callable {
        return Err(Diagnostic::new("TypeError", pos, "expected Fn callback"));
    }
    let resolve = |t| project.bound_type(0, t, &Default::default(), None, pos);
    let params = resolve(&bound.arguments[0])?;
    let result = resolve(&bound.arguments[1])?;
    Ok(Ty::Closure(ClosureType(Arc::new(ClosureLayout {
        code: Code::TsCallback(params, result),
        module: project.modules[0].identity.clone(),
        captures: vec![],
        loans: vec![],
        bounds: vec![],
        generics: vec![],
    }))))
}

pub(super) fn signature(
    input: &Ty,
    output: &Ty,
    mut render: impl FnMut(&Ty) -> Option<String>,
) -> Option<String> {
    function_type(input.tuple_fields()?, output, &mut render)
}

fn function_type(
    inputs: &[Ty],
    output: &Ty,
    render: &mut impl FnMut(&Ty) -> Option<String>,
) -> Option<String> {
    let params = inputs
        .iter()
        .enumerate()
        .map(|(i, t)| Some(format!("arg{i}: {}", render(t)?)))
        .collect::<Option<Vec<_>>>()?;
    let result = if *output == Ty::Null {
        "void".to_string()
    } else {
        render(output)?
    };
    Some(format!("({}) => {result}", params.join(", ")))
}

impl Body {
    fn signature(&self, mut render: impl FnMut(&Ty) -> Option<String>) -> Option<String> {
        let f = function_type(&self.inputs, &self.output, &mut render)?;
        Some(format!(
            "({f}) & {{ readonly once: {}; release(): void }}",
            self.once
        ))
    }

    pub(super) fn declaration(
        &self,
        project: &Project<'_>,
        types: &mut exports::Types,
    ) -> Option<String> {
        self.signature(|t| exports::public_type(project, t, types))
    }

    pub(super) fn external(&self) -> Option<String> {
        self.signature(external_type)
    }
}

impl Emitter {
    pub(super) fn callback(&mut self, body: &Body, value: &str) -> Result<String, Diagnostic> {
        let index = self.callback_count;
        self.callback_count += 1;
        self.helpers.insert(MANAGED);
        let program = &body.program;
        let arguments = &program.blocks[0].arguments;
        let locals = super::Locals::new(program, true);
        let unsupported = || Diagnostic::compiler("invalid checked TypeScript callback signature");
        let params = arguments
            .iter()
            .map(|&id| {
                Some(format!(
                    "{}: {}",
                    locals.names[id],
                    type_name(&program.steps[id].ty)?
                ))
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(unsupported)?;
        let env = type_name(&program.steps[arguments[0]].ty).ok_or_else(unsupported)?;
        let result = type_name(&body.output).ok_or_else(unsupported)?;
        // Emit the same checked function as a module entry, placing its body
        // before any outer function that may still be under construction.
        let start = self.body.len();
        #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
        let site = self.sites.len();
        writeln!(
            self.body,
            "function $callback{index}({}): {result} {{",
            params.join(", ")
        )
        .unwrap();
        self.function(program, locals, true, None)?;
        self.body.push_str("}\n");
        #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
        for mut mark in self.sites.drain(site..) {
            mark.offset = self.expressions.len() + (mark.offset - start);
            self.expression_sites.push(mark);
        }
        self.expressions.push_str(&self.body.split_off(start));

        // A factory snapshots the current environment even inside a loop,
        // where the generated SSA variables are reassigned on each iteration.
        let mut signature = vec![];
        let mut args = vec!["env".to_string()];
        for (i, t) in body.inputs.iter().enumerate() {
            let name = format!("arg{i}");
            signature.push(format!(
                "{name}: {}",
                external_type(t).ok_or_else(unsupported)?
            ));
            args.push(self.input(t, &name).ok_or_else(unsupported)?);
        }
        let call = format!("$callback{index}({})", args.join(", "));
        let run = if body.output == Ty::Null {
            format!("{{ {call}; }}")
        } else {
            self.output(&body.output, &call).ok_or_else(unsupported)?
        };
        writeln!(
            self.expressions,
            "function $wrap{index}(env: {env}): {} {{\n  return $managed(({}) => {run}, {});\n}}",
            body.external().ok_or_else(unsupported)?,
            signature.join(", "),
            body.once
        )
        .unwrap();
        Ok(format!("$wrap{index}({value})"))
    }
}
