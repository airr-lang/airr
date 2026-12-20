use super::{
    Call, Diagnostic, Emitter, Step, Target, callback, expression, external_type, quote, type_name,
    unsupported,
};
use std::fmt::Write;

const REASON: &str = r#"function $reason(error: unknown): string {
  try {
    if (!(error instanceof Error)) return String(error);
    if (!(Symbol.for("airr.panic") in error)) return String(error.message);
  } catch {
    return "unprintable JavaScript exception";
  }
  throw error;
}"#;

const SYNC: &str = r#"function $sync<T>(value: T): T {
  if (((typeof value === "object" && value !== null) || typeof value === "function")
      && typeof Reflect.get(value, "then") === "function") {
    if (value instanceof Promise) void value.catch(() => {});
    throw new TypeError("expected synchronous callback");
  }
  return value;
}"#;

const JS_VALUE: &str = r#"function $jsValue<T>(read: () => T, site: readonly [string, string]): T {
  try {
    return read();
  } catch (error) {
    const [call, check] = site;
    return $fail(check + "Thrown(" + $debugText(call + $reason(error), '"') + ")");
  }
}"#;

const JS_TRY: &str = r#"function $jsTry<T>(read: () => T, call: string):
  { tag: "Ok", value: T } | { tag: "Err", error: { tag: "Thrown", value: string } } {
  try {
    return { tag: "Ok", value: read() };
  } catch (error) {
    return { tag: "Err", error: { tag: "Thrown", value: call + $reason(error) } };
  }
}"#;

fn call_site(step: &Step, name: &str) -> String {
    let site = step.caller.as_deref().map_or_else(
        || step.artifact_location(),
        |c| format!("{}:{}:{}", c.artifact_file, c.pos.line, c.pos.column),
    );
    quote(&format!("{site} {name}: "))
}

// A JS function forwarded through AirR belongs to its original caller. An
// adapter may release its own registration without invalidating the others.
const FORWARD: &str = r#"function $forward<A extends unknown[], R>(f: (...args: A) => R) {
  return $managed((...args: A) => $sync(f(...args)), false);
}"#;

#[cfg(feature = "compiler")]
pub(super) struct Import {
    pub module: std::path::PathBuf,
    pub name: String,
    pub local: String,
    prefix: Option<String>,
}

impl Emitter {
    pub(super) fn js_value(
        &mut self,
        step: &Step,
        check: &Step,
        name: &str,
        value: &str,
    ) -> String {
        self.helpers
            .extend([JS_VALUE, REASON, expression::FAIL, expression::DEBUG_TEXT]);
        let call = call_site(step, name);
        let site = quote(&check.runtime_error("ResultError", ""));
        let index = self.js_sites.len();
        self.js_sites.push((call, site));
        format!("$jsValue(() => {value}, $jsSite{index})")
    }

    // Built-in operations and bindings share one JsError representation.
    // Keep conversion inside the catch as well as invocation and await.
    pub(super) fn js_result(
        &mut self,
        step: &Step,
        name: &str,
        result: String,
        invoke: &str,
        value: &str,
        is_async: bool,
    ) -> String {
        self.helpers.insert(REASON);
        if !is_async && invoke.is_empty() {
            self.helpers.insert(JS_TRY);
            return format!("$jsTry(() => {value}, {})", call_site(step, name));
        }
        let (wait, function, returned, prefix) = if is_async {
            let prefix = format!("$site + {}", quote(&format!(" {name}: ")));
            ("await ", "async ", format!("Promise<{result}>"), prefix)
        } else {
            ("", "", result, call_site(step, name))
        };
        format!(
            r#"{wait}({function}(): {returned} => {{ try {{ {invoke}return {{ tag: "Ok", value: {value} }}; }} catch (e) {{ return {{ tag: "Err", error: {{ tag: "Thrown", value: {prefix} + $reason(e) }} }}; }} }})()"#
        )
    }

    #[cfg(feature = "compiler")]
    pub(super) fn import_binding(
        &mut self,
        module: &std::path::Path,
        name: &str,
        prefix: Option<&str>,
    ) -> String {
        if let Some(import) = self
            .imports
            .iter()
            .find(|i| i.module == module && i.name == name && i.prefix.as_deref() == prefix)
        {
            return import.local.clone();
        }
        let index = self.imports.len();
        let local = match prefix {
            Some(prefix) => format!("{prefix}${index}"),
            None => format!("$binding{index}"),
        };
        self.imports.push(Import {
            module: module.into(),
            name: name.into(),
            local: local.clone(),
            prefix: prefix.map(str::to_owned),
        });
        local
    }

    fn call_js(
        &mut self,
        step: &Step,
        steps: &[Step],
        ids: &[usize],
    ) -> Result<String, Diagnostic> {
        let (&callback, args) = ids.split_first().expect("checked callback receiver");
        let args = args
            .iter()
            .map(|&id| self.output(&steps[id].ty, &super::operand(id)))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| unsupported(step, "this callback argument"))?;
        let result =
            type_name(&step.ty).ok_or_else(|| unsupported(step, "this callback result"))?;
        let invoke = format!("$sync({}({}))", super::operand(callback), args.join(", "));
        let action = if step.ty == super::Ty::Null {
            // A TS void callback can return a value, e.g. () => count++.
            format!("{invoke}; return null;")
        } else {
            let value = self
                .input(&step.ty, "$raw")
                .ok_or_else(|| unsupported(step, "this callback result"))?;
            format!("const $raw = {invoke}; return {value};")
        };
        self.helpers.extend([expression::FAIL, REASON, SYNC]);
        let error = quote(&step.runtime_error("Panic", "TypeScript callback: "));
        Ok(format!(
            "((): {result} => {{ try {{ {action} }} catch (e) {{ return $fail({error} + $reason(e)); }} }})()"
        ))
    }

    pub(super) fn foreign(
        &mut self,
        step: &Step,
        steps: &[Step],
        call: &Call,
        ids: &[usize],
        mode: super::Emit,
    ) -> Result<String, Diagnostic> {
        if let Target::Queue(op) = &call.target {
            return super::js::queues::emit(self, step, steps, ids, *op);
        }
        if let Target::Js { .. } = &call.target {
            let check = match mode {
                super::Emit::JsValue { check, .. } => Some(&steps[check]),
                _ => None,
            };
            return self.js_call(step, steps, call, ids, check);
        }
        let mut params = vec![];
        let mut args = vec![];
        for (i, (name, &id)) in call.names.iter().zip(ids).enumerate() {
            let ty = &steps[id].ty;
            let invalid = || unsupported(step, format_args!("foreign value {ty:?}"));
            if let Some(callback) = call.callbacks.get(&i) {
                params.push(format!(
                    "{name}: {}",
                    callback.external().ok_or_else(invalid)?
                ));
                args.push(self.callback(callback, &super::operand(id))?);
                continue;
            }
            if call.target.callback_input(i).is_some() {
                self.helpers.extend([callback::MANAGED, SYNC, FORWARD]);
                args.push(format!("$forward({})", super::operand(id)));
                continue;
            }
            params.push(format!(
                "{name}: {}",
                external_type(ty).ok_or_else(invalid)?
            ));
            args.push(self.output(ty, &super::operand(id)).ok_or_else(invalid)?);
        }
        let args = args.join(", ");
        let result =
            type_name(&step.ty).ok_or_else(|| unsupported(step, "this TypeScript return type"))?;
        match &call.target {
            Target::Js { .. } | Target::Queue(_) => unreachable!(),
            Target::Callback => self.call_js(step, steps, ids),
            Target::Inline {
                body,
                lines_before: _lines,
                column: _column,
            } => {
                let external = external_type(&step.ty).unwrap();
                let name = format!("$expr{}", self.expressions.len());
                let value = self
                    .input(&step.ty, &format!("{name}({args})"))
                    .ok_or_else(|| unsupported(step, "this foreign return type"))?;
                writeln!(
                    self.expressions,
                    "function {name}({}): {external} {{",
                    params.join(", ")
                )
                .unwrap();
                #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
                self.expression_sites.push(super::Site {
                    offset: self.expressions.len(),
                    len: 0,
                    file: step.artifact_source.clone(),
                    pos: step.pos,
                });
                self.expressions.push_str("  return (\n");
                #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
                self.expression_sites.push(super::Site {
                    offset: self.expressions.len(),
                    len: body.len(),
                    file: step.artifact_source.clone(),
                    pos: super::Position {
                        line: step.pos.line + _lines,
                        column: *_column,
                    },
                });
                self.expressions.push_str(body);
                if !body.ends_with('\n') {
                    self.expressions.push('\n');
                }
                self.expressions.push_str("  );\n}\n");
                self.helpers.extend([expression::FAIL, REASON]);
                let error = quote(&step.runtime_error("Panic", ""));
                Ok(format!(
                    "((): {result} => {{ try {{ return {value}; }} catch (e) {{ return $fail({error} + $reason(e)); }} }})()"
                ))
            }
            #[cfg(feature = "compiler")]
            Target::Binding {
                module,
                name,
                placement,
                is_async,
                optional,
                ..
            } => {
                use super::Ty;
                if let Some(super::policy::Placement::Entry { prefix, .. }) = placement.as_deref() {
                    // A direct entry call cannot be wrapped in a try/catch IIFE.
                    let local = self.import_binding(module, name, prefix.as_deref());
                    return self
                        .input(&step.ty, &format!("{local}({args})"))
                        .ok_or_else(|| unsupported(step, "this entry-only result"));
                }
                let local = self.import_binding(module, name, None);
                let Ty::Enum(res) = &step.ty else {
                    return Err(unsupported(step, "invalid binding result"));
                };
                let success = &res.0.arguments[0];
                let inner = if *optional {
                    let Ty::Enum(opt) = success else {
                        return Err(unsupported(step, "invalid Option binding"));
                    };
                    &opt.0.arguments[0]
                } else {
                    success
                };
                if *is_async
                    && let Ty::Struct(record) = inner
                    && matches!(
                        super::opaque::host(record),
                        Some(super::opaque::Host::Standard(super::opaque::Js::Promise))
                    )
                {
                    return Err(unsupported(
                        step,
                        "an async binding returning JsPromise. Use a synchronous binding for a live Promise or declare the resolved type",
                    ));
                }
                let mut raw =
                    super::shape(inner, Some(super::boundary::Direction::IntoAirR)).unwrap();
                let mut value = self
                    .input(inner, "$raw")
                    .ok_or_else(|| unsupported(step, "this adapter return type"))?;
                if *optional {
                    raw.push_str(" | undefined");
                    value = format!(
                        r#"$raw === undefined ? {{ tag: "None" }} : {{ tag: "Some", value: {value} }}"#
                    );
                }
                let invoke = if *is_async {
                    format!(
                        r#"const $pending: Promise<{raw}> = {local}({args}); if (typeof $pending?.then !== "function") throw new TypeError("expected Promise"); const $raw = await $pending; "#
                    )
                } else {
                    format!("const $raw: {raw} = {local}({args}); ")
                };
                Ok(self.js_result(step, name, result, &invoke, &value, *is_async))
            }
        }
    }
}
