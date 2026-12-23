//! The standard JS interface is part of the TS backend. A JsValue stores
//! exactly one raw JS value. Its outer object keeps undefined, null and
//! thenables distinct from optional results and async control flow.
use super::{Diagnostic, Emitter, Step, Target, Ty, type_name, unsupported};
use crate::{
    modules::Project,
    parser::{self, Expr, SourceFile, TypeName},
};

pub(super) mod binary;
pub(crate) mod queues;

pub(crate) const API: &str = include_str!("js.airr");

pub(crate) fn interface_source() -> String {
    let mut source = String::new();
    for line in API.lines() {
        source.push_str(line);
        if line.trim_start().starts_with("pub fn ") || line.starts_with("pub async fn ") {
            source.push_str(" { NULL }");
        }
        source.push('\n');
    }
    source
}

pub(crate) fn interface<'a>(project: &Project<'a>) -> Result<SourceFile<'a>, Diagnostic> {
    let mut file = parser::parse_from_line(
        project.keep_source(interface_source()),
        1,
        &project.cfg,
        false,
    )
    .map_err(|e| e.diagnostic)?;
    for handle in &mut file.structs {
        debug_assert!(super::opaque::Js::named(handle.name).is_some());
        handle.private_fields.push(0);
        handle.fields.push((
            super::opaque::JS_FIELD.into(),
            TypeName::Named("Null".into()),
            handle.pos,
        ));
    }
    install_functions(&mut file, "");
    Ok(file)
}

fn install_functions(file: &mut SourceFile<'_>, prefix: &str) {
    for module in &mut file.modules {
        let child = module.inline.as_mut().expect("inline std::js module");
        install_functions(child, &format!("{prefix}{}::", module.name));
    }
    for f in &mut file.functions {
        let target = Target::Js {
            name: format!("{prefix}{}", f.name),
            fallible: f.raises.is_some(),
            callback: None,
        };
        install(f, target);
    }
    for block in &mut file.inherent {
        let TypeName::Named(receiver) = &block.receiver else {
            unreachable!()
        };
        for f in &mut block.methods {
            let target = Target::Js {
                name: format!("{prefix}{receiver}::{}", f.name),
                fallible: f.raises.is_some(),
                callback: f
                    .parameters
                    .first()
                    .and_then(|p| super::callback::bound(f, p))
                    .map(|bound| Box::new(bound.arguments[0].clone())),
            };
            install(f, target);
        }
    }
}

// The host call already produces Result<T, JsError>. Give the synthetic
// function that exact return type so it forwards both variants unchanged.
pub(super) fn install(f: &mut parser::Function<'_>, target: Target) {
    let mut output = f.returns.clone().expect("checked JS return type");
    let inputs = f.parameters.iter().map(|p| p.name).collect();
    if f.raises.take().is_some() {
        output = TypeName::Applied {
            constructor: "Result".into(),
            arguments: vec![output, TypeName::Named("JsError".into())],
        };
        f.returns = Some(output.clone());
    }
    let body = &mut f.body[0].expression;
    *body = vec![(
        Expr::TsCall {
            target,
            inputs,
            output,
        },
        f.pos,
    )];
}

pub(super) const OBJECT: &str = r#"function $jsObject(v: unknown): object {
  if ((typeof v !== "object" || v === null) && typeof v !== "function") throw new TypeError("expected object");
  return v;
}"#;

// Keep the raw identity for adapters and one fulfilled observation for AirR.
// Attaching both handlers now also covers a rejection before the first wait.
pub(super) const PROMISE_TYPE: &str = "{ readonly raw: globalThis.Promise<unknown>; readonly outcome: globalThis.Promise<{ ok: boolean, value: unknown }> }";
pub(super) const OBSERVE: &str = r#"function $jsPromise(v: unknown) {
  type Outcome = { ok: boolean, value: unknown };
  let finish!: (result: Outcome) => void;
  const outcome = new globalThis.Promise<Outcome>(resolve => { finish = resolve });
  // The intrinsic checks the Promise internal slot, including across realms.
  // A plain thenable must not run user code during a type check.
  try {
    globalThis.Promise.prototype.then.call(v,
      (value: unknown) => finish({ ok: true, value }),
      (value: unknown) => finish({ ok: false, value }));
  } catch { throw new TypeError("expected Promise"); }
  return { raw: v as globalThis.Promise<unknown>, outcome };
}"#;

const OWN: &str = r#"function $jsOwn(v: unknown, key: string | number | symbol): { tag: "None" } | { tag: "Some", value: { raw: unknown } } {
  const obj = $jsObject(v);
  const d = Object.getOwnPropertyDescriptor(obj, key);
  if (!d) return { tag: "None" };
  const raw: unknown = Object.hasOwn(d, "value") ? d.value : d.get ? Reflect.apply(d.get, obj, []) : undefined;
  return { tag: "Some", value: { raw } };
}"#;

const DEFINE: &str = r#"function $jsDefine(v: unknown, key: string | number | symbol, value: unknown): null {
  Object.defineProperty($jsObject(v), key, { value, enumerable: true, writable: true, configurable: true });
  return null;
}"#;

// 2^32 - 1 is the largest length. As a property key it would silently
// create an ordinary named property instead of an array element.
const INDEX: &str = r#"function $jsIndex(i: bigint): number {
  if (i < 0n || i >= 4294967295n) throw new RangeError("invalid array index " + i);
  return Number(i);
}"#;

const REGEXP_INDEX: &str = r#"function $jsRegExpIndex(i: number): number {
  if (!Number.isSafeInteger(i) || i < 0) throw new RangeError("invalid RegExp lastIndex");
  return i;
}"#;

const REGEXP_EXEC: &str = r#"function $jsExec(r: globalThis.RegExp, text: string):
    { tag: "None" } | { tag: "Some", value: { raw: unknown[] } } {
  const raw = globalThis.RegExp.prototype.exec.call(r, text);
  return raw === null ? { tag: "None" } : { tag: "Some", value: { raw } };
}"#;

const MAP_GET: &str = r#"function $jsMapGet(map: globalThis.Map<unknown, unknown>, key: unknown): { tag: "None" } | { tag: "Some", value: { raw: unknown } } {
  if (!globalThis.Map.prototype.has.call(map, key)) return { tag: "None" };
  return { tag: "Some", value: { raw: globalThis.Map.prototype.get.call(map, key) } };
}"#;

const METHOD: &str = r#"function $jsMethod(receiver: object, key: string, args: unknown[]): unknown {
  const f: unknown = Reflect.get(receiver, key);
  if (typeof f !== "function") throw new TypeError("expected method " + key);
  return Reflect.apply(f, receiver, args);
}"#;

// Expose one stable function for add/removeEventListener. The managed
// callback owns the captures and release invalidates every alias.
const CALLBACK: &str = r#"function $jsCallback(cb: ((receiver: unknown, args: unknown[]) => unknown) & { release(): void }) {
  function invoke(this: unknown): unknown {
    "use strict";
    return cb(this, Array.from(arguments));
  }
  return { raw: invoke, release: cb.release };
}"#;

impl Emitter {
    pub(super) fn js_call(
        &mut self,
        step: &Step,
        steps: &[Step],
        call: &super::Call,
        ids: &[usize],
        check: Option<&Step>,
    ) -> Result<String, Diagnostic> {
        let Target::Js { name, fallible, .. } = &call.target else {
            unreachable!()
        };
        let name = name.as_str();
        let arg = |i: usize| super::operand(ids[i]);
        let raw = |i| format!("{}.raw", arg(i));
        let read = |emitter: &mut Self, expression: &str| {
            let Ty::Enum(res) = &step.ty else {
                unreachable!()
            };
            emitter
                .input(&res.0.arguments[0], expression)
                .ok_or_else(|| unsupported(step, format_args!("std::js::{name} result")))
        };
        let value = match name {
            "wait" => {
                let result =
                    type_name(&step.ty).ok_or_else(|| unsupported(step, "this Promise result"))?;
                let invoke = format!(
                    "const $settled = await {}.outcome; if (!$settled.ok) throw $settled.value; ",
                    arg(0)
                );
                return Ok(self.js_result(
                    step,
                    name,
                    result,
                    &invoke,
                    "({ raw: $settled.value })",
                    true,
                ));
            }
            "JsPromise::resolve" | "JsPromise::reject" | "JsPromise::all" | "JsPromise::race" => {
                let (_, method) = name.split_once("::").unwrap();
                let input = match method {
                    "all" | "race" => format!("{}.map(item => item.raw)", arg(0)),
                    _ => raw(0),
                };
                read(self, &format!("globalThis.Promise.{method}({input})"))?
            }
            "JsFunction::call" | "JsFunction::call_with" => {
                let receiver = if name == "JsFunction::call" {
                    "undefined".into()
                } else {
                    raw(1)
                };
                let args = arg(ids.len() - 1);
                format!(
                    "({{ raw: Reflect.apply({}, {receiver}, {args}.map(item => item.raw)) }})",
                    raw(0)
                )
            }
            "JsObject::call_method" => {
                self.helpers.insert(METHOD);
                format!(
                    "({{ raw: $jsMethod({}, {}, {}.map(item => item.raw)) }})",
                    raw(0),
                    arg(1),
                    arg(2)
                )
            }
            "JsCallback::new" => {
                self.helpers.insert(CALLBACK);
                let callback = call
                    .callbacks
                    .get(&0)
                    .ok_or_else(|| unsupported(step, "this dynamic callback"))?;
                let managed = self.callback(callback, &arg(0))?;
                format!("$jsCallback({managed})")
            }
            "JsCallback::as_function" => arg(0),
            "JsCallback::release" => format!("({}.release(), null)", arg(0)),
            "new_object" | "JsObject::new" => "({ raw: {} })".into(),
            "JsArray::new" => "({ raw: [] })".into(),
            "JsMap::new" => "({ raw: new globalThis.Map<unknown, unknown>() })".into(),
            "JsSet::new" => "({ raw: new globalThis.Set<unknown>() })".into(),
            "regex::compile" => format!("({{ raw: new globalThis.RegExp({}) }})", arg(0)),
            "regex::compile_with_flags" | "JsRegExp::new" => {
                format!("({{ raw: new globalThis.RegExp({}, {}) }})", arg(0), arg(1))
            }
            "JsRegExp::source" | "JsRegExp::flags" => {
                let key = name.strip_prefix("JsRegExp::").unwrap();
                read(self, &format!("{}.{}", raw(0), key))?
            }
            "JsRegExp::last_index" => {
                self.helpers.insert(REGEXP_INDEX);
                format!("BigInt($jsRegExpIndex({}.lastIndex))", raw(0))
            }
            "JsRegExp::set_last_index" => {
                self.helpers.insert(REGEXP_INDEX);
                format!(
                    "({}.lastIndex = $jsRegExpIndex(Number({})), null)",
                    raw(0),
                    arg(1)
                )
            }
            "JsRegExp::test" => format!(
                "globalThis.RegExp.prototype.test.call({}, {})",
                raw(0),
                arg(1)
            ),
            "JsRegExp::exec" => {
                self.helpers.insert(REGEXP_EXEC);
                format!("$jsExec({}, {})", raw(0), arg(1))
            }
            "JsRegExp::search" => read(self, &format!("BigInt({}.search({}))", arg(1), raw(0)))?,
            "JsRegExp::match_all" => read(
                self,
                &format!("Array.from({}.matchAll({}))", arg(1), raw(0)),
            )?,
            "JsRegExp::replace" | "JsRegExp::replace_all" => {
                let method = if name == "JsRegExp::replace" {
                    "replace"
                } else {
                    "replaceAll"
                };
                read(
                    self,
                    &format!("{}.{method}({}, {})", arg(1), raw(0), arg(2)),
                )?
            }
            "JsSymbol::new" => format!("({{ raw: Symbol({}) }})", arg(0)),
            "JsSymbol::for_key" => format!("({{ raw: Symbol.for({}) }})", arg(0)),
            "JsSymbol::as_value"
            | "JsRegExp::as_value"
            | "JsRegExp::as_object"
            | "JsObject::as_value"
            | "JsArray::as_value"
            | "JsFunction::as_object"
            | "JsFunction::as_value"
            | "JsPromise::as_value"
            | "JsPromise::as_object"
            | "JsArray::as_object"
            | "JsMap::as_value"
            | "JsMap::as_object"
            | "JsSet::as_value"
            | "JsSet::as_object" => arg(0),
            "JsObject::own_names" => {
                read(self, &format!("Object.getOwnPropertyNames({})", raw(0)))?
            }
            "JsObject::own_symbols" => {
                read(self, &format!("Object.getOwnPropertySymbols({})", raw(0)))?
            }
            "JsArray::len" => {
                self.helpers.insert(super::boundary::ARRAY_LENGTH);
                format!("BigInt($arrayLength({}))", raw(0))
            }
            "JsArray::from_vec" => {
                let values = self
                    .output(&steps[ids[0]].ty, &arg(0))
                    .ok_or_else(|| unsupported(step, "this JS array element type"))?;
                format!("({{ raw: {values} }})")
            }
            "null_value" => "({ raw: null })".into(),
            "undefined_value" => "({ raw: undefined })".into(),
            "from_bool" | "from_string" | "from_f64" | "from_i64" | "from_u64" | "from_i128"
            | "from_u128" => format!("({{ raw: {} }})", arg(0)),
            "same_value" => format!("Object.is({}, {})", raw(0), raw(1)),
            "is_undefined" => format!("{} === undefined", raw(0)),
            "is_null" => format!("{} === null", raw(0)),
            "kind" => format!(
                r#"{0} === null ? "null" : Array.isArray({0}) ? "array" : typeof {0}"#,
                raw(0)
            ),
            "get_own" | "JsObject::get_own" | "JsObject::get_symbol" => {
                self.helpers.extend([OBJECT, OWN]);
                let key = if name == "JsObject::get_symbol" {
                    raw(1)
                } else {
                    arg(1)
                };
                format!("$jsOwn({}, {key})", raw(0))
            }
            "define_own" | "JsObject::define_own" | "JsObject::define_symbol" => {
                self.helpers.extend([OBJECT, DEFINE]);
                let key = if name == "JsObject::define_symbol" {
                    raw(1)
                } else {
                    arg(1)
                };
                format!("$jsDefine({}, {key}, {})", raw(0), raw(2))
            }
            "JsArray::get" => {
                self.helpers.extend([OBJECT, OWN, INDEX]);
                format!("$jsOwn({}, $jsIndex({}))", raw(0), arg(1))
            }
            "JsArray::set" => {
                self.helpers.extend([OBJECT, DEFINE, INDEX]);
                format!("$jsDefine({}, $jsIndex({}), {})", raw(0), arg(1), raw(2))
            }
            "JsArray::delete" => {
                self.helpers.insert(INDEX);
                format!("Reflect.deleteProperty({}, $jsIndex({}))", raw(0), arg(1))
            }
            "JsMap::get" => {
                self.helpers.insert(MAP_GET);
                format!("$jsMapGet({}, {})", raw(0), raw(1))
            }
            "JsMap::set" => format!(
                "(globalThis.Map.prototype.set.call({}, {}, {}), null)",
                raw(0),
                raw(1),
                raw(2)
            ),
            "JsSet::add" => format!(
                "(globalThis.Set.prototype.add.call({}, {}), null)",
                raw(0),
                raw(1)
            ),
            _ if name.starts_with("JsMap::") || name.starts_with("JsSet::") => {
                // Use the built-in operations even when an instance has
                // own properties shadowing size, has, values, etc.
                let (collection, method) = name.split_once("::").unwrap();
                let class = if collection == "JsMap" {
                    "globalThis.Map"
                } else {
                    "globalThis.Set"
                };
                let receiver = raw(0);
                match method {
                    "len" => {
                        format!(r#"BigInt(Reflect.get({class}.prototype, "size", {receiver}))"#)
                    }
                    "has" | "delete" => {
                        format!("{class}.prototype.{method}.call({receiver}, {})", raw(1))
                    }
                    "clear" => format!("({class}.prototype.clear.call({receiver}), null)"),
                    "keys" | "values" => format!(
                        "Array.from({class}.prototype.{method}.call({receiver}), raw => ({{ raw }}))"
                    ),
                    _ => return Err(unsupported(step, format_args!("std::js::{name}"))),
                }
            }
            "bool_value"
            | "string_value"
            | "number_value"
            | "i64_value"
            | "u64_value"
            | "i128_value"
            | "u128_value"
            | "JsValue::as_object"
            | "JsValue::as_symbol"
            | "JsValue::as_array"
            | "JsValue::as_map"
            | "JsValue::as_set"
            | "JsValue::as_regexp"
            | "JsArray::to_vec"
            | "JsValue::as_array_buffer"
            | "JsValue::as_uint8_array"
            | "JsValue::as_data_view"
            | "JsValue::as_function"
            | "JsValue::as_promise" => read(self, &raw(0))?,
            _ => binary::emit(self, name, ids)
                .ok_or_else(|| unsupported(step, format_args!("std::js::{name}")))?,
        };
        if !*fallible {
            return Ok(value);
        }
        if let Some(check) = check {
            return Ok(self.js_value(step, check, name, &value));
        }
        let result = type_name(&step.ty).ok_or_else(|| unsupported(step, "this JS result"))?;
        Ok(self.js_result(step, name, result, "", &value, false))
    }
}
