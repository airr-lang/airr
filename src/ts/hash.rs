//! AirR collections keep their value semantics. Only scalar keys have the
//! same equality in Rust and JS. In particular, JS compares arrays by identity.
use super::{Emitter, RustNumber, Step, Ty, type_name};
use crate::value::{HashOp, HashType};

pub(super) fn scalar(ty: &Ty) -> bool {
    match ty {
        Ty::String | Ty::Char | Ty::Null | Ty::Bool | Ty::U8 | Ty::I64 | Ty::Usize => true,
        Ty::RustNumber(number) => !matches!(number, RustNumber::F32),
        _ => false,
    }
}

pub(super) fn shape(
    table: &HashType,
    mut render: impl FnMut(&Ty) -> Option<String>,
) -> Option<String> {
    if !scalar(table.key()) {
        return None;
    }
    let key = render(table.key())?;
    Some(match table.value() {
        Some(value) => format!("globalThis.Map<{key}, {}>", render(value)?),
        None => format!("globalThis.Set<{key}>"),
    })
}

// A map can contain Null. Only a missing key produces None.
const LOOKUP: &str = r#"function $lookup<K, V>(m: globalThis.Map<K, V>, key: K): { tag: "None" } | { tag: "Some", value: V } {
  const value = m.get(key);
  return value === undefined && !m.has(key) ? { tag: "None" } : { tag: "Some", value: value as V };
}"#;

// A byte slice that isn't valid UTF-8 cannot match any AirR String key.
const TEXT: &str = r#"function $textKey(bytes: Uint8Array | number[]): string | undefined {
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(
      bytes instanceof Uint8Array ? bytes : Uint8Array.from(bytes));
  } catch { return undefined; }
}"#;

impl Emitter {
    pub(super) fn hash(
        &mut self,
        op: &HashOp,
        ids: &[usize],
        steps: &[Step],
        reuse: bool,
    ) -> Option<String> {
        use HashOp::*;
        if let New(table) = op {
            return Some(format!("new {}()", shape(table, type_name)?));
        }
        let &id = ids.first()?;
        let Ty::Hash(table) = &steps[id].ty else {
            return None;
        };
        let map = table.value().is_some();
        let source = super::operand(id);
        match op {
            Len => return Some(format!("BigInt({source}.size)")),
            Rebind => return Some(source),
            Keys => return Some(format!("Array.from({source}.keys())")),
            Entries if map => return Some(format!("Array.from({source}.entries())")),
            Entries => {
                return Some(format!(
                    "Array.from({source}, (k): [{}, null] => [k, null])",
                    type_name(table.key())?
                ));
            }
            _ => (),
        }
        let &key = ids.get(1)?;
        let bytes = *table.key() == Ty::String && steps[key].ty != Ty::String;
        let k = if bytes {
            "$key".to_string()
        } else {
            super::operand(key)
        };
        let read = match op {
            Entry(..) => return Some(k),
            Contains => format!("{source}.has({k})"),
            Get(..) | Previous(_) => {
                self.helpers.insert(LOOKUP);
                format!("$lookup({source}, {k})")
            }
            SlotValue => return Some(format!("{source}.get({k})!")),
            GetOrDefault => {
                return Some(format!(
                    "{source}.has({k}) ? {source}.get({k})! : {}",
                    super::operand(ids[2])
                ));
            }
            Put | Ensure | Replace | Remove | SetInsert | SetRemove => {
                let owner = if reuse {
                    source
                } else {
                    format!("new {}({source})", shape(table, type_name)?)
                };
                let write = match op {
                    SetInsert => {
                        format!("const $n = $t.size; $t.add({k}); return [$n !== $t.size, $t]")
                    }
                    SetRemove if bytes => {
                        "return [$key !== undefined && $t.delete($key), $t]".to_string()
                    }
                    SetRemove => format!("return [$t.delete({k}), $t]"),
                    Remove if bytes => "if ($key !== undefined) $t.delete($key)".to_string(),
                    Remove => format!("$t.delete({k})"),
                    Ensure => format!("if (!$t.has({k})) $t.set({k}, {})", super::operand(ids[2])),
                    _ if map => {
                        return Some(format!("{owner}.set({k}, {})", super::operand(ids[2])));
                    }
                    _ => return Some(format!("{owner}.add({k})")),
                };
                if matches!(op, SetInsert | SetRemove) {
                    let set = shape(table, type_name)?;
                    format!("((): [boolean, {set}] => {{ const $t = {owner}; {write}; }})()")
                } else {
                    format!("(() => {{ const $t = {owner}; {write}; return $t; }})()")
                }
            }
            _ => return None,
        };
        if !bytes {
            return Some(read);
        }
        self.helpers.insert(TEXT);
        let body = match op {
            Contains => format!("$key !== undefined && {read}"),
            Get(..) | Previous(_) => {
                format!("$key === undefined ? ({{ tag: \"None\" }} as const) : {read}")
            }
            Remove | SetRemove => read,
            _ => return None,
        };
        Some(format!(
            "(($key: string | undefined) => {body})($textKey({}))",
            super::operand(key)
        ))
    }
}
