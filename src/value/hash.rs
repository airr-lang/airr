use super::{Element, EnumType, RecordType, RustNumber, Ty};
#[cfg(feature = "compiler")]
use pliron::derive::format;

impl super::Value {
    // Match the writes of the generated Rust value, including length
    // prefixes and the UTF-8 string terminator, during constant evaluation.
    pub(crate) fn hash_input(&self, out: &mut Vec<u8>) -> Option<()> {
        use super::Value::*;
        match self {
            I8(n) => out.extend(n.to_ne_bytes()),
            I16(n) => out.extend(n.to_ne_bytes()),
            Isize(n) => out.extend((*n as isize).to_ne_bytes()),
            I128(n) | U128(n) => out.extend(n.bits().to_ne_bytes()),
            U16(n) => out.extend(n.to_ne_bytes()),
            I64(n) => out.extend(n.to_ne_bytes()),
            Usize(n) => out.extend(n.to_ne_bytes()),
            U32(n) => out.extend(n.to_ne_bytes()),
            I32(n) => out.extend(n.to_ne_bytes()),
            U64(n) => out.extend(n.to_ne_bytes()),
            Char(c) => out.extend((c.0 as u32).to_ne_bytes()),
            U8(n) => out.push(*n),
            Bool(b) => out.push(u8::from(*b)),
            Null => {}
            String(text) => {
                out.extend(text.as_bytes());
                out.push(255);
            }
            ByteView(text, start, len) => {
                out.extend(len.to_ne_bytes());
                out.extend(&text.as_bytes()[*start..*start + *len]);
            }
            SharedView(bytes) => {
                out.extend(bytes.0.len().to_ne_bytes());
                out.extend(bytes.0.as_ref());
            }
            Struct(_, items) | Variant(_, _, items) | Vector(_, items) => {
                match self {
                    Variant(e, tag, _) if e.0.variants.len() > 1 => out.extend(tag.to_ne_bytes()),
                    Struct(s, _) if s.is_array() => out.extend(items.0.len().to_ne_bytes()),
                    Vector(..) => out.extend(items.0.len().to_ne_bytes()),
                    _ => {}
                }
                for item in &items.0 {
                    item.hash_input(out)?;
                }
            }
            _ => return None,
        }
        Some(())
    }
}

#[cfg_attr(feature = "compiler", format("`[` vec($0, CharSpace(`,`)) `]`"))]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct HashType(pub Vec<Ty>);

impl HashType {
    pub fn name(&self) -> &'static str {
        if self.0.len() == 1 {
            "HashSet"
        } else {
            "HashMap"
        }
    }
    pub fn value(&self) -> Option<&Ty> {
        self.0.get(1)
    }
    pub fn key(&self) -> &Ty {
        &self.0[0]
    }
    // The IR carries layouts. The frontend additionally checks each nominal
    // declaration, including those nested inside a tuple, array or vector.
    pub fn structural(ty: &Ty, partial: bool, derives: &impl Fn(&Ty) -> bool) -> bool {
        let field = |t: &Ty| Self::structural(t, partial, derives);
        match ty {
            Ty::F64 | Ty::RustNumber(RustNumber::F32) => partial,
            Ty::String
            | Ty::ByteView
            | Ty::Char
            | Ty::Null
            | Ty::Bool
            | Ty::U8
            | Ty::I64
            | Ty::Usize
            | Ty::RustNumber(_) => true,
            Ty::Vector(e) => field(&e.ty()),
            Ty::Struct(s) if s.is_array() => field(&s.0.arguments[0]),
            Ty::Struct(s) => {
                (if s.is_tuple() {
                    s.0.fields.len() <= 12
                } else {
                    s.0.module != "<builtin>" && derives(ty)
                }) && s.0.fields.iter().all(|f| field(&f.ty))
            }
            Ty::Enum(e) => derives(ty) && e.0.variants.iter().flat_map(|v| &v.fields).all(field),
            _ => false,
        }
    }

    pub fn accepts_query(&self, query: &Ty) -> bool {
        self.key() == query
            || self.key().array_parts().is_some_and(|(element, _)| match query {
                Ty::Vector(e) => &e.ty() == element,
                Ty::ByteView => element == &Ty::U8,
                _ => false,
            })
            || matches!(
                self.key(),
                Ty::String | Ty::Vector(Element::U8) | Ty::ByteView
            ) && matches!(query, Ty::String | Ty::Vector(Element::U8) | Ty::ByteView)
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum HashOp {
    Bytes,
    Finish,
    Keys,
    New(HashType),
    Rebind,
    Entries,
    Contains,
    SlotValue,
    Put,
    Ensure,
    Replace,
    Remove,
    Len,
    Get(EnumType, String),
    Entry(RecordType, String),
    Previous(EnumType),
    GetOrDefault,
    SetInsert,
    SetRemove,
}

impl HashOp {
    pub(crate) fn accepts_borrowed_key(&self) -> bool {
        matches!(
            self,
            Self::Contains | Self::Get(..) | Self::Previous(_) | Self::Remove | Self::SetRemove
        )
    }

    pub fn needs_key(&self) -> bool {
        !matches!(
            self,
            Self::New(_) | Self::Len | Self::Rebind | Self::Entries | Self::Keys | Self::Bytes | Self::Finish
        )
    }

    pub fn result_type(&self, args: &[Ty]) -> Result<Ty, String> {
        if self.needs_key()
            && let [Ty::Hash(t), q, ..] = args
        {
            // The checker has already resolved Eq and Hash. A handwritten
            // implementation can ignore non-hashable fields of a named key.
            if !matches!(t.key(), Ty::Struct(s) if s.named_layout())
                && !HashType::structural(t.key(), false, &|_| true)
            {
                return Err(format!(
                    "{} key {:?} must implement Eq + Hash",
                    t.name(),
                    t.key()
                ));
            }
            if t.key() != q && !(self.accepts_borrowed_key() && t.accepts_query(q)) {
                return Err(format!("{} expects key {:?}, got {q:?}", t.name(), t.key()));
            }
        }
        match (self, args) {
            (Self::Bytes, [key]) if HashType::structural(key, false, &|_| true) => Ok(Ty::Vector(Element::U8)),
            (Self::Finish, [Ty::Vector(Element::U8)]) => Ok(Ty::RustNumber(RustNumber::U64)),
            (Self::Keys, [Ty::Hash(table)]) =>
                Ty::vector_of(table.key()).ok_or_else(|| "invalid hash key type".into()),
            (Self::Entry(e, _), [Ty::Hash(t), _])
                if t.value().is_some() && e == &RecordType::entry(t) =>
            {
                Ok(Ty::Struct(e.clone()))
            }
            (Self::Get(e, _) | Self::Previous(e), [Ty::Hash(t), _])
                if let Some(v) = t.value()
                    && e.0.arguments
                        == [if matches!(self, Self::Get(..)) {
                            Ty::Struct(RecordType::borrowed(v.clone()))
                        } else {
                            v.clone()
                        }] =>
            {
                Ok(Ty::Enum(e.clone()))
            }
            (Self::New(t), []) if matches!(t.0.len(), 1 | 2) => {
                Ok(Ty::Hash(t.clone()))
            }
            (Self::Len, [Ty::Hash(_)]) => Ok(Ty::I64),
            (Self::Entries, [Ty::Hash(t)]) => {
                let pair = RecordType::tuple(vec![
                    t.key().clone(),
                    t.value().cloned().unwrap_or(Ty::Null),
                ]);
                Ty::vector_of(&Ty::Struct(pair)).ok_or_else(|| "invalid hash entry type".into())
            }
            (Self::Rebind, [t @ Ty::Hash(_)]) => Ok(t.clone()),
            (Self::Contains, [Ty::Hash(_), _]) => Ok(Ty::Bool),
            (Self::SetInsert | Self::SetRemove, [ty @ Ty::Hash(t), _]) if t.value().is_none() => {
                Ok(Ty::Struct(RecordType::tuple(vec![Ty::Bool, ty.clone()])))
            }
            (Self::SlotValue, [Ty::Hash(t), _]) if let Some(v) = t.value() => Ok(v.clone()),
            (Self::Remove, [ty @ Ty::Hash(_), _]) => Ok(ty.clone()),
            (Self::GetOrDefault, [Ty::Hash(t), _, value])
                if t.value() == Some(value) =>
            {
                Ok(value.clone())
            }
            (Self::Put | Self::Ensure | Self::Replace, [ty @ Ty::Hash(t), fields @ ..])
                if t.0 == fields =>
            {
                Ok(ty.clone())
            }
            _ => Err(format!("{self:?} does not accept {args:?}")),
        }
    }
}
