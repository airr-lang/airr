use super::{Element, EnumType, RecordType, Ty};
#[cfg(feature = "compiler")]
use pliron::derive::format;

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
    pub fn key_supported(ty: &Ty) -> bool {
        matches!(
            ty,
            Ty::String | Ty::Vector(Element::U8) | Ty::ByteView | Ty::U8 | Ty::I64 | Ty::Bool
        )
    }

    pub fn accepts_query(&self, query: &Ty) -> bool {
        self.key() == query
            || matches!(
                self.key(),
                Ty::String | Ty::Vector(Element::U8) | Ty::ByteView
            ) && matches!(query, Ty::String | Ty::Vector(Element::U8) | Ty::ByteView)
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum HashOp {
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
}

impl HashOp {
    pub fn result_type(&self, args: &[Ty]) -> Result<Ty, String> {
        match (self, args) {
            (Self::Entry(e, _), [Ty::Hash(t), key])
                if t.value().is_some() && key == t.key() && e == &RecordType::entry(t) =>
            {
                Ok(Ty::Struct(e.clone()))
            }
            (Self::Get(e, _) | Self::Previous(e), [Ty::Hash(t), q])
                if t.accepts_query(q)
                    && let Some(v) = t.value()
                    && e.0.arguments
                        == [if matches!(self, Self::Get(..)) {
                            Ty::Struct(RecordType::borrowed(v.clone()))
                        } else {
                            v.clone()
                        }] =>
            {
                Ok(Ty::Enum(e.clone()))
            }
            (Self::New(t), [])
                if matches!(t.0.len(), 1 | 2) && HashType::key_supported(t.key()) =>
            {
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
            (Self::Contains, [Ty::Hash(t), q]) if t.accepts_query(q) => Ok(Ty::Bool),
            (Self::SlotValue, [Ty::Hash(t), q])
                if t.accepts_query(q)
                    && let Some(v) = t.value() =>
            {
                Ok(v.clone())
            }
            (Self::Remove, [ty @ Ty::Hash(t), q]) if t.accepts_query(q) => Ok(ty.clone()),
            (Self::GetOrDefault, [Ty::Hash(t), key, value])
                if t.key() == key && t.value() == Some(value) =>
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
