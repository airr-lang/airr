use super::{RecordType, Text, Ty};
#[cfg(feature = "frontend")]
use super::{RustNumber::*, Value};
#[cfg(feature = "compiler")]
use pliron::{
    combine::Parser,
    context::Context,
    derive::format,
    parsable::{Parsable, ParseResult, StateStream},
    printable::{Printable, State},
};
#[cfg(feature = "compiler")]
use std::fmt;
use std::{
    hash::{Hash, Hasher},
    sync::{Arc, OnceLock},
};

// Pliron can read and write u64 fields. Keep both halves of a 128-bit
// constant even when the host only needs the low bits of a later cast.
#[cfg_attr(feature = "compiler", format("`(` $0 `,` $1 `)`"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WideBits(u64, u64);

impl WideBits {
    pub fn new(bits: u128) -> Self {
        Self((bits >> 64) as u64, bits as u64)
    }

    pub fn bits(self) -> u128 {
        (u128::from(self.0) << 64) | u128::from(self.1)
    }

    pub fn signed(self) -> i128 {
        self.bits() as i128
    }
}

#[cfg(feature = "frontend")]
impl Value {
    pub(crate) fn contextual_number(ty: &Ty, digits: &str, negative: bool) -> Option<Self> {
        if !matches!(ty, Ty::U8 | Ty::RustNumber(_))
            || matches!(ty, Ty::RustNumber(F32)) != digits.contains(['.', 'e', 'E'])
        {
            return None;
        }
        Self::typed_number(ty, digits, negative)
    }

    // Parse in the declared type so literals never wrap or round via i64/f64.
    pub(crate) fn typed_number(ty: &Ty, digits: &str, negative: bool) -> Option<Self> {
        let signed;
        let s = if negative {
            signed = format!("-{digits}");
            &signed
        } else {
            digits
        };
        Some(match ty {
            Ty::U8 => Self::U8(s.parse().ok()?),
            Ty::I64 => Self::I64(s.parse().ok()?),
            Ty::F64 => Self::F64(s.parse::<f64>().ok()?.to_bits()),
            Ty::RustNumber(I8) => Self::I8(s.parse().ok()?),
            Ty::RustNumber(I16) => Self::I16(s.parse().ok()?),
            Ty::RustNumber(I32) => Self::I32(s.parse().ok()?),
            Ty::RustNumber(Isize) => Self::Isize(s.parse::<isize>().ok()? as i64),
            Ty::RustNumber(I128) => Self::I128(WideBits::new(s.parse::<i128>().ok()? as u128)),
            Ty::RustNumber(U16) => Self::U16(s.parse().ok()?),
            Ty::RustNumber(U32) => Self::U32(s.parse().ok()?),
            Ty::RustNumber(U64) => Self::U64(s.parse().ok()?),
            Ty::RustNumber(U128) => Self::U128(WideBits::new(s.parse().ok()?)),
            Ty::RustNumber(F32) => Self::F32(s.parse::<f32>().ok()?.to_bits()),
            _ => return None,
        })
    }

    pub(crate) fn scalar_cast(&self, target: &Ty) -> Option<Self> {
        let source = self.ty();
        if !source.can_cast_to(target) {
            return None;
        }
        if source == *target {
            return Some(self.clone());
        }
        // Cast directly to the destination width. Going through f64 can
        // double-round wide integers, and an intermediate integer can
        // change where a float saturates.
        macro_rules! cast {
            ($x:expr) => {
                match target {
                    Ty::U8 => Self::U8($x as u8),
                    Ty::Usize => Self::Usize($x as usize),
                    Ty::I64 => Self::I64($x as i64),
                    Ty::F64 => Self::F64(($x as f64).to_bits()),
                    Ty::RustNumber(I8) => Self::I8($x as i8),
                    Ty::RustNumber(I16) => Self::I16($x as i16),
                    Ty::RustNumber(I32) => Self::I32($x as i32),
                    Ty::RustNumber(I128) => Self::I128(WideBits::new($x as i128 as u128)),
                    Ty::RustNumber(Isize) => Self::Isize($x as isize as i64),
                    Ty::RustNumber(U16) => Self::U16($x as u16),
                    Ty::RustNumber(U32) => Self::U32($x as u32),
                    Ty::RustNumber(U64) => Self::U64($x as u64),
                    Ty::RustNumber(U128) => Self::U128(WideBits::new($x as u128)),
                    Ty::RustNumber(F32) => Self::F32(($x as f32).to_bits()),
                    _ => return None,
                }
            };
        }
        Some(match *self {
            Self::Bool(b) => cast!(u8::from(b)),
            Self::Char(ch) => cast!(u32::from(ch.0)),
            Self::U8(n) if *target == Ty::Char => Self::Char(UnicodeScalar(char::from(n))),
            Self::I8(n) => cast!(n),
            Self::I16(n) => cast!(n),
            Self::I32(n) => cast!(n),
            Self::I64(n) | Self::Isize(n) => cast!(n),
            Self::I128(n) => cast!(n.signed()),
            Self::U8(n) => cast!(n),
            Self::U16(n) => cast!(n),
            Self::U32(n) => cast!(n),
            Self::U64(n) => cast!(n),
            Self::Usize(n) => cast!(n),
            Self::U128(n) => cast!(n.bits()),
            Self::F32(bits) => cast!(f32::from_bits(bits)),
            Self::F64(bits) => cast!(f64::from_bits(bits)),
            _ => return None,
        })
    }
}

/// Store a Unicode scalar in AirR and use its decimal code point in Pliron.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnicodeScalar(pub char);

#[cfg(feature = "compiler")]
impl Printable for UnicodeScalar {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&u32::from(self.0), ctx, state, f)
    }
}

#[cfg(feature = "compiler")]
impl Parsable for UnicodeScalar {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        u32::parser(())
            .and_then(|code| char::try_from(code).map(Self))
            .parse_stream(input)
            .into()
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum CharOp {
    Next,
    IsAlphabetic,
    IsAlphanumeric,
    LenUtf8,
    ToString,
    IsAsciiAlphabetic,
    IsAsciiAlphanumeric,
}

impl CharOp {
    pub fn result_type(self, inputs: &[Ty]) -> Result<Ty, String> {
        match (self, inputs) {
            (Self::Next, [Ty::String, Ty::I64]) => {
                Ok(Ty::Struct(RecordType::tuple(vec![Ty::I64, Ty::Char])))
            }
            (
                Self::IsAlphabetic
                | Self::IsAlphanumeric
                | Self::IsAsciiAlphabetic
                | Self::IsAsciiAlphanumeric,
                [Ty::Char],
            ) => Ok(Ty::Bool),
            (Self::LenUtf8, [Ty::Char]) => Ok(Ty::I64),
            (Self::ToString, [Ty::Char]) => Ok(Ty::String),
            _ => Err(format!("{self:?} does not accept {inputs:?}")),
        }
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Pattern {
    pub text: Text,
    #[serde(skip)]
    compiled: Arc<OnceLock<Result<regex::Regex, String>>>,
}

impl Pattern {
    pub fn new(text: Text) -> Self {
        Self {
            text,
            compiled: Default::default(),
        }
    }
    pub fn regex(&self) -> Result<&regex::Regex, String> {
        self.compiled
            .get_or_init(|| regex::Regex::new(&self.text).map_err(|e| e.to_string()))
            .as_ref()
            .map_err(Clone::clone)
    }
}
impl PartialEq for Pattern {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}
impl Eq for Pattern {}
impl Hash for Pattern {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.text.hash(state);
    }
}
impl std::borrow::Borrow<str> for Pattern {
    fn borrow(&self) -> &str {
        &self.text
    }
}
#[cfg(feature = "compiler")]
impl Printable for Pattern {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&self.text, ctx, state, f)
    }
}
#[cfg(feature = "compiler")]
impl Parsable for Pattern {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        Text::parser(()).map(Self::new).parse_stream(input).into()
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum RegexOp {
    Compile,
    Test,
    Next,
    Replace,
    ReplaceAll,
}

impl RegexOp {
    pub fn result_type(self, inputs: &[Ty]) -> Result<Ty, String> {
        match (self, inputs) {
            (Self::Compile, [Ty::String]) => Ok(Ty::Regex),
            (Self::Test, [Ty::Regex, Ty::String]) => Ok(Ty::Bool),
            (Self::Next, [Ty::Regex, Ty::String, Ty::I64, Ty::I64]) => {
                Ok(Ty::Struct(RecordType::tuple(vec![Ty::I64, Ty::I64])))
            }
            (Self::Replace | Self::ReplaceAll, [Ty::Regex, Ty::String, Ty::String]) => {
                Ok(Ty::String)
            }
            _ => Err(format!("{self:?} does not accept {inputs:?}")),
        }
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum BigOp {
    Parse,
    FromInt,
    Text,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BigOp {
    pub fn result_type(self, inputs: &[Ty]) -> Result<Ty, String> {
        match (self, inputs) {
            (Self::Parse, [Ty::String])
            | (Self::FromInt, [Ty::I64])
            | (Self::Neg, [Ty::BigInt]) => Ok(Ty::BigInt),
            (Self::Text, [Ty::BigInt]) => Ok(Ty::String),
            (
                Self::Add | Self::Sub | Self::Mul | Self::Div | Self::Rem,
                [Ty::BigInt, Ty::BigInt],
            ) => Ok(Ty::BigInt),
            (
                Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge,
                [Ty::BigInt, Ty::BigInt],
            ) => Ok(Ty::Bool),
            _ => Err(format!("{self:?} does not accept {inputs:?}")),
        }
    }
    pub fn error(self) -> Option<&'static str> {
        match self {
            Self::Parse => Some("ParseError"),
            Self::Div | Self::Rem => Some("DivisionByZeroError"),
            _ => None,
        }
    }
    pub fn arithmetic(op: &super::Operator) -> Option<Self> {
        use super::Operator::*;
        Some(match op {
            Add => Self::Add,
            Sub => Self::Sub,
            Mul => Self::Mul,
            Div => Self::Div,
            Rem => Self::Rem,
            Neg => Self::Neg,
            Eq => Self::Eq,
            Ne => Self::Ne,
            Lt => Self::Lt,
            Le => Self::Le,
            Gt => Self::Gt,
            Ge => Self::Ge,
            _ => return None,
        })
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum NatOp {
    Tag,
    Succ,
    Pred,
    Add,
    Sub,
    Mul,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Even,
    ToIndex,
    Rem,
    FromIndex,
}

pub enum NatResult {
    Number(num_bigint::BigUint),
    Flag(bool),
    Tag(i64),
    Index(Option<usize>),
}

impl NatOp {
    pub fn result_type(self, inputs: &[Ty]) -> Result<Ty, String> {
        match (self, inputs) {
            (Self::Tag, [Ty::Nat]) => Ok(Ty::I64),
            (Self::ToIndex, [Ty::Nat]) => Ok(Ty::Usize),
            (Self::FromIndex, [Ty::I64]) => Ok(Ty::Nat),
            (Self::Even, [Ty::Nat]) => Ok(Ty::Bool),
            (Self::Succ | Self::Pred, [Ty::Nat]) => Ok(Ty::Nat),
            (Self::Add | Self::Sub | Self::Mul | Self::Rem, [Ty::Nat, Ty::Nat]) => Ok(Ty::Nat),
            (
                Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge,
                [Ty::Nat, Ty::Nat],
            ) => Ok(Ty::Bool),
            _ => Err(format!("{self:?} does not accept {inputs:?}")),
        }
    }

    pub fn arithmetic(op: &super::Operator) -> Option<Self> {
        use super::Operator::*;
        Some(match op {
            Add => Self::Add,
            Sub => Self::Sub,
            Mul => Self::Mul,
            Rem => Self::Rem,
            Eq => Self::Eq,
            Ne => Self::Ne,
            Lt => Self::Lt,
            Le => Self::Le,
            Gt => Self::Gt,
            Ge => Self::Ge,
            _ => return None,
        })
    }

    // Shared by constant evaluation and the CPU heap. Pred is emitted
    // only inside a successor branch.
    pub fn apply(self, a: &num_bigint::BigUint, b: Option<&num_bigint::BigUint>) -> NatResult {
        use NatResult::*;
        match self {
            Self::Tag => Tag(i64::from(a.bits() != 0)),
            Self::ToIndex => Index(a.try_into().ok()),
            Self::FromIndex => unreachable!("index conversion takes an i64"),
            Self::Even => Flag(!a.bit(0)),
            Self::Succ => Number(a + 1u32),
            Self::Pred => Number(a - 1u32),
            _ => {
                let b = b.expect("checked binary Nat operation");
                match self {
                    Self::Add => Number(a + b),
                    Self::Sub => Number(if a < b { Default::default() } else { a - b }),
                    Self::Mul => Number(a * b),
                    // Lean's Nat.mod is total, including n % 0 = n.
                    Self::Rem => Number(if b.bits() == 0 { a.clone() } else { a % b }),
                    Self::Eq => Flag(a == b),
                    Self::Ne => Flag(a != b),
                    Self::Lt => Flag(a < b),
                    Self::Le => Flag(a <= b),
                    Self::Gt => Flag(a > b),
                    Self::Ge => Flag(a >= b),
                    _ => unreachable!(),
                }
            }
        }
    }
}
