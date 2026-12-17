use super::{RecordType, Text, Ty};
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
