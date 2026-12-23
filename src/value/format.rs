use super::{Ty, Value};
use std::borrow::Borrow;
use std::fmt::{self, Formatter, Write};

#[cfg(feature = "frontend")]
pub(crate) struct LimitedText<'a> {
    pub text: &'a mut String,
    pub limit: usize,
}

#[cfg(feature = "frontend")]
impl Write for LimitedText<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.text.len().saturating_add(s.len()) > self.limit {
            return Err(fmt::Error);
        }
        self.text.push_str(s);
        Ok(())
    }
}

#[cfg_attr(feature = "compiler", pliron::derive::format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum PrintMacro {
    Print,
    Println,
    Eprint,
    Eprintln,
}

impl PrintMacro {
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "print" => Self::Print,
            "println" => Self::Println,
            "eprint" => Self::Eprint,
            "eprintln" => Self::Eprintln,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Print => "print",
            Self::Println => "println",
            Self::Eprint => "eprint",
            Self::Eprintln => "eprintln",
        }
    }

    pub fn newline(self) -> bool {
        matches!(self, Self::Println | Self::Eprintln)
    }

    pub fn stderr(self) -> bool {
        matches!(self, Self::Eprint | Self::Eprintln)
    }
}

/// One format operation. Arguments are evaluated by AirR before formatting.
/// The operands of the operation follow the placeholders, including repeats.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct FormatPlan(pub Vec<FormatPiece>);

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum FormatPiece {
    Text(String),
    Hole(FormatSpec),
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct FormatSpec {
    pub fill: Option<char>,
    pub align: Option<char>,
    pub sign: Option<char>,
    pub alternate: bool,
    pub zero_pad: bool,
    pub width: Option<u16>,
    pub precision: Option<u16>,
    pub kind: String,
}

impl FormatSpec {
    // A generated plan miss uses the same structural rendering as print.
    // User-written format strings still require the normal format traits.
    pub(crate) fn diagnostic_value(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Vector(_) | Ty::Struct(_) | Ty::Enum(_)) && *self == Self::default()
    }

    pub fn accepts(&self, ty: &Ty) -> bool {
        if *ty == Ty::Null {
            return matches!(self.kind.as_str(), "?" | "x?" | "X?");
        }
        if let Ty::RustNumber(n) = ty {
            return match self.kind.as_str() {
                "" | "?" | "e" | "E" | "x?" | "X?" => true,
                "b" | "o" | "x" | "X" => *n != super::RustNumber::F32,
                _ => false,
            };
        }
        match self.kind.as_str() {
            "" | "?" => matches!(
                ty,
                Ty::String | Ty::Char | Ty::Bool | Ty::I64 | Ty::Usize | Ty::U8 | Ty::F64
            ),
            "e" | "E" => matches!(ty, Ty::F64 | Ty::I64 | Ty::Usize | Ty::U8),
            "b" | "o" | "x" | "X" => matches!(ty, Ty::I64 | Ty::Usize | Ty::U8),
            "x?" | "X?" => matches!(
                ty,
                Ty::String | Ty::Char | Ty::Bool | Ty::I64 | Ty::Usize | Ty::U8 | Ty::F64
            ),
            _ => false,
        }
    }

    fn options(&self) -> fmt::FormattingOptions {
        let mut options = fmt::FormattingOptions::new();
        options
            .fill(self.fill.unwrap_or(' '))
            .align(match self.align {
                Some('<') => Some(fmt::Alignment::Left),
                Some('>') => Some(fmt::Alignment::Right),
                Some('^') => Some(fmt::Alignment::Center),
                _ => None,
            })
            .sign(match self.sign {
                Some('+') => Some(fmt::Sign::Plus),
                Some('-') => Some(fmt::Sign::Minus),
                _ => None,
            })
            .alternate(self.alternate)
            .sign_aware_zero_pad(self.zero_pad)
            .width(self.width)
            .precision(self.precision)
            .debug_as_hex(match self.kind.as_str() {
                "x?" => Some(fmt::DebugAsHex::Lower),
                "X?" => Some(fmt::DebugAsHex::Upper),
                _ => None,
            });
        options
    }
}

fn display<T: fmt::Display + fmt::Debug + ?Sized>(
    v: &T,
    kind: &str,
    f: &mut Formatter<'_>,
) -> fmt::Result {
    match kind {
        "" => fmt::Display::fmt(v, f),
        "?" | "X?" | "x?" => fmt::Debug::fmt(v, f),
        _ => unreachable!("checked format specifier"),
    }
}
fn number<T: fmt::Display + fmt::Debug + fmt::LowerExp + fmt::UpperExp>(
    v: &T,
    kind: &str,
    f: &mut Formatter<'_>,
) -> fmt::Result {
    match kind {
        "e" => fmt::LowerExp::fmt(v, f),
        "E" => fmt::UpperExp::fmt(v, f),
        _ => display(v, kind, f),
    }
}
fn integer<
    T: fmt::Display
        + fmt::Debug
        + fmt::LowerExp
        + fmt::UpperExp
        + fmt::Binary
        + fmt::Octal
        + fmt::LowerHex
        + fmt::UpperHex,
>(
    v: &T,
    kind: &str,
    f: &mut Formatter<'_>,
) -> fmt::Result {
    match kind {
        "b" => fmt::Binary::fmt(v, f),
        "o" => fmt::Octal::fmt(v, f),
        "x" => fmt::LowerHex::fmt(v, f),
        "X" => fmt::UpperHex::fmt(v, f),
        _ => number(v, kind, f),
    }
}

impl FormatPlan {
    /// Both interpreters use Rust's formatter. The script writer can stop
    /// mid-field before width, precision or repeated arguments exhaust memory.
    pub(crate) fn write<T: Borrow<Value>>(
        &self,
        output: &mut dyn Write,
        mut args: impl Iterator<Item = T>,
    ) -> fmt::Result {
        for piece in &self.0 {
            let spec = match piece {
                FormatPiece::Text(text) => {
                    output.write_str(text)?;
                    continue;
                }
                FormatPiece::Hole(spec) => spec,
            };
            let arg = args.next().expect("checked format argument");
            let f = &mut Formatter::new(output, spec.options());
            let kind = spec.kind.as_str();
            match arg.borrow() {
                Value::Null => fmt::Debug::fmt(&(), f),
                Value::String(s) => display(s.as_str(), kind, f),
                Value::Bool(v) => display(v, kind, f),
                Value::Char(v) => display(&v.0, kind, f),
                Value::U8(v) => integer(v, kind, f),
                Value::U16(v) => integer(v, kind, f),
                Value::U128(v) => integer(&v.bits(), kind, f),
                Value::Usize(v) => integer(v, kind, f),
                Value::I8(v) => integer(v, kind, f),
                Value::I16(v) => integer(v, kind, f),
                Value::Isize(v) => integer(&(*v as isize), kind, f),
                Value::I128(v) => integer(&v.signed(), kind, f),
                Value::I64(v) => integer(v, kind, f),
                Value::I32(v) => integer(v, kind, f),
                Value::U32(v) => integer(v, kind, f),
                Value::U64(v) => integer(v, kind, f),
                Value::F32(bits) => number(&f32::from_bits(*bits), kind, f),
                Value::F64(bits) => number(&f64::from_bits(*bits), kind, f),
                v @ (Value::Vector(..) | Value::Struct(..) | Value::Variant(..)) => {
                    fmt::Display::fmt(v, f)
                }
                _ => unreachable!("checked format operand"),
            }?;
        }
        Ok(())
    }

    pub fn specs(&self) -> impl Iterator<Item = &FormatSpec> {
        self.0.iter().filter_map(|piece| match piece {
            FormatPiece::Text(_) => None,
            FormatPiece::Hole(spec) => Some(spec),
        })
    }

    pub fn template(&self) -> String {
        self.template_with_slots(None)
    }

    pub fn template_with_slots(&self, slots: Option<&[usize]>) -> String {
        let mut slots = slots
            .filter(|s| !s.iter().copied().eq(0..s.len()))
            .into_iter()
            .flatten();
        let mut text = String::new();
        for piece in &self.0 {
            match piece {
                FormatPiece::Text(s) => {
                    for ch in s.chars() {
                        text.push(ch);
                        if matches!(ch, '{' | '}') {
                            text.push(ch);
                        }
                    }
                }
                FormatPiece::Hole(spec) => {
                    text.push('{');
                    if let Some(slot) = slots.next() {
                        write!(text, "{slot}").unwrap();
                    }
                    if *spec != FormatSpec::default() {
                        text.push(':');
                        text.extend(spec.fill);
                        text.extend(spec.align);
                        text.extend(spec.sign);
                        if spec.alternate {
                            text.push('#');
                        }
                        if spec.zero_pad {
                            text.push('0');
                        }
                        if let Some(width) = spec.width {
                            write!(text, "{width}").unwrap();
                        }
                        if let Some(precision) = spec.precision {
                            write!(text, ".{precision}").unwrap();
                        }
                        text.push_str(&spec.kind);
                    }
                    text.push('}');
                }
            }
        }
        text
    }
}

#[cfg(feature = "compiler")]
mod ir {
    use super::*;
    use pliron::{
        combine::Parser,
        context::Context,
        parsable::{Parsable, ParseResult, StateStream},
        printable::{Printable, State},
    };

    impl Printable for FormatPlan {
        fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            Printable::fmt(
                &serde_json::to_string(self).map_err(|_| fmt::Error)?,
                ctx,
                state,
                f,
            )
        }
    }

    impl Parsable for FormatPlan {
        type Arg = ();
        type Parsed = Self;
        fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
            String::parser(())
                .and_then(|text| serde_json::from_str::<Self>(&text))
                .parse_stream(input)
                .into()
        }
    }
}
