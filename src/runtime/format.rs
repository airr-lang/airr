use super::collections::Heap;
use crate::value::{FormatPiece, FormatPlan, Ty};
use std::fmt::{self, Formatter};

pub(super) fn render(plan: &FormatPlan, heap: &Heap, types: &[Ty], args: &[u64]) -> String {
    let mut text = String::new();
    let mut args = types.iter().zip(args.iter().copied());
    for piece in &plan.0 {
        let FormatPiece::Hole(spec) = piece else {
            if let FormatPiece::Text(s) = piece {
                text.push_str(s);
            }
            continue;
        };
        let (ty, word) = args.next().expect("checked format argument");
        let f = &mut Formatter::new(&mut text, spec.options());
        let kind = spec.kind.as_str();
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
        match ty {
            Ty::Null => fmt::Debug::fmt(&(), f),
            Ty::String => display(heap.borrow_string(word).expect("checked string"), kind, f),
            Ty::Bool => display(&(word != 0), kind, f),
            Ty::Char => display(&char::from_u32(word as u32).expect("checked char"), kind, f),
            Ty::U8 => integer(&(word as u8), kind, f),
            Ty::Usize => integer(&word, kind, f),
            Ty::I64 => integer(&(word as i64), kind, f),
            Ty::F64 => number(&f64::from_bits(word), kind, f),
            _ => unreachable!("checked format operand"),
        }
        .expect("writing to a String");
    }
    text
}
