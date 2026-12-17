use winnow::ascii::{digit0, digit1, take_escaped};
use winnow::combinator::{alt, opt};
use winnow::prelude::*;
use winnow::token::{any, none_of, one_of, take_till, take_while};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Skip,
    Newline,
    Name,
    Number,
    Text,
    Symbol,
    End,
}

fn number<'a>(input: &mut &'a str) -> winnow::Result<&'a str> {
    let digits = input.bytes().take_while(u8::is_ascii_digit).count();
    if digits > 0 && input[digits..].starts_with("..") {
        return digit1.parse_next(input);
    }
    (
        alt(((digit1, opt(('.', digit0))).void(), ('.', digit1).void())),
        opt((one_of(['e', 'E']), opt(one_of(['+', '-'])), digit1)),
    )
        .take()
        .parse_next(input)
}

fn quoted<'a>(input: &mut &'a str) -> winnow::Result<&'a str> {
    let mut quote = one_of(['\'', '"']).parse_next(input)?;
    let body = take_escaped(
        none_of([quote, '\\', '\r', '\n']),
        '\\',
        none_of(['\r', '\n']),
    )
    .parse_next(input)?;
    quote.parse_next(input)?;
    Ok(body)
}

fn lex(input: &mut &str) -> winnow::Result<Kind> {
    alt((
        take_while(1.., [' ', '\t']).value(Kind::Skip),
        alt(("#[", "#![")).value(Kind::Symbol),
        (alt(("#", "//")), take_till(0.., ['\r', '\n'])).value(Kind::Skip),
        alt(("\r\n", "\n", "\r")).value(Kind::Newline),
        number.value(Kind::Number),
        quoted.value(Kind::Text),
        (
            one_of(|c: char| c == '_' || c.is_alphabetic()),
            take_while(0.., |c: char| c == '_' || c.is_alphanumeric()),
        )
            .value(Kind::Name),
        alt(["..", "->", "=>", "::", ":=", "==", "!=", "<=", ">="]).value(Kind::Symbol),
        any.value(Kind::Symbol),
    ))
    .parse_next(input)
}

/// Consume one lexeme, including whitespace and comments. End consumes no bytes.
pub fn next_kind(input: &mut &str) -> Kind {
    if input.is_empty() {
        Kind::End
    } else {
        lex(input).expect("any matches every remaining character")
    }
}

/// AirR adapter for the seed lexer. Return the kind and the exclusive byte end.
/// An offset outside the text or inside a UTF-8 scalar returns ("Invalid", -1).
pub fn token_at(source: &str, byte: i64) -> (String, i64) {
    let Some(mut tail) = usize::try_from(byte)
        .ok()
        .and_then(|start| source.get(start..))
    else {
        return ("Invalid".into(), -1);
    };
    let kind = next_kind(&mut tail);
    (format!("{kind:?}"), (source.len() - tail.len()) as i64)
}
