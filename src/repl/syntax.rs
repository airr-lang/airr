//! Lex the editable input only. ANSI styles never enter the submitted source.
use airr_lexer::Kind;
use std::borrow::Cow;

const KEYWORD: &str = "\x1b[1;35m";
const TYPE: &str = "\x1b[36m";
const FUNCTION: &str = "\x1b[1;34m";
const FIELD: &str = "\x1b[1;36m";
const STRING: &str = "\x1b[32m";
const LITERAL: &str = "\x1b[33m";
const OPERATOR: &str = "\x1b[35m";
const COMMENT: &str = "\x1b[2m";
const RESET: &str = "\x1b[0m";

/// Both completion and highlighting need to tolerate partially typed input.
/// The seed lexer returns a lone quote as a symbol until the string is closed.
pub(super) fn next_token<'a>(input: &mut &'a str) -> (Kind, &'a str) {
    let source = *input;
    let kind = airr_lexer::next_kind(input);
    if kind == Kind::Symbol && source.starts_with(['"', '\'']) {
        *input = &source[source.find(['\r', '\n']).unwrap_or(source.len())..];
    }
    (kind, &source[..source.len() - input.len()])
}

pub(super) fn trailing_pipe(input: &str) -> bool {
    if !input.contains("|>") {
        return false;
    }
    let mut remaining = input;
    let mut pipe = false;
    while !remaining.is_empty() {
        let (kind, token) = next_token(&mut remaining);
        if !matches!(kind, Kind::Skip | Kind::Newline) {
            pipe = token == ">" && input[..input.len() - remaining.len()].ends_with("|>");
        }
    }
    pipe
}

fn name_style(word: &str, previous: &str, rest: &str) -> &'static str {
    let next = rest.trim_start();
    match word {
        "s" | "f" if rest.starts_with('"') => STRING,
        "await" => KEYWORD,
        _ if previous == "$" || previous == "." && !next.starts_with(['(', ':']) => FIELD,
        _ if previous == "fn"
            || previous == "."
            || next.starts_with("!(")
            || next.starts_with("![") =>
        {
            FUNCTION
        }
        "true" | "false" | "NULL" | "Inf" | "NaN" | "None" => LITERAL,
        "fn" | "let" | "mut" | "ref" | "move" | "const" | "static" | "pub" | "async" | "if"
        | "else" | "match" | "for" | "in" | "while" | "loop" | "repeat" | "return" | "next"
        | "break" | "continue" | "raise" | "raises" | "try" | "catch" | "trait" | "impl"
        | "type" | "struct" | "enum" | "dyn" | "where" | "self" | "mod" | "module" | "use"
        | "as" | "library" | "crate" | "super" | "rust" | "unsafe" | "extern"
        | "quote" | "splice" => KEYWORD,
        "bool" | "char" | "usize" | "isize" | "i8" | "i16" | "i32" | "i64" | "i128" | "u8"
        | "u16" | "u32" | "u64" | "u128" | "f16" | "f32" | "f64" | "f128" => TYPE,
        _ if word.starts_with(char::is_uppercase)
            || matches!(previous, "struct" | "enum" | "trait" | "type") =>
        {
            TYPE
        }
        _ if next.starts_with('(') || next.starts_with("::<") => FUNCTION,
        _ if next.starts_with(":=") || previous == "let" => FIELD,
        _ => "",
    }
}

pub(super) fn highlight(line: &str, mut manifest: bool) -> Cow<'_, str> {
    let mut rendered = String::new();
    let mut remaining = line;
    let mut previous = "";
    let mut attribute = false;
    let mut plain = 0;
    while !remaining.is_empty() {
        let start = line.len() - remaining.len();
        let (kind, token) = next_token(&mut remaining);
        let style = match kind {
            Kind::Skip if token.starts_with(['#', '/']) => COMMENT,
            Kind::Skip => continue,
            Kind::Text => STRING,
            Kind::Symbol if token.starts_with(['"', '\'']) => STRING,
            Kind::Number => LITERAL,
            Kind::Symbol if token == "-" && remaining.starts_with("--") && previous.is_empty() => {
                manifest = !manifest;
                OPERATOR
            }
            Kind::Name if manifest => TYPE,
            Kind::Name if attribute => LITERAL,
            Kind::Name if previous == ":" && line.trim_start().starts_with(':') => FUNCTION,
            Kind::Name => name_style(token, previous, remaining),
            Kind::Symbol if matches!(token, "#[" | "#![") => {
                attribute = true;
                LITERAL
            }
            Kind::Symbol if attribute && token == "]" => {
                attribute = false;
                LITERAL
            }
            Kind::Symbol if !matches!(token, "(" | ")" | "[" | "]" | "{" | "}" | "," | ";") => {
                OPERATOR
            }
            _ => "",
        };
        if !style.is_empty() {
            rendered.push_str(&line[plain..start]);
            rendered.push_str(style);
            rendered.push_str(token);
            rendered.push_str(RESET);
            plain = line.len() - remaining.len();
        }
        previous = if kind == Kind::Newline { "" } else { token };
    }
    if plain == 0 {
        return Cow::Borrowed(line);
    }
    rendered.push_str(&line[plain..]);
    Cow::Owned(rendered)
}
