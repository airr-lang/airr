pub(crate) use airr_lexer::Kind;
use airr_native::diagnostic::Position;

#[derive(Clone, Debug)]
pub(crate) struct TokenSpan {
    pub kind: Kind,
    pub range: std::ops::Range<usize>,
    pub pos: Position,
}

/// Rust tokens let us skip comments, lifetimes and raw string literals without
/// interpreting the contents of the block. rustc checks the actual program.
fn rust_block(input: &str) -> Option<usize> {
    let mut depth = 0;
    let mut bytes = 0;
    for token in rustc_lexer::tokenize(input, rustc_lexer::FrontmatterAllowed::No) {
        bytes += token.len as usize;
        match token.kind {
            rustc_lexer::TokenKind::OpenBrace => depth += 1,
            rustc_lexer::TokenKind::CloseBrace => {
                depth -= 1;
                if depth == 0 {
                    return Some(bytes);
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn spans(source: &str, first_line: usize) -> impl Iterator<Item = TokenSpan> + '_ {
    scan(source, first_line).filter(|span| span.kind != Kind::Skip)
}

/// The formatter keeps comments but replaces whitespace between tokens.
#[cfg(feature = "compiler")]
pub(crate) fn format_spans(source: &str) -> impl Iterator<Item = TokenSpan> + '_ {
    scan(source, 1).filter(|span| {
        span.kind != Kind::Skip || !source[span.range.clone()].starts_with([' ', '\t'])
    })
}

fn scan(source: &str, first_line: usize) -> impl Iterator<Item = TokenSpan> + '_ {
    let mut remaining = Some(source);
    let mut after_unsafe = false;
    let mut foreign: Option<fn(&str) -> Option<usize>> = None;
    let mut pos = Position {
        line: first_line,
        column: 1,
    };
    std::iter::from_fn(move || {
        let input = remaining.as_mut()?;
        let start = source.len() - input.len();
        if input.is_empty() {
            remaining = None;
            return Some(TokenSpan {
                kind: Kind::End,
                range: start..start,
                pos,
            });
        }
        let before = *input;
        let block = foreign.is_some() && before.starts_with('{');
        let kind = if block {
            let end = foreign.take().unwrap()(before).unwrap_or(before.len());
            *input = &before[end..];
            Kind::Symbol
        } else {
            airr_lexer::next_kind(input)
        };
        let text = &before[..before.len() - input.len()];
        let span = TokenSpan {
            kind,
            range: start..start + text.len(),
            pos,
        };
        if block {
            let mut chars = text.chars().peekable();
            while let Some(c) = chars.next() {
                if c == '\n' || c == '\r' {
                    if c == '\r' && chars.peek() == Some(&'\n') {
                        chars.next();
                    }
                    pos.line += 1;
                    pos.column = 1;
                } else {
                    pos.column += 1;
                }
            }
        } else if kind == Kind::Newline {
            pos.line += 1;
            pos.column = 1;
        } else {
            pos.column += text.chars().count();
        }
        if !matches!(kind, Kind::Skip | Kind::Newline) {
            if after_unsafe && text == "rust" {
                foreign = Some(rust_block);
            }
            #[cfg(feature = "ts")]
            if after_unsafe && text == "ts" {
                foreign = Some(airr_native::ts::expression_block_len);
            }
            after_unsafe = text == "unsafe";
        }
        Some(span)
    })
}
