//! Reuse the parser's source spans. Only the whitespace between tokens is
//! editable. In particular a newline can terminate an AirR statement.
mod cli;
pub(crate) use cli::command;

use std::ops::Range;
use unicode_width::UnicodeWidthStr;

use crate::{
    cfg::Cfg,
    diagnostic::{Diagnostic, Position},
    parser::{self, Kind},
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Plain,
    Prefix,
    Postfix,
    TypeOpen,
    TypeClose,
    PipeOpen,
    PipeClose,
    Import,
    Capture,
    Block,
    Fields,
}

#[derive(Clone, Copy)]
struct Word<'a> {
    start: usize,
    text: &'a str,
    kind: Kind,
    lines: u8,
    joint: bool,
    role: Role,
}

impl Word<'_> {
    fn operand(self) -> bool {
        match self.kind {
            Kind::Name => !matches!(
                self.text,
                "if" | "while"
                    | "for"
                    | "in"
                    | "let"
                    | "return"
                    | "raise"
                    | "match"
                    | "mut"
                    | "requires"
                    | "ensures"
                    | "invariant"
                    | "decreases"
                    | "implies"
            ),
            Kind::Number | Kind::Text => true,
            _ => {
                matches!(self.text, ")" | "]" | "}" | "?")
                    || matches!(self.role, Role::TypeClose | Role::Postfix)
            }
        }
    }

    fn comment(self) -> bool {
        self.kind == Kind::Skip
    }
}

fn words(source: &str) -> Result<Vec<Word<'_>>, Diagnostic> {
    let spans: Vec<_> = parser::format_spans(source).collect();
    // Syntax only. No imports, plugin loading, type checking or proof search.
    parser::parse_tokens(
        source,
        spans.iter().filter(|s| s.kind != Kind::Skip).cloned(),
        1,
        &Cfg::default(),
        false,
    )
    .map_err(|e| e.diagnostic)?;

    let mut result = Vec::<Word>::new();
    let mut end = 0;
    let mut lines = 0u8;
    let mut spans = spans.into_iter().peekable();
    while let Some(span) = spans.next() {
        if span.range.start < end || span.kind == Kind::End {
            continue;
        }
        if span.kind == Kind::Newline {
            lines = (lines + 1).min(2);
            continue;
        }
        let start = span.range.start;
        let joint = end == start;
        end = span.range.end;
        let mut role = Role::Plain;
        // Disabled items can contain a plugin's own syntax. Its brace
        // contents need not even be AirR expressions.
        if &source[span.range] == "!"
            && result.last().is_some_and(|p| p.kind == Kind::Name)
            && spans
                .peek()
                .is_some_and(|s| &source[s.range.clone()] == "{")
        {
            let mut depth = 0;
            for token in spans.by_ref() {
                end = token.range.end;
                match &source[token.range] {
                    "{" => depth += 1,
                    "}" => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
            role = Role::Postfix;
        }
        // The grammar reads these operators as multiple adjacent symbols.
        if span.kind == Kind::Symbol
            && let Some(op) = ["&&", "||", "|>", "<<", "<->", "%*%", "..="]
                .iter()
                .find(|op| source[start..].starts_with(**op))
        {
            end = start + op.len();
        }
        result.push(Word {
            start,
            text: source[start..end].trim_end_matches([' ', '\t']),
            kind: span.kind,
            lines,
            joint,
            role,
        });
        lines = 0;
    }
    Ok(result)
}

// Pair only plausible type argument lists. In expressions the same angle
// brackets can be comparisons, a shift, or parts of a pipeline.
fn types(words: &mut [Word<'_>]) {
    let mut angles = Vec::new();
    for i in 1..words.len() {
        let w = words[i];
        let prev = words[i - 1];
        if w.lines > 0 || matches!(w.text, "{" | "}" | ";" | ":=" | "&&" | "||" | "=>") {
            angles.clear();
        }
        if w.text == "<"
            && (prev.text == "::"
                || prev.text == "impl"
                || prev.kind == Kind::Name
                    && (prev.text.starts_with(char::is_uppercase)
                        || i >= 2
                            && matches!(
                                words[i - 2].text,
                                "fn" | "struct" | "trait" | "enum" | "type" | ":" | "->"
                            )))
        {
            angles.push(i);
        } else if w.text == ">"
            && let Some(open) = angles.pop()
        {
            // In e.g. c(A < x, B > y), y starts the comparison's RHS.
            if words[open - 1].text != "impl"
                && words.get(i + 1).is_some_and(|next| {
                    next.lines == 0
                        && matches!(next.kind, Kind::Name | Kind::Number | Kind::Text)
                        && !matches!(
                            next.text,
                            "for" | "where" | "requires" | "ensures" | "by" | "as"
                        )
                })
            {
                continue;
            }
            words[open].role = Role::TypeOpen;
            words[i].role = Role::TypeClose;
        }
    }
}

// Only break between arguments, never inside an expression. An opening
// delimiter owns its commas, so nested calls and type arguments stay intact.
struct Group {
    open: usize,
    commas: Vec<usize>,
}

fn layout(words: &mut [Word<'_>], indent: &str) {
    types(words);
    let mut groups = Vec::<Group>::new();
    let mut column = 0;
    let mut declaration = Role::Plain;
    let mut last_break = 0;
    let mut in_parameters = false;
    for i in 0..words.len() {
        let w = words[i];
        let prev = i.checked_sub(1).map(|j| words[j]);
        let operand = prev.is_some_and(Word::operand) && w.lines == 0;
        if w.lines > 0 {
            last_break = i;
            column = groups.len() * indent.len();
            if !matches!(w.text, "{" | "->" | "raises" | "by" | ")")
                && groups.last().is_none_or(|g| words[g.open].text == "{")
            {
                declaration = Role::Plain;
            }
        }
        column += w.text.width() + usize::from(w.lines == 0 && prev.is_some_and(|p| space(p, w)));
        match w.text {
            "fn" | "struct" | "enum" | "impl" | "trait" | "mod"
                if words
                    .get(i + 1)
                    .is_some_and(|n| n.kind == Kind::Name || n.text == "<") =>
            {
                declaration = if matches!(w.text, "struct" | "enum") {
                    Role::Fields
                } else {
                    Role::Block
                };
            }
            "+" | "-" if !operand => words[i].role = Role::Prefix,
            "!" => words[i].role = if operand { Role::Postfix } else { Role::Prefix },
            "|" if in_parameters => {
                words[i].role = Role::PipeClose;
                in_parameters = false;
            }
            "|" if !operand
                || prev.is_some_and(|p| {
                    p.role == Role::Capture || matches!(p.text, "move" | "forall" | "exists")
                }) =>
            {
                words[i].role = Role::PipeOpen;
                in_parameters = true;
            }
            "<" if w.role == Role::TypeOpen => groups.push(Group {
                open: i,
                commas: Vec::new(),
            }),
            ">" if w.role == Role::TypeClose => {
                groups.pop();
            }
            "{" | "(" | "[" | "#[" | "#![" => {
                groups.push(Group {
                    open: i,
                    commas: Vec::new(),
                });
                if w.text == "{" {
                    if prev.is_some_and(|p| matches!(p.text, "::" | ".")) {
                        words[i].role = Role::Import;
                    } else {
                        words[i].role = declaration;
                        if declaration != Role::Plain {
                            break_before(words, i + 1);
                        }
                    }
                    declaration = Role::Plain;
                }
            }
            ")" | "]" | "}" => {
                let Some(Group { open, commas }) = groups.pop() else {
                    continue;
                };
                match words[open].text {
                    "(" if column > 100
                        && last_break <= open
                        && !commas.is_empty()
                        && open > 0
                        && words[open - 1].kind == Kind::Name
                        && !matches!(words[open - 1].text, "rust" | "library")
                        && groups.last().is_none_or(|g| words[g.open].text == "{") =>
                    {
                        break_before(words, open + 1);
                        for comma in commas {
                            break_before(words, comma + 1);
                        }
                        words[i].lines = 1;
                        last_break = i;
                        column = groups.len() * indent.len() + 1;
                    }
                    "{" if words[open].role == Role::Import => words[i].role = Role::Import,
                    "{" if i > open + 1
                        && (last_break > open
                            || matches!(words[open].role, Role::Block | Role::Fields)) =>
                    {
                        break_before(words, open + 1);
                        words[i].lines = 1;
                        last_break = i;
                    }
                    "[" if words[open + 1].text == "mut" => words[i].role = Role::Capture,
                    "#[" | "#![" => break_before(words, i + 1),
                    _ => {}
                }
            }
            "," if !in_parameters => {
                if let Some(group) = groups.last_mut() {
                    if words[group.open].role == Role::Fields {
                        break_before(words, i + 1);
                    } else if words[group.open].text == "(" {
                        group.commas.push(i);
                    }
                }
            }
            ";" => {
                declaration = Role::Plain;
                if groups.last().is_none_or(|g| words[g.open].text == "{") {
                    break_before(words, i + 1);
                }
            }
            _ => {}
        }
    }
}

fn break_before(words: &mut [Word<'_>], i: usize) {
    if let Some(next) = words.get_mut(i)
        && !next.comment()
        && next.text != "}"
    {
        next.lines = next.lines.max(1);
    }
}

fn space(a: Word<'_>, b: Word<'_>) -> bool {
    if matches!(
        b.text,
        ")" | "]" | "," | ";" | ":" | "::" | "$" | "?" | ".." | "..="
    ) || matches!(
        a.text,
        "(" | "[" | "#[" | "#![" | "::" | "$" | "." | ".." | "..="
    ) || matches!(a.role, Role::Prefix | Role::PipeOpen | Role::TypeOpen)
        || matches!(
            b.role,
            Role::Postfix | Role::PipeClose | Role::TypeOpen | Role::TypeClose
        )
        || a.text == "{" && (b.text == "}" || a.role == Role::Import)
        || b.text == "}" && b.role == Role::Import
    {
        return false;
    }
    if b.joint
        && (a.kind == Kind::Number && b.kind == Kind::Name
            || a.kind == Kind::Name && b.kind == Kind::Text
            || a.text == ">" && b.text == ">")
    {
        return false;
    }
    // Joining an integer to a dot would turn it into a float.
    if a.kind == Kind::Number && b.text == "." && !b.joint {
        return true;
    }
    if matches!(b.text, "(" | "[" | ".") || b.kind == Kind::Number && b.text.starts_with('.') {
        return !a.operand();
    }
    true
}

fn clause(text: &str) -> bool {
    matches!(
        text,
        "->" | "raises" | "requires" | "ensures" | "invariant" | "decreases" | "resources"
    )
}

fn render(words: &[Word<'_>], indent: &str, newline: &str) -> String {
    let mut output = String::new();
    // Several groups can open on one line, e.g. map(|n| { ... }). The
    // closing brace aligns with that line, regardless of the call depth.
    let mut parents = Vec::new();
    let mut level = 0;
    for (i, &word) in words.iter().enumerate() {
        let closing = matches!(word.text, ")" | "]" | "}");
        let parent = if closing { parents.pop() } else { None };
        if i > 0 {
            let prev = words[i - 1];
            if word.lines > 0 {
                for _ in 0..word.lines {
                    output.push_str(newline);
                }
                let continued = clause(word.text)
                    || (word.comment() && words.get(i + 1).is_some_and(|w| clause(w.text)))
                    || matches!(
                        prev.text,
                        "=" | ":=" | "=>" | "+" | "-" | "/" | "&&" | "||" | "|>"
                    )
                    || prev.text == "*" && i >= 2 && !matches!(words[i - 2].text, "::" | ".");
                level = parent.unwrap_or_else(|| {
                    parents.last().map_or(0, |n| n + 1) + usize::from(continued)
                });
                for _ in 0..level {
                    output.push_str(indent);
                }
            } else if word.comment() {
                output.push_str("  ");
            } else if space(prev, word) {
                output.push(' ');
            }
        }
        output.push_str(word.text);
        if matches!(word.text, "(" | "[" | "#[" | "#![" | "{") {
            parents.push(level);
        }
    }
    if !words.is_empty() {
        output.push_str(newline);
    }
    output
}

pub(crate) struct Edit {
    pub range: Range<usize>,
    pub text: String,
}

fn line_start(source: &str, at: usize) -> usize {
    source[..at].rfind(['\r', '\n']).map_or(0, |i| i + 1)
}

fn line_end(source: &str, at: usize) -> usize {
    source[at..]
        .find(['\r', '\n'])
        .map_or(source.len(), |i| at + i)
}

// A selection covers complete source lines. Match the first and last tokens
// instead of line numbers, since earlier blocks may have gained lines.
fn selected_lines(
    source: &str,
    input: &[Word<'_>],
    output: &str,
    checked: &[Word<'_>],
    selection: Range<usize>,
) -> Option<Edit> {
    let start = line_start(source, selection.start);
    let end = if !selection.is_empty() && line_start(source, selection.end) == selection.end {
        selection.end
    } else {
        line_end(source, selection.end)
    };
    let first = input.partition_point(|w| w.start < start);
    let after = input.partition_point(|w| w.start < end);
    let finish = |w: Word<'_>| w.start + w.text.len();
    // Never cut through an embedded Rust block.
    if first >= after
        || finish(input[after - 1]) > end
        || first > 0 && finish(input[first - 1]) > start
    {
        return None;
    }
    let range = line_start(source, input[first].start)..line_end(source, finish(input[after - 1]));
    let formatted =
        line_start(output, checked[first].start)..line_end(output, finish(checked[after - 1]));
    (source[range.clone()] != output[formatted.clone()]).then(|| Edit {
        range,
        text: output[formatted].to_owned(),
    })
}

pub(crate) fn format_source(
    source: &str,
    indent: &str,
    selection: Option<Range<usize>>,
) -> Result<Option<Edit>, Diagnostic> {
    let mut input = words(source)?;
    layout(&mut input, indent);
    let newline = if source.contains("\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let output = render(&input, indent, newline);
    if output == source {
        return Ok(None);
    }
    let checked = words(&output)?;
    if !input
        .iter()
        .map(|w| (w.kind, w.text))
        .eq(checked.iter().map(|w| (w.kind, w.text)))
    {
        return Err(Diagnostic::new(
            "FormatError",
            Position::START,
            "formatting would change tokens",
        ));
    }
    Ok(match selection {
        Some(range) => selected_lines(source, &input, &output, &checked, range),
        None => Some(Edit {
            range: 0..source.len(),
            text: output,
        }),
    })
}
