//! Render a bounded worker sample. Never infer rich output from printed text.
use crate::{
    diagnostic::Position,
    parser::{BindingKind, Expr, Statement},
};
use airr_lexer::Kind;
use rust_repl::Report;
use std::{collections::BTreeMap, fmt::Write, rc::Rc};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

#[derive(Clone, Copy)]
pub(super) struct Display {
    pub rows: usize,
    pub cols: usize,
    width: usize,
}

impl Default for Display {
    fn default() -> Self {
        Self {
            rows: 5,
            cols: 8,
            width: 112,
        }
    }
}

impl Display {
    pub fn describe(self) -> String {
        format!(
            "rows {}  cols {}  width {}\n",
            self.rows, self.cols, self.width
        )
    }

    pub fn configure(&mut self, input: &str) -> anyhow::Result<()> {
        let mut args = input.split_whitespace();
        let (key, value) = match (args.next(), args.next(), args.next()) {
            (Some("reset"), None, None) => {
                *self = Self::default();
                return Ok(());
            }
            (Some(key), Some(value), None) => (key, value),
            _ => anyhow::bail!("usage: :display [rows N | cols N | width N | reset]"),
        };
        // Bound the sample inside the worker, before serialization.
        let (field, min, max) = match key {
            "rows" => (&mut self.rows, 1, 200),
            "cols" => (&mut self.cols, 1, 64),
            "width" => (&mut self.width, 40, 4096),
            _ => anyhow::bail!("unknown display option {key}, expected rows, cols or width"),
        };
        *field = value
            .parse()
            .ok()
            .filter(|n| (min..=max).contains(n))
            .ok_or_else(|| anyhow::anyhow!("{key} must be an integer in {min}..={max}"))?;
        Ok(())
    }
}

pub(super) struct Schema {
    pub shape: String,
    pub names: Vec<String>,
    hint: String,
}

type Column = (String, String, Vec<Option<String>>);
type Sample = (String, usize, usize, Vec<Column>);

// Only ask for a scope comparison on a single operation on a live frame.
// The checker still has to prove what changed, including moves and loans.
pub(super) fn query_candidate(stmts: &[Statement<'_>], is_frame: impl Fn(&str) -> bool) -> bool {
    let [s] = stmts else { return false };
    if !s.destination.is_empty()
        || s.pattern.is_some()
        || s.reference
        || s.annotation.is_some()
        || (s.binding.is_some() && s.binding_kind == BindingKind::Update)
    {
        return false;
    }
    let mut reads_frame = false;
    for (node, _) in &s.expression {
        match node {
            Expr::Name(name) => reads_frame |= is_frame(name),
            Expr::Call {
                name, dotted: true, ..
            } => {
                reads_frame |= name
                    .split_once("::")
                    .is_some_and(|(root, _)| is_frame(root));
            }
            Expr::Move(_)
            | Expr::Return
            | Expr::Raise
            | Expr::RustBlock { .. }
            | Expr::Try { .. }
            | Expr::If { .. }
            | Expr::While { .. }
            | Expr::For { .. }
            | Expr::Match(_) => return false,
            _ => {}
        }
    }
    reads_frame
}



pub(super) fn receive(
    report: &mut Report,
    tables: &mut BTreeMap<String, Rc<Schema>>,
    single_table: Option<&str>,
    display: Display,
) {
    for entry in std::mem::take(&mut report.metadata).lines() {
        let Ok((binding, height, width, columns)) = serde_json::from_str::<Sample>(entry) else {
            continue;
        };
        let rows = if height == 1 { "row" } else { "rows" };
        let cols = if width == 1 { "column" } else { "columns" };
        let shape = format!("{height} {rows} × {width} {cols}");
        if binding.is_empty() {
            if columns.len() != width.min(display.cols)
                || columns
                    .iter()
                    .any(|c| c.2.len() != height.min(display.rows))
            {
                continue;
            }
            let (text, html) = render(shape, height, width, columns, display.width);
            report.output.push_str(&text);
            report.output.push('\n');
            report.result = Some(text);
            report.html = Some(html);
        } else {
            let mut hint = columns
                .iter()
                .take(12)
                .map(|(name, ..)| short(name, 24))
                .collect::<Vec<_>>()
                .join(", ");
            if width > 12 {
                hint.push_str(", …");
            }
            if width == 0 {
                hint.push_str("(empty)");
            }
            let names = columns
                .into_iter()
                .map(|(name, ..)| name)
                .filter(|name| {
                    // A 129th character marks a potentially truncated name.
                    let mut rest = name.as_str();
                    name.chars().count() <= 128
                        && !rest.is_empty()
                        && airr_lexer::next_kind(&mut rest) == Kind::Name
                        && rest.is_empty()
                })
                .collect();
            let name = single_table.map(str::to_owned).unwrap_or(binding);
            tables.insert(name, Rc::new(Schema { shape, names, hint }));
        }
    }
}

// The propagation site identifies the failing call across different backends.
// Only report the input schema for a known, direct receiver.
pub(super) fn annotate(
    error: &mut String,
    statements: &[Statement<'_>],
    tables: &BTreeMap<String, Rc<Schema>>,
    prefix: impl Fn(Position) -> String,
) {
    if tables.is_empty() {
        return;
    }
    for statement in statements {
        let nodes = &statement.expression;
        for (i, (node, pos)) in nodes.iter().enumerate() {
            if !matches!(node, Expr::Propagate)
                || !error
                    .trim_start_matches("Error: ")
                    .starts_with(&prefix(*pos))
            {
                continue;
            }
            let (receiver, operation) = match &nodes[..i] {
                [
                    ..,
                    (
                        Expr::Call {
                            name, dotted: true, ..
                        },
                        _,
                    ),
                ] => {
                    let Some(pair) = name.split_once("::") else {
                        continue;
                    };
                    pair
                }
                [.., (Expr::Call { name, .. }, at)] => {
                    let Some(start) = nodes[..i]
                        .iter()
                        .rposition(|(e, p)| p == at && matches!(e, Expr::Callee { .. }))
                    else {
                        continue;
                    };
                    let [(Expr::Name(input), _), (Expr::ArgumentValue(1), _), ..] =
                        &nodes[start + 1..i]
                    else {
                        continue;
                    };
                    (input.as_str(), name.as_ref())
                }
                [
                    (Expr::Name(input), _),
                    (Expr::QuerySource(1), _),
                    ..,
                    (Expr::Method { name: "finish", .. }, _),
                ] => (input.as_str(), "[]"),
                [
                    (Expr::Name(input), _),
                    _,
                    (Expr::QueryWrite(op), _),
                    ..,
                    (Expr::Method { .. }, _),
                ] => (input.as_str(), *op),
                _ => continue,
            };
            if let Some(schema) = tables.get(receiver) {
                write!(
                    error,
                    "\n  {operation} on {receiver} (columns at cell start: {})",
                    schema.hint
                )
                .unwrap();
            }
            return;
        }
    }
}

fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&#39;")
}

fn short(text: &str, limit: usize) -> String {
    let mut out = String::new();
    for c in text.chars() {
        if c.is_control() {
            out.extend(c.escape_default());
        } else {
            out.push(c);
        }
    }
    if out.width() <= limit && out.chars().count() <= 80 {
        return out;
    }
    let mut left = limit.saturating_sub(1);
    let mut prefix: String = out
        .chars()
        .take(79)
        .take_while(|c| {
            let Some(n) = left.checked_sub(c.width().unwrap_or(0)) else {
                return false;
            };
            left = n;
            true
        })
        .collect();
    prefix.push('…');
    prefix
}

fn render(
    shape: String,
    height: usize,
    width: usize,
    columns: Vec<Column>,
    text_width: usize,
) -> (String, String) {
    let shown = columns.first().map_or(0, |c| c.2.len());
    let caption = |cols: usize| {
        if height > shown || width > cols {
            format!("{shape} (showing {shown} × {cols})")
        } else {
            shape.clone()
        }
    };
    let row_gap = (height > shown).then_some(2 + shown.div_ceil(2));
    let n = columns.len();
    let mut html = format!("<table><caption>{}</caption><thead>", caption(n));
    for line in 0..shown + 2 {
        if line == 2 {
            html.push_str("</thead><tbody>");
        }
        html.push_str("<tr>");
        let tag = if line < 2 { "th" } else { "td" };
        for (at, (name, dtype, values)) in columns.iter().enumerate() {
            let raw = match line {
                0 => name.as_str(),
                1 => dtype.as_str(),
                _ => values[line - 2].as_deref().unwrap_or("NA"),
            };
            let value = short(raw, 80);
            write!(html, "<{tag}>{}</{tag}>", escape(&value)).unwrap();
            if width > n && at + 1 == n.div_ceil(2) {
                write!(html, "<{tag}>…</{tag}>").unwrap();
            }
        }
        html.push_str("</tr>");
        if row_gap == Some(line + 1) && shown > 0 {
            let span = n + usize::from(width > n);
            write!(html, "<tr><td colspan=\"{span}\">…</td></tr>").unwrap();
        }
    }
    html.push_str(if shown == 0 {
        "</thead></table>"
    } else {
        "</tbody></table>"
    });
    // Narrow terminals may need to show fewer columns than the HTML table.
    // Leave room for quotes, separators and a gap between the two ends.
    let count = n.min((text_width - 3) / 7);
    let gap = width > count;
    let limit = ((text_width - 3 * usize::from(gap)) / count.max(1) - 2).min(40);
    let mut lines = vec![String::new(); shown + 2];
    let indices = (0..count.div_ceil(2)).chain(n - count / 2..n);
    for (at, i) in indices.enumerate() {
        let (name, dtype, values) = &columns[i];
        let mut cells = vec![short(name, limit), short(dtype, limit)];
        for value in values {
            cells.push(match value {
                None => "NA".into(),
                Some(s) if dtype == "String" => format!("\"{}\"", short(s, limit - 2)),
                Some(s) => short(s, limit),
            });
        }
        let size = cells.iter().map(|s| s.width()).max().unwrap_or(0);
        for (line, value) in lines.iter_mut().zip(cells) {
            line.push_str(&value);
            line.extend(std::iter::repeat_n(' ', size - value.width() + 2));
            if gap && at + 1 == count.div_ceil(2) {
                line.push_str("…  ");
            }
        }
    }
    let mut caption = caption(count);
    if caption.width() > text_width {
        caption = caption.replace(" (showing", "\n(showing");
    }
    if !lines[0].is_empty() {
        for (at, line) in lines.into_iter().enumerate() {
            caption.push('\n');
            caption.push_str(line.trim_end());
            if row_gap == Some(at + 1) && shown > 0 {
                caption.push_str("\n…");
            }
        }
    }
    (caption, html)
}
