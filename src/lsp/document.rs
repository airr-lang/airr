use crate::analysis::{Document, Index, Symbol};
use serde_json::{Value, json};
use std::ops::Range;

pub(super) const CLASSES: &[&str] = &[
    "variable",
    "parameter",
    "function",
    "method",
    "property",
    "struct",
    "enum",
    "interface",
    "namespace",
    "constant",
];

impl Document {
    pub fn position(&self, byte: usize) -> Value {
        let (line, character) = self.coordinate(byte);
        json!({ "line":line,"character":character })
    }

    pub fn range(&self, span: &Range<usize>) -> Value {
        json!({"start":self.position(span.start), "end":self.position(span.end)})
    }

    pub fn offset(&self, pos: &Value) -> Option<usize> {
        let line = pos["line"].as_u64()? as usize;

        let character = pos["character"].as_u64()? as usize;
        self.byte_at(line, character)
    }

    pub(super) fn formatting(
        &self,
        options: &Value,
        selection: Option<Range<usize>>,
    ) -> super::Response {
        let indent = if options["insertSpaces"] == false {
            "\t".to_owned()
        } else {
            let width = options["tabSize"].as_u64().unwrap_or(4);
            if !(1..=32).contains(&width) {
                return Err((super::INVALID, "Expected tabSize between 1 and 32".into()));
            }
            " ".repeat(width as usize)
        };
        // Incomplete buffers are common on save. Leave the buffer alone.
        Ok(
            match crate::formatter::format_source(&self.text, &indent, selection) {
                Ok(Some(edit)) => json!([{"range":self.range(&edit.range), "newText":edit.text}]),
                _ => json!([]),
            },
        )
    }

    pub fn kind(s: &Symbol) -> u8 {
        match s.kind {
            "module" => 2,
            "method" => 6,
            "enum" => 10,
            "interface" => 11,
            "constant" => 14,
            "struct" => 23,
            _ => 12,
        }
    }

    pub fn symbol(&self, index: &Index, s: &Symbol) -> Value {
        let name = &index.tokens[s.name].range;
        let kind = Self::kind(s);
        json!({"kind":kind,"name":self.text[name.clone()], "range":self.range(&s.span), "selectionRange":self.range(name),
            "children":s.children.iter().map(|child| self.symbol(index, child)).collect::<Vec<_>>()})
    }

    pub fn semantic_tokens(&self, index: &Index) -> Value {
        let mut data = Vec::new();
        let mut previous = (0, 0);
        for (i, t) in index.tokens.iter().enumerate() {
            let Some(&class) = index.classes.get(&i) else {
                continue;
            };
            let class = if class == "module" {
                "namespace"
            } else {
                class
            };
            let Some(kind) = CLASSES.iter().position(|&s| s == class) else {
                continue;
            };
            let (line, col) = self.coordinate(t.range.start);
            let len = self.text[t.range.clone()].encode_utf16().count();
            let delta = if previous.0 == line {
                col - previous.1
            } else {
                col
            };
            data.extend([line - previous.0, delta, len, kind, 0]);
            previous = (line, col);
        }
        json!({"data":data})
    }
}
