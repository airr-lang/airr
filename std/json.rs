use serde::Serialize;
use serde_json::{Serializer, Value, ser::PrettyFormatter};
use std::fmt::Write;

// serde_json can round oversized integer tokens to floats. Check the original
// tokens after syntax validation, including those hidden by duplicate keys.
fn decode(text: &str) -> Result<Value, String> {
    let value = serde_json::from_str(text).map_err(|e| e.to_string())?;
    let mut chars = text.char_indices().peekable();
    while let Some((start, ch)) = chars.next() {
        match ch {
            '"' => {
                while let Some((_, c)) = chars.next() {
                    match c {
                        '\\' => {
                            chars.next();
                        }
                        '"' => break,
                        _ => (),
                    }
                }
            }
            '-' | '0'..='9' => {
                while chars
                    .next_if(|(_, c)| matches!(c, '0'..='9' | '.' | 'e' | 'E' | '+' | '-'))
                    .is_some()
                {}
                let end = chars.peek().map_or(text.len(), |&(n, _)| n);
                let token = &text[start..end];
                if !token.contains(['.', 'e', 'E']) && token.parse::<i64>().is_err() {
                    let before = &text[..start];
                    let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                    let col = before.rsplit('\n').next().unwrap_or("").chars().count() + 1;
                    return Err(format!("integer outside i64 at line {line} column {col}"));
                }
            }
            _ => (),
        }
    }
    Ok(value)
}

pub fn parse(text: &str) -> Result<String, String> {
    Ok(decode(text)?.to_string())
}

pub fn lookup(text: &str, key: &str) -> (bool, String) {
    decode(text)
        .ok()
        .and_then(|v| v.get(key).map(|item| (true, item.to_string())))
        .unwrap_or_default()
}

pub fn render(
    text: &str,
    indent: i64,
    sort_keys: bool,
    ensure_ascii: bool,
) -> Result<String, String> {
    if !(-1..=64).contains(&indent) {
        return Err("indent must be -1 (compact) or 0..64".into());
    }
    let mut value = decode(text)?;
    if sort_keys {
        value.sort_all_objects();
    }
    let output = if indent == -1 {
        value.to_string()
    } else {
        let spaces = vec![b' '; indent as usize];
        let mut bytes = Vec::new();
        let fmt = PrettyFormatter::with_indent(&spaces);
        value
            .serialize(&mut Serializer::with_formatter(&mut bytes, fmt))
            .map_err(|e| e.to_string())?;
        String::from_utf8(bytes).map_err(|e| e.to_string())?
    };
    if !ensure_ascii || output.bytes().all(|b| b < 127) {
        return Ok(output);
    }
    let mut escaped = String::with_capacity(output.len());
    for unit in output.encode_utf16() {
        if unit < 127 {
            escaped.push(unit as u8 as char);
        } else {
            write!(escaped, "\\u{unit:04x}").unwrap();
        }
    }
    Ok(escaped)
}

/// Format for inspection. An ellipsis in a truncated container is not JSON.
pub fn pretty(text: &str, width: i64, depth: i64) -> Result<String, String> {
    if width <= 0 || depth <= 0 {
        return Err("width and depth must be positive".into());
    }
    Ok(layout(&decode(text)?, width as usize, depth, 0, 0))
}

fn layout(value: &Value, width: usize, depth: i64, indent: usize, column: usize) -> String {
    let (left, right) = match value {
        Value::Array(values) if !values.is_empty() => ('[', ']'),
        Value::Object(values) if !values.is_empty() => ('{', '}'),
        _ => return value.to_string(),
    };
    if depth == 0 {
        return format!("{left}...{right}");
    }
    let entries: Vec<_> = match value {
        Value::Array(values) => values.iter().map(|v| (String::new(), v)).collect(),
        Value::Object(values) => values
            .iter()
            .map(|(k, v)| (format!("{}: ", Value::String(k.clone())), v))
            .collect(),
        _ => unreachable!(),
    };
    let next = indent + 2;
    let parts: Vec<_> = entries
        .into_iter()
        .map(|(key, v)| {
            let body = layout(v, width, depth - 1, next, next + key.chars().count());
            format!("{key}{body}")
        })
        .collect();
    let inline = parts.join(", ");
    if !inline.contains('\n') && column + inline.chars().count() + 2 <= width {
        return format!("{left}{inline}{right}");
    }
    let space = " ".repeat(indent);
    format!(
        "{left}\n{space}  {}\n{space}{right}",
        parts.join(&format!(",\n{space}  "))
    )
}
