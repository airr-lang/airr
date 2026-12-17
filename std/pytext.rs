pub fn capwords(s: &str, sep: &str) -> String {
    fn capital(word: &str) -> String {
        let mut chars = word.chars();
        chars
            .next()
            .map(|first| first.to_uppercase().collect::<String>() + &chars.as_str().to_lowercase())
            .unwrap_or_default()
    }
    if sep.is_empty() {
        s.split_whitespace()
            .map(capital)
            .collect::<Vec<_>>()
            .join(" ")
    } else {
        s.split(sep).map(capital).collect::<Vec<_>>().join(sep)
    }
}
#[cfg(feature = "textwrap")]
pub fn wrap(s: &str, width: i64) -> Result<Vec<String>, String> {
    if width <= 0 {
        return Err("width must be positive".into());
    }
    let mut expanded = String::new();
    let mut col = 0;
    for c in s.chars() {
        if c == '\t' {
            let n = 8 - col % 8;
            expanded.extend(std::iter::repeat_n(' ', n));
            col += n;
        } else {
            expanded.push(if c.is_ascii_whitespace() { ' ' } else { c });
            col = if matches!(c, '\n' | '\r') { 0 } else { col + 1 };
        }
    }
    Ok(textwrap::wrap(expanded.trim(), width as usize)
        .into_iter()
        .map(|x| x.into_owned())
        .filter(|x| !x.is_empty())
        .collect())
}
pub fn shorten(s: &str, width: i64, placeholder: &str) -> Result<String, String> {
    let width = usize::try_from(width).map_err(|_| "invalid width")?;
    let suffix = placeholder.trim_start();
    if width == 0 || suffix.chars().count() > width {
        return Err("placeholder does not fit width".into());
    }
    let text = s.split_whitespace().collect::<Vec<_>>().join(" ");
    if text.chars().count() <= width {
        return Ok(text);
    }
    let mut out = String::new();
    let mut n = placeholder.chars().count();
    for word in text.split_whitespace() {
        n += word.chars().count() + usize::from(!out.is_empty());
        if n > width {
            break;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(word);
    }
    Ok(if out.is_empty() {
        suffix.to_owned()
    } else {
        out + placeholder
    })
}
pub fn dedent(s: &str) -> String {
    let mut prefix = None;
    for line in s.lines() {
        let body = line.trim_start_matches([' ', '\t']);
        if body.is_empty() {
            continue;
        }
        let indent = &line[..line.len() - body.len()];
        prefix = Some(prefix.map_or(indent, |p: &str| {
            &indent[..p
                .bytes()
                .zip(indent.bytes())
                .take_while(|(a, b)| a == b)
                .count()]
        }));
    }
    s.split_inclusive('\n')
        .map(|line| {
            if line.trim_matches([' ', '\t', '\n']).is_empty() {
                if line.ends_with('\n') { "\n" } else { "" }
            } else {
                line.strip_prefix(prefix.unwrap_or("")).unwrap_or(line)
            }
        })
        .collect()
}
pub fn indent(s: &str, prefix: &str) -> String {
    let mut result = String::new();
    for line in s.split_inclusive('\n') {
        if !line.trim().is_empty() {
            result.push_str(prefix);
        }
        result.push_str(line);
    }
    result
}

#[cfg(feature = "unicode")]
mod unicode {
    use icu_properties::{
        CodePointMapData, PropertyNamesShort,
        props::{EastAsianWidth, GeneralCategory},
    };
    use unicode_normalization::{
        UNICODE_VERSION, UnicodeNormalization, char::canonical_combining_class,
    };
    pub fn version() -> String {
        let (a, b, c) = UNICODE_VERSION;
        format!("{a}.{b}.{c}")
    }
    pub fn normalize(form: &str, s: &str) -> Result<String, String> {
        Ok(match form {
            "NFC" => s.nfc().collect(),
            "NFD" => s.nfd().collect(),
            "NFKC" => s.nfkc().collect(),
            "NFKD" => s.nfkd().collect(),
            _ => return Err("unknown normalization form".into()),
        })
    }
    fn scalar(s: &str) -> Result<char, String> {
        let mut chars = s.chars();
        match (chars.next(), chars.next()) {
            (Some(c), None) => Ok(c),
            _ => Err("expected one Unicode character".into()),
        }
    }
    pub fn category(s: &str) -> Result<String, String> {
        let value = CodePointMapData::<GeneralCategory>::new().get(scalar(s)?);
        Ok(PropertyNamesShort::<GeneralCategory>::new()
            .get(value)
            .unwrap_or("Cn")
            .to_owned())
    }
    pub fn east_asian_width(s: &str) -> Result<String, String> {
        let value = CodePointMapData::<EastAsianWidth>::new().get(scalar(s)?);
        Ok(PropertyNamesShort::<EastAsianWidth>::new()
            .get(value)
            .unwrap_or("N")
            .to_owned())
    }
    pub fn combining(s: &str) -> Result<i64, String> {
        Ok(canonical_combining_class(scalar(s)?) as i64)
    }
}
#[cfg(feature = "unicode")]
pub use unicode::*;

#[cfg(feature = "similar")]
pub fn unified_diff(
    a: &[String],
    b: &[String],
    fromfile: &str,
    tofile: &str,
    n: i64,
) -> Result<Vec<String>, String> {
    let n = usize::try_from(n).map_err(|_| "negative context")?;
    let join = |lines: &[String]| {
        let mut s = String::new();
        for line in lines {
            s += line;
            if !line.ends_with('\n') {
                s.push('\n');
            }
        }
        s
    };
    let (a, b) = (join(a), join(b));
    let diff = similar::TextDiff::from_lines(&a, &b);
    let text = diff
        .unified_diff()
        .context_radius(n.min(a.len().max(b.len())))
        .header(fromfile, tofile)
        .to_string();
    Ok(text.split_inclusive('\n').map(str::to_owned).collect())
}
#[cfg(feature = "similar")]
pub fn get_close_matches(
    word: &str,
    choices: &[String],
    n: i64,
    cutoff: f64,
) -> Result<Vec<String>, String> {
    if n <= 0 || !(0.0..=1.0).contains(&cutoff) {
        return Err("expected n > 0 and cutoff in 0..1".into());
    }
    let mut rows: Vec<_> = choices
        .iter()
        .map(|s| (similar::TextDiff::from_chars(word, s).ratio() as f64, s))
        .filter(|r| r.0 >= cutoff)
        .collect();
    rows.sort_by(|a, b| b.0.total_cmp(&a.0).then(b.1.cmp(a.1)));
    Ok(rows
        .into_iter()
        .take(n as usize)
        .map(|p| p.1.clone())
        .collect())
}
pub fn escape(s: &str, quote: bool) -> String {
    let text = s
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;");
    if quote {
        text.replace('"', "&quot;").replace('\'', "&#x27;")
    } else {
        text
    }
}
#[cfg(feature = "entities")]
pub fn unescape(mut s: &str) -> String {
    use std::{collections::HashMap, sync::LazyLock};
    static MAP: LazyLock<HashMap<&str, &str>> = LazyLock::new(|| {
        entities::ENTITIES
            .iter()
            .map(|item| (item.entity, item.characters))
            .collect()
    });
    let mut out = String::new();
    while let Some(i) = s.find('&') {
        out += &s[..i];
        s = &s[i..];
        if let Some(number) = s.strip_prefix("&#") {
            let (digits, radix) = if number.starts_with(['x', 'X']) {
                (&number[1..], 16)
            } else {
                (number, 10)
            };
            let n = digits
                .bytes()
                .take_while(|b| {
                    if radix == 16 {
                        b.is_ascii_hexdigit()
                    } else {
                        b.is_ascii_digit()
                    }
                })
                .count();
            if n > 0 {
                let code = u32::from_str_radix(&digits[..n], radix).unwrap_or(u32::MAX);
                match code {
                    0 => out.push('\u{fffd}'),
                    128..=159 => out.push(
                        "€\u{81}‚ƒ„…†‡ˆ‰Š‹Œ\u{8d}Ž\u{8f}\u{90}‘’“”•–—˜™š›œ\u{9d}žŸ"
                            .chars()
                            .nth(code as usize - 128)
                            .unwrap(),
                    ),
                    1..=8 | 11 | 14..=31 | 127 | 0xfdd0..=0xfdef => {}
                    v if v <= 0x10ffff && v & 0xffff >= 0xfffe => {}
                    _ => out.push(char::from_u32(code).unwrap_or('\u{fffd}')),
                }
                s = &digits[n..];
                s = s.strip_prefix(';').unwrap_or(s);
                continue;
            }
        }
        let mut end = 1 + s[1..]
            .bytes()
            .take(32)
            .take_while(u8::is_ascii_alphanumeric)
            .count();
        if s[end..].starts_with(';') {
            end += 1;
        }
        while end > 1 && !MAP.contains_key(&s[..end]) {
            end -= 1;
        }
        out += MAP.get(&s[..end]).copied().unwrap_or("&");
        s = &s[end..];
    }
    out += s;
    out
}
