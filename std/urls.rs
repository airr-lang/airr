//! Parse and quote local strings. No requests are issued.
pub type Components = (String, String, String, String, String);
pub fn split(input: &str, scheme: &str, allow_fragments: bool) -> Result<Components, String> {
    let s = input
        .trim_start_matches(|c: char| c <= ' ')
        .replace(['\t', '\r', '\n'], "");
    let (scheme, rest) = match s.split_once(':') {
        Some((head, tail))
            if head.starts_with(|c: char| c.is_ascii_alphabetic())
                && head
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"+.-".contains(&c)) =>
        {
            (head, tail)
        }
        _ => (scheme, s.as_str()),
    };
    let (rest, fragment) = if allow_fragments {
        rest.split_once('#').unwrap_or((rest, ""))
    } else {
        (rest, "")
    };
    let (rest, query) = rest.split_once('?').unwrap_or((rest, ""));
    let (authority, path) = if let Some(part) = rest.strip_prefix("//") {
        part.split_at(part.find('/').unwrap_or(part.len()))
    } else {
        ("", rest)
    };
    if authority.contains(['[', ']']) {
        let host = authority.rsplit('@').next().unwrap_or_default();
        let (addr, tail) = host
            .strip_prefix('[')
            .and_then(|x| x.split_once(']'))
            .ok_or("invalid IPv6 URL")?;
        if (!tail.is_empty() && !tail.starts_with(':'))
            || tail.contains(['[', ']'])
            || addr
                .split('%')
                .next()
                .unwrap_or_default()
                .parse::<std::net::Ipv6Addr>()
                .is_err()
        {
            return Err("invalid IPv6 URL".into());
        }
    }
    Ok((
        scheme.to_ascii_lowercase(),
        authority.into(),
        path.into(),
        query.into(),
        fragment.into(),
    ))
}
pub fn unsplit(scheme: &str, netloc: &str, path: &str, query: &str, fragment: &str) -> String {
    let mut out = String::new();
    if !scheme.is_empty() {
        out += scheme;
        out.push(':');
    }
    if !netloc.is_empty()
        || path.starts_with("//")
        || matches!(scheme, "http" | "https" | "ftp" | "file" | "ws" | "wss")
    {
        out += "//";
        out += netloc;
        if !path.is_empty() && !path.starts_with('/') {
            out.push('/');
        }
    }
    out += path;
    if !query.is_empty() {
        out.push('?');
        out += query;
    }
    if !fragment.is_empty() {
        out.push('#');
        out += fragment;
    }
    out
}
pub fn urljoin(base: &str, url: &str) -> Result<String, String> {
    if base.is_empty() || !split(url, "", true)?.0.is_empty() {
        return Ok(url.into());
    }
    if url.is_empty() {
        return Ok(base.into());
    }
    let parsed = url::Url::parse(base);
    let joined = |b: url::Url| {
        b.join(url)
            .map(|v| v.to_string())
            .map_err(|e| e.to_string())
    };
    match parsed {
        Ok(b) => joined(b),
        Err(url::ParseError::RelativeUrlWithoutBase) => {
            let prefix = "https://relative.invalid/";
            let b = url::Url::parse(prefix)
                .and_then(|x| x.join(base))
                .map_err(|e| e.to_string())?;
            let result = joined(b)?;
            let remove = if base.starts_with("//") || url.starts_with("//") {
                "https:"
            } else if base.starts_with('/') || url.starts_with('/') {
                "https://relative.invalid"
            } else {
                prefix
            };
            Ok(result.strip_prefix(remove).unwrap_or(&result).to_owned())
        }
        Err(e) => Err(e.to_string()),
    }
}
pub fn quote(s: &str, safe: &str) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for b in s.bytes() {
        if b.is_ascii_alphanumeric()
            || b"-._~".contains(&b)
            || b.is_ascii() && safe.as_bytes().contains(&b)
        {
            out.push(b as char);
        } else {
            write!(out, "%{b:02X}").unwrap();
        }
    }
    out
}
pub fn unquote(s: &str) -> String {
    let mut bytes = Vec::new();
    let mut iter = s.bytes();
    while let Some(b) = iter.next() {
        if b == b'%' {
            let mut probe = iter.clone();
            if let (Some(a), Some(b)) = (probe.next(), probe.next())
                && let (Some(hi), Some(lo)) = ((a as char).to_digit(16), (b as char).to_digit(16))
            {
                bytes.push((hi * 16 + lo) as u8);
                iter = probe;
                continue;
            }
        }
        bytes.push(b);
    }
    String::from_utf8_lossy(&bytes).into_owned()
}
pub fn urlencode(query: &[(String, String)]) -> String {
    let encode = |x: &str| quote(x, "").replace("%20", "+");
    query
        .iter()
        .map(|(k, v)| format!("{}={}", encode(k), encode(v)))
        .collect::<Vec<_>>()
        .join("&")
}
pub fn parse_qsl(query: &str, keep_blank_values: bool) -> Vec<(String, String)> {
    url::form_urlencoded::parse(query.as_bytes())
        .into_owned()
        .filter(|(_, v)| keep_blank_values || !v.is_empty())
        .collect()
}
pub fn values(query: &str, keep: bool, key: &str) -> Vec<String> {
    parse_qsl(query, keep)
        .into_iter()
        .filter_map(|(k, v)| (k == key).then_some(v))
        .collect()
}
pub fn keys(query: &str, keep: bool) -> Vec<String> {
    let mut seen = std::collections::HashSet::new();
    parse_qsl(query, keep)
        .into_iter()
        .filter_map(|(k, _)| seen.insert(k.clone()).then_some(k))
        .collect()
}
