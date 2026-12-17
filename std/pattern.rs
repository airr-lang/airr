use regex::Regex;
use std::{fmt, ops::Deref};

/// Copies of an AirR match cursor share the compiled pattern and keep their own offsets.
#[derive(Clone)]
pub struct Pattern(Regex);

impl Pattern {
    pub fn new(source: &str) -> Result<Self, regex::Error> {
        Regex::new(source).map(Self)
    }
}

impl Deref for Pattern {
    type Target = Regex;
    fn deref(&self) -> &Regex {
        &self.0
    }
}

impl Default for Pattern {
    fn default() -> Self {
        // Outer CFG locals need an initial value even on paths that skip their definition.
        thread_local! { static EMPTY: Pattern = Pattern::new("").expect("empty regex"); }
        EMPTY.with(Clone::clone)
    }
}

impl PartialEq for Pattern {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Regex({:?})", self.as_str())
    }
}

pub fn next_match(regex: &Regex, text: &str, start: i64, previous_end: i64) -> (i64, i64) {
    let Ok(mut start) = usize::try_from(start) else {
        return (-1, -1);
    };
    if !text.is_char_boundary(start) {
        return (-1, -1);
    }
    loop {
        let Some(m) = regex.find_at(text, start) else {
            return (-1, -1);
        };
        if !m.is_empty() || m.end() as i64 != previous_end {
            return (m.start() as i64, m.end() as i64);
        }
        // find_iter skips an empty match immediately after the previous match.
        // Search the original string so anchors still see the original start.
        let Some(ch) = text[m.end()..].chars().next() else {
            return (-1, -1);
        };
        start = m.end() + ch.len_utf8();
    }
}
