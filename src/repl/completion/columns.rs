//! Infer only the names established by completed calls in the current input.
//! Unfinished expressions, dynamic selectors and unknown operations never run.
use airr_lexer::Kind;
use std::collections::BTreeSet;

type Token<'a> = (Kind, &'a str);
type Names<'a> = BTreeSet<&'a str>;

pub(super) fn infer<'a>(
    tokens: &[Token<'a>],
    lookup: impl Fn(&str) -> Option<&'a [String]>,
) -> Option<Names<'a>> {
    let tokens: Vec<_> = tokens
        .iter()
        .copied()
        .filter(|t| t.0 != Kind::Newline)
        .collect();
    // Find the receiver outside nested expressions such as sum(.qty).
    let mut depth = 0;
    for (i, &(_, word)) in tokens.iter().enumerate().rev() {
        match word {
            ")" | "]" | "}" => depth += 1,
            "(" | "[" | "{" if depth > 0 => depth -= 1,
            "{" => return None,
            "[" => return chain(&tokens[..i], &lookup),
            "(" => {
                if let Some((receiver, _)) = call(&tokens[..i]) {
                    return chain(receiver, &lookup);
                }
                if let [(Kind::Name, name), (_, ","), ..] = &tokens[i + 1..]
                    && let Some(columns) = lookup(name)
                {
                    return Some(columns.iter().map(String::as_str).collect());
                }
            }
            _ => {}
        }
    }
    None
}

fn call<'t, 'a>(tokens: &'t [Token<'a>]) -> Option<(&'t [Token<'a>], &'a str)> {
    match tokens {
        [receiver @ .., (_, "."), (Kind::Name, op)]
        | [receiver @ .., (_, "|"), (_, ">"), (Kind::Name, op)] => Some((receiver, op)),
        _ => None,
    }
}

fn chain<'a>(
    mut tokens: &[Token<'a>],
    lookup: &impl Fn(&str) -> Option<&'a [String]>,
) -> Option<Names<'a>> {
    // Walk inward to the base binding, then apply each change in source order.
    let mut stages = Vec::new();
    let mut columns: Names<'a> = loop {
        if let [rest @ .., (_, "?")] = tokens {
            tokens = rest;
        }
        if let [.., (Kind::Name, name)] = tokens {
            break lookup(name)?.iter().map(String::as_str).collect();
        }
        let [before @ .., (_, ")")] = tokens else {
            return None;
        };
        let mut depth = 0;
        let open = before.iter().rposition(|&(_, word)| {
            match word {
                ")" => depth += 1,
                "(" if depth == 0 => return true,
                "(" => depth -= 1,
                _ => {}
            }
            false
        })?;
        let (receiver, op) = call(&before[..open])?;
        stages.push((op, &before[open + 1..]));
        tokens = receiver;
    };
    let mut groups = Names::new();
    for (op, args) in stages.into_iter().rev() {
        let mut depth = 0usize;
        let fields = args
            .split(|&(_, word)| {
                match word {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth = depth.saturating_sub(1),
                    "," if depth == 0 => return true,
                    _ => {}
                }
                false
            })
            .filter(|arg| !arg.is_empty());
        match op {
            "lazy" | "collect" | "filter" | "arrange" | "head" | "tail" | "distinct_by" => {}
            "ungroup" => groups.clear(),
            "select" | "group_by" | "distinct" | "drop_cols" => {
                let mut selected = Names::new();
                for arg in fields {
                    let [(_, "."), (Kind::Name, key)] = arg else {
                        return None;
                    };
                    selected.insert(*columns.get(key)?);
                }
                match op {
                    "group_by" => groups = selected,
                    "drop_cols" => columns.retain(|name| !selected.contains(name)),
                    _ => {
                        groups.clear();
                        columns = selected;
                    }
                }
            }
            "rename" => {
                // Simultaneous renames can swap two columns.
                let mut renamed = std::collections::BTreeMap::new();
                for arg in fields {
                    let [(Kind::Name, new), (_, "="), (_, "."), (Kind::Name, old)] = arg else {
                        return None;
                    };
                    renamed.insert(*columns.get(old)?, *new);
                }
                let rename = |name| renamed.get(name).copied().unwrap_or(name);
                columns = columns.into_iter().map(rename).collect();
                groups = groups.into_iter().map(rename).collect();
            }
            "mutate" | "summarise" => {
                if op == "summarise" {
                    columns = std::mem::take(&mut groups);
                }
                for arg in fields {
                    let [(Kind::Name, name), (_, "="), _, ..] = arg else {
                        return None;
                    };
                    columns.insert(*name);
                }
            }
            _ => return None,
        }
    }
    Some(columns)
}
