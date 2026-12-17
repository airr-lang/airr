use crate::script_io::{join, listdir, normalize_path};
use glob::Pattern;
use std::{collections::BTreeSet, path::Path};

type Directory = (String, Vec<String>, Vec<String>);

/// Follow links when classifying entries, never when descending into them.
pub fn walk(top: &str) -> Result<Vec<Directory>, String> {
    let mut pending = vec![top.to_owned()];
    let mut rows = Vec::new();
    while let Some(dir) = pending.pop() {
        let mut dirs = Vec::new();
        let mut files = Vec::new();
        for name in listdir(&dir, false)? {
            if Path::new(&dir).join(&name).is_dir() {
                dirs.push(name);
            } else {
                files.push(name);
            }
        }
        dirs.sort();
        files.sort();
        for name in dirs.iter().rev() {
            let child = join(&dir, name);
            if !Path::new(&child).is_symlink() {
                pending.push(child);
            }
        }
        rows.push((dir, dirs, files));
    }
    Ok(rows)
}

fn compile(pattern: &str) -> Result<Pattern, String> {
    Pattern::new(pattern).map_err(|e| e.to_string())
}

pub fn matches(name: &str, pattern: &str) -> Result<bool, String> {
    Ok(compile(pattern)?.matches(name))
}

pub fn filter(names: &[String], pattern: &str) -> Result<Vec<String>, String> {
    let pat = compile(pattern)?;
    Ok(names.iter().filter(|n| pat.matches(n)).cloned().collect())
}

pub fn escape(path: &str) -> String {
    Pattern::escape(path)
}

enum Part<'a> {
    Literal(&'a str),
    Wildcard(Pattern, bool),
    Recursive,
}

pub fn glob(
    base: &str,
    pattern: &str,
    recursive: bool,
    pathlib: bool,
) -> Result<Vec<String>, String> {
    if pattern.is_empty() || (pathlib && pattern.starts_with('/')) {
        return Err("expected a nonempty relative glob pattern".into());
    }
    let mut parts = Vec::new();
    if recursive {
        parts.push(Part::Recursive);
    }
    for part in pattern.split('/').filter(|s| !s.is_empty()) {
        if part == "**" && pathlib {
            if !matches!(parts.last(), Some(Part::Recursive)) {
                parts.push(Part::Recursive);
            }
        } else if part.contains(['*', '?', '[']) {
            let pat = if part == "**" { "*" } else { part };
            parts.push(Part::Wildcard(
                compile(pat)?,
                pathlib || part.starts_with('.'),
            ));
        } else {
            parts.push(Part::Literal(part));
        }
    }
    let root = if pattern.starts_with('/') { "/" } else { base };
    let mut pending = vec![(root.to_owned(), 0)];
    let mut output = BTreeSet::new();
    let mut seen = BTreeSet::new();
    while let Some((dir, index)) = pending.pop() {
        if !seen.insert((dir.clone(), index)) {
            continue;
        }
        let directory = if dir.is_empty() { "." } else { &dir };
        let path = Path::new(directory);
        let Some(part) = parts.get(index) else {
            if pattern.ends_with('/') && !path.is_dir() {
                continue;
            }
            if path.symlink_metadata().is_ok() {
                output.insert(if pathlib {
                    normalize_path(&dir, false)
                } else if pattern.ends_with('/') {
                    join(&dir, "")
                } else {
                    dir
                });
            }
            continue;
        };
        if !path.is_dir() {
            continue;
        }
        if let Part::Literal(name) = part {
            pending.push((join(&dir, name), index + 1));
            continue;
        }
        if matches!(part, Part::Recursive) {
            pending.push((dir.clone(), index + 1));
        }
        for name in listdir(directory, false)? {
            match part {
                Part::Recursive => {
                    let child = path.join(&name);
                    if !child.is_symlink() && child.is_dir() {
                        pending.push((join(&dir, &name), index));
                    } else if index + 1 == parts.len() && !pattern.ends_with('/') {
                        pending.push((join(&dir, &name), index + 1));
                    }
                }
                Part::Wildcard(pat, hidden)
                    if (*hidden || !name.starts_with('.')) && pat.matches(&name) =>
                {
                    pending.push((join(&dir, &name), index + 1));
                }
                _ => (),
            }
        }
    }
    Ok(output.into_iter().collect())
}
