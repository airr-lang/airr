//! Source Map v3 sidecars. Never embed AirR source text. Only a local debug
//! build may reach back to project sources from outside the workspace.
use super::Site;
use crate::{diagnostic::Position, modules::Project};
use std::{collections::BTreeMap, path::Path};

struct Origin {
    file: String,
    pos: Position,
    copied: Option<Box<str>>,
}

#[derive(Default)]
pub(crate) struct Locations {
    // Both sides are one-based. Generated columns count UTF-16 code units,
    // original columns count Unicode scalars until we encode the map.
    points: BTreeMap<(usize, usize), Origin>,
}

fn vlq(out: &mut String, delta: i64) {
    const DIGITS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut bits = (delta.unsigned_abs() << 1) | u64::from(delta < 0);
    loop {
        let digit = (bits & 31) as usize;
        bits >>= 5;
        out.push(DIGITS[if bits == 0 { digit } else { digit | 32 }] as char);
        if bits == 0 {
            break;
        }
    }
}

impl Locations {
    #[cfg(all(feature = "lsp", feature = "ts"))]
    pub(crate) fn preview_lines(&self, file: &str) -> Vec<(usize, usize, usize)> {
        self.points
            .iter()
            .filter(|(_, origin)| origin.file == file)
            .map(|(&(line, _), origin)| (line, origin.pos.line, origin.pos.column))
            .collect()
    }

    #[cfg(feature = "ts")]
    pub(crate) fn original(&self, line: usize, column: usize) -> Option<String> {
        let (&(_, start), origin) = self.points.range((line, 0)..=(line, column)).next_back()?;
        let mut col = origin.pos.column;
        if let Some(text) = &origin.copied {
            let mut remaining = column - start;
            for c in text.chars() {
                if remaining < c.len_utf16() {
                    break;
                }
                remaining -= c.len_utf16();
                col += 1;
            }
        }
        Some(format!("{}:{}:{col}", origin.file, origin.pos.line))
    }

    pub(crate) fn record(&mut self, at: (usize, usize), file: &str, pos: Position) {
        self.points.insert(
            at,
            Origin {
                file: file.into(),
                pos,
                copied: None,
            },
        );
    }

    // Sites arrive in byte order. Walk the assembled text only once, even
    // when an expression produces many references on a single line.
    pub(crate) fn track(&mut self, code: &str, sites: impl IntoIterator<Item = Site>) {
        let (mut offset, mut line, mut column) = (0, 1, 1);
        for site in sites {
            let delta = &code[offset..site.offset];
            offset = site.offset;
            if let Some((before, after)) = delta.rsplit_once('\n') {
                line += 1 + before.bytes().filter(|&b| b == b'\n').count();
                column = 1 + after.encode_utf16().count();
            } else {
                column += delta.encode_utf16().count();
            }
            if site.len == 0 {
                self.record((line, column), &site.file, site.pos);
                continue;
            }
            for (i, text) in code[offset..offset + site.len].lines().enumerate() {
                let at = (line + i, if i == 0 { column } else { 1 });
                let pos = Position {
                    line: site.pos.line + i,
                    column: if i == 0 { site.pos.column } else { 1 },
                };
                self.points.insert(
                    at,
                    Origin {
                        file: site.file.to_string(),
                        pos,
                        copied: Some(text.into()),
                    },
                );
            }
        }
    }

    pub(crate) fn write(&self, project: &Project<'_>, output: &Path) -> Result<String, String> {
        self.write_map(project, output, false, super::super::publish_text)
    }

    pub(crate) fn write_debug(
        &self,
        project: &Project<'_>,
        output: &Path,
    ) -> Result<String, String> {
        self.write_map(project, output, true, super::super::publish_text)
    }

    pub(crate) fn write_map(
        &self,
        project: &Project<'_>,
        output: &Path,
        debug: bool,
        publish: impl FnOnce(&Path, &str) -> Result<(), String>,
    ) -> Result<String, String> {
        let file = output
            .file_name()
            .and_then(|v| v.to_str())
            .ok_or("expected a UTF-8 output file name")?;
        let path = output.with_file_name(format!("{file}.map"));
        if let Ok(existing) = path.canonicalize()
            && project
                .modules
                .iter()
                .any(|m| Path::new(&m.identity).canonicalize().ok().as_ref() == Some(&existing))
        {
            return Err("source map would overwrite an AirR input".into());
        }
        // A map written in a project subdirectory (e.g. gen/) should
        // resolve back to the source file even after moving the project.
        // Never reconstruct the physical path of a third-party dependency.
        let entry = &project.modules[0];
        let relative = Path::new(entry.artifact_source.as_ref());
        let root = Path::new(&entry.identity)
            .ancestors()
            .nth(relative.components().count());
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let base = parent.canonicalize().map_err(|e| e.to_string())?;
        let prefix = root
            .filter(|_| Path::new(&entry.identity).ends_with(relative))
            .and_then(|root| {
                if let Ok(dir) = base.strip_prefix(root) {
                    return Some("../".repeat(dir.components().count()));
                }
                // A workspace often puts generated files under target/ and
                // sources under examples/ or src/. Stay inside the workspace.
                let cwd = std::env::current_dir().ok()?.canonicalize().ok()?;
                let dest = base.strip_prefix(&cwd).ok()?;
                let src = root.strip_prefix(&cwd).ok()?;
                if cwd.parent().is_none() {
                    return None;
                }
                let up = "../".repeat(dest.components().count());
                let src = src
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "/");
                Some(format!("{up}{src}/"))
            })
            .unwrap_or_default();
        let mut sources = Vec::new();
        let mut indices = BTreeMap::new();
        let mut mappings = String::new();
        let mut generated = 1;
        let mut generated_column = 1;
        let mut previous = [0i64; 3];
        for (&(line, column), origin) in &self.points {
            let name = &origin.file;
            let (id, lines) = indices.entry(name.as_str()).or_insert_with(|| {
                let id = sources.len();
                let module = project
                    .modules
                    .iter()
                    .find(|m| m.artifact_source.as_ref() == name);
                sources.push(if let Some(m) = module.filter(|m| m.owned) {
                    if debug
                        && let Ok(source) = Path::new(&m.identity).canonicalize()
                        && let Some(common) = base.ancestors().find(|p| source.starts_with(p))
                    {
                        let up =
                            "../".repeat(base.strip_prefix(common).unwrap().components().count());
                        let relative = source.strip_prefix(common).unwrap().to_string_lossy();
                        format!("{up}{}", relative.replace(std::path::MAIN_SEPARATOR, "/"))
                    } else {
                        format!("{prefix}{name}")
                    }
                } else {
                    name.clone()
                });
                let text = module.map_or("", |m| m.source_text);
                (id, text.lines().collect::<Vec<_>>())
            });
            let row = origin.pos.line.saturating_sub(1);
            let col = origin.pos.column.saturating_sub(1);
            // JS debuggers count UTF-16 code units, AirR counts Unicode scalars.
            let utf16 = lines.get(row).map_or(col, |s| {
                if s.is_ascii() {
                    col
                } else {
                    s.chars().take(col).map(char::len_utf16).sum()
                }
            });
            if line != generated {
                mappings.extend(std::iter::repeat_n(';', line - generated));
                generated = line;
                generated_column = 1;
            } else if !mappings.is_empty() {
                mappings.push(',');
            }
            vlq(&mut mappings, (column - generated_column) as i64);
            generated_column = column;
            for (prev, now) in previous
                .iter_mut()
                .zip([*id as i64, row as i64, utf16 as i64])
            {
                vlq(&mut mappings, now - *prev);
                *prev = now;
            }
            // Expand verbatim columns only for sidecars. Runtime diagnostics
            // keep just one entry per line and use the failing column above.
            if let Some(text) = &origin.copied {
                let mut chars = text.chars().peekable();
                while let Some(c) = chars.next() {
                    if chars.peek().is_none() {
                        break;
                    }
                    let width = c.len_utf16();
                    mappings.push(',');
                    vlq(&mut mappings, width as i64);
                    mappings.push_str("AA");
                    vlq(&mut mappings, width as i64);
                    generated_column += width;
                    previous[2] += width as i64;
                }
            }
        }
        let json = serde_json::json!({
            "version":3, "file":file, "sources":sources, "names":[], "mappings":mappings
        });
        publish(&path, &json.to_string())?;
        const ESCAPE: percent_encoding::AsciiSet = percent_encoding::NON_ALPHANUMERIC
            .remove(b'.')
            .remove(b'_')
            .remove(b'-')
            .remove(b'~');
        let url = percent_encoding::utf8_percent_encode(file, &ESCAPE);
        Ok(format!("{url}.map"))
    }
}
