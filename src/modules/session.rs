//! Share only the immutable parts of a dependency across REPL submissions.
use super::{Arena, Diagnostic, HashMap, Path, PathBuf, Rc, RefCell, SourceFile, parser};
use crate::cfg::Cfg;
use std::cell::Cell;

#[derive(Clone)]
pub(crate) struct Parsed<'a> {
    pub(super) file: Rc<SourceFile<'a>>,
    pub(super) bindings_checked: Option<Rc<Cell<bool>>>,
}

impl Parsed<'_> {
    pub(crate) fn can_share(file: &SourceFile<'_>) -> bool {
        file.modules.is_empty()
            && !file.structs.iter().any(|v| v.derive_copy || v.derive_clone)
            && !file.enums.iter().any(|v| v.derive_copy || v.derive_clone)
    }
}

impl<'a> From<SourceFile<'a>> for Parsed<'a> {
    fn from(file: SourceFile<'a>) -> Self {
        Self {
            file: Rc::new(file),
            bindings_checked: None,
        }
    }
}

// A cell borrows the cached syntax only while its project is alive.
pub(crate) trait ParseFile {
    fn parse<'a>(&'a self, path: &Path, text: &'a str, cfg: &Cfg)
    -> Result<Parsed<'a>, Diagnostic>;
}

struct CachedFile<'a> {
    text: &'a str,
    cfg: Cfg,
    parsed: Option<Parsed<'a>>,
}

pub(crate) struct SessionFiles<'a> {
    arena: &'a Arena<String>,
    files: RefCell<HashMap<PathBuf, CachedFile<'a>>>,
    changed: Cell<bool>,
}

impl<'a> SessionFiles<'a> {
    pub(crate) fn new(arena: &'a Arena<String>) -> Self {
        Self {
            arena,
            files: RefCell::default(),
            changed: Cell::new(false),
        }
    }

    /// Only the original inputs and cfg for each dependency can participate
    /// in a cached history check. An edited module uses the full checker.
    pub(crate) fn take_changes(&self) -> bool {
        self.changed.replace(false)
    }
}

impl ParseFile for SessionFiles<'_> {
    fn parse<'a>(
        &'a self,
        path: &Path,
        text: &'a str,
        cfg: &Cfg,
    ) -> Result<Parsed<'a>, Diagnostic> {
        let mut files = self.files.borrow_mut();
        if let Some(entry) = files.get(path) {
            if text != entry.text || cfg != &entry.cfg {
                self.changed.set(true);
            } else if let Some(parsed) = &entry.parsed {
                return Ok(parsed.clone());
            }
            // Keep at most one source version per path in the session arena.
            // Edits and changed features use the current cell's short-lived text.
            return parser::parse_from_line(text, 1, cfg, false)
                .map(Parsed::from)
                .map_err(|e| e.diagnostic);
        }
        let original = self.arena.alloc(text.to_owned()).as_str();
        let entry = files.entry(path.into()).or_insert_with(|| CachedFile {
            text: original,
            cfg: cfg.clone(),
            parsed: None,
        });
        let file = parser::parse_from_line(original, 1, cfg, false).map_err(|e| e.diagnostic)?;
        // Nested module declarations are moved into the project. Derives
        // borrow generated text from the current project's arena.
        if !Parsed::can_share(&file) {
            return Ok(file.into());
        }
        let mut parsed = Parsed::from(file);
        parsed.bindings_checked = Some(Rc::new(Cell::new(false)));
        entry.parsed = Some(parsed.clone());
        Ok(parsed)
    }
}
