//! Runtime diagnostics for closed scoped programs. Locations belong to one
//! source file. Carry numbers through workers and format once at the ABI edge.
use crate::diagnostic::Position;
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Check {
    Index,
    Slice,
    PrecisionLoss,
    DivisionByZero,
    Spawn,
    WorkerPanicked,
}

impl Check {
    fn description(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Self::Index => ("Index", "IndexError", ""),
            Self::Slice => (
                "Slice",
                "IndexError",
                "slice requires 0 <= start <= end <= vector length",
            ),
            Self::PrecisionLoss => (
                "PrecisionLoss",
                "PrecisionLossError",
                "usize is outside the i64 range",
            ),
            Self::DivisionByZero => (
                "DivisionByZero",
                "DivisionByZeroError",
                "integer divisor is zero",
            ),
            Self::Spawn => ("Spawn", "ThreadError", ""),
            Self::WorkerPanicked => ("WorkerPanicked", "ThreadError", "worker panicked"),
        }
    }
}

#[derive(Default)]
pub(super) struct Checks {
    used: BTreeSet<Check>,
    largest_coordinate: usize,
    index_min: i64,
    index_max: i64,
}

impl Checks {
    fn location(&mut self, kind: Check, pos: Position) -> String {
        self.used.insert(kind);
        self.largest_coordinate = self.largest_coordinate.max(pos.line).max(pos.column);
        format!("({}, {})", pos.line, pos.column)
    }

    pub(super) fn error(&mut self, kind: Check, pos: Position) -> String {
        let location = self.location(kind, pos);
        let variant = kind.description().0;
        format!("airr_checks::Error::{variant}({location})")
    }

    pub(super) fn spawn_error(&mut self, pos: Position) -> String {
        let location = self.location(Check::Spawn, pos);
        format!("|e| airr_checks::Error::Spawn({location}, e)")
    }

    pub(super) fn index(&mut self, values: &str, index: i64, pos: Position) -> String {
        self.index_min = self.index_min.min(index);
        self.index_max = self.index_max.max(index);
        let location = self.location(Check::Index, pos);
        format!("airr_checks::at({values}, {index}, {location})?")
    }

    pub(super) fn emit(&self, rust: &mut String, file: &str) {
        rust.push_str("mod airr_checks {\n");
        if self.used.is_empty() {
            rust.push_str("    pub(crate) type Error = std::convert::Infallible;\n}\n");
            return;
        }
        let coordinate = match self.largest_coordinate {
            0..=0xff => "u8",
            0..=0xffff => "u16",
            0..=0xffff_ffff => "u32",
            _ => "usize",
        };
        // This lowering only accepts literal indices, including negative
        // indices. Choose a lossless representation for the entire program.
        let index = if i8::try_from(self.index_min).is_ok() && i8::try_from(self.index_max).is_ok()
        {
            "i8"
        } else if i16::try_from(self.index_min).is_ok() && i16::try_from(self.index_max).is_ok() {
            "i16"
        } else if i32::try_from(self.index_min).is_ok() && i32::try_from(self.index_max).is_ok() {
            "i32"
        } else {
            "i64"
        };
        writeln!(rust, "    type Location = ({coordinate}, {coordinate});").unwrap();
        rust.push_str("    #[derive(Debug)]\n    pub(crate) enum Error {\n");
        for kind in &self.used {
            let name = kind.description().0;
            match kind {
                Check::Index => writeln!(rust, "        {name}(Location, {index}, usize),"),
                Check::Spawn => writeln!(rust, "        {name}(Location, std::io::Error),"),
                _ => writeln!(rust, "        {name}(Location),"),
            }
            .unwrap();
        }
        rust.push_str("    }\n\n");
        if self.used.contains(&Check::Index) {
            writeln!(rust, "    #[inline]\n    pub(super) fn at<T: Copy>(values: &[T], index: {index}, at: Location) -> Result<T, Error> {{").unwrap();
            rust.push_str("        values.get(index as usize).copied().ok_or_else(|| Error::Index(at, index, values.len()))\n    }\n\n");
        }
        rust.push_str("    impl std::fmt::Display for Error {\n        #[cold]\n        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {\n            let (at, kind, message) = match self {\n");
        for kind in &self.used {
            let (variant, label, message) = kind.description();
            writeln!(
                rust,
                "                Self::{variant}(at, ..) => (at, {label:?}, {message:?}),"
            )
            .unwrap();
        }
        rust.push_str("            };\n");
        write!(
            rust,
            "            write!(f, \"{{kind}}  {{}}:{{}}:{{}}  {{message}}\", {file:?}, at.0, at.1)"
        )
        .unwrap();
        if self.used.contains(&Check::Index) || self.used.contains(&Check::Spawn) {
            rust.push_str("?;\n            match self {\n");
            if self.used.contains(&Check::Index) {
                rust.push_str("                Self::Index(_, index, len) => write!(f, \"index {index} outside vector of length {len}\"),\n");
            }
            if self.used.contains(&Check::Spawn) {
                rust.push_str(
                    "                Self::Spawn(_, cause) => std::fmt::Display::fmt(cause, f),\n",
                );
            }
            if self
                .used
                .iter()
                .any(|k| !matches!(k, Check::Index | Check::Spawn))
            {
                rust.push_str("                _ => Ok(()),\n");
            }
            rust.push_str("            }");
        }
        rust.push_str("\n        }\n    }\n}\n");
    }
}
