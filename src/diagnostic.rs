use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Position {
    pub line: usize,
    pub column: usize,
}

impl Position {
    pub const START: Self = Self { line: 1, column: 1 };
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Diagnostic {
    pub kind: String,
    pub pos: Position,
    pub message: String,
    pub file: Option<String>,
    pub test_body_error: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub details: Option<Box<Details>>,
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Details {
    pub spelling: Option<(String, Vec<String>)>,
    pub mismatch: Option<(String, String, String)>,
    pub related: Vec<Related>,
    #[cfg(feature = "frontend")]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_state: Option<airr_proof_ir::ProofState>,
    #[cfg(feature = "frontend")]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_worker: Option<airr_proof_ir::WorkerHint>,
    #[cfg(feature = "frontend")]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_search: Option<Box<airr_proof_ir::SearchReport>>,
    /// An unfinished proof points just before its closing delimiter.
    #[cfg(feature = "frontend")]
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub insertion: bool,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Related {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub message: String,
}

impl Diagnostic {
    #[cfg(feature = "frontend")]
    pub(crate) fn with_worker_hint(mut self, hint: Option<&airr_proof_ir::WorkerHint>) -> Self {
        if let Some(hint) = hint {
            self.details
                .get_or_insert_with(Default::default)
                .proof_worker = Some(hint.clone());
        }
        self
    }

    #[cfg(feature = "frontend")]
    pub(crate) fn with_proof_state(mut self, state: airr_proof_ir::ProofState) -> Self {
        self.details
            .get_or_insert_with(Default::default)
            .proof_state = Some(state);
        self
    }

    pub fn new(kind: &'static str, pos: Position, message: impl Into<String>) -> Self {
        Self {
            kind: kind.into(),
            pos,
            message: message.into(),
            file: None,
            test_body_error: false,
            details: None,
        }
    }

    pub fn mismatch(
        mut self,
        name: &str,
        expected: impl fmt::Debug,
        actual: impl fmt::Debug,
    ) -> Self {
        self.details.get_or_insert_with(Default::default).mismatch =
            Some((name.into(), format!("{expected:?}"), format!("{actual:?}")));
        self
    }

    pub fn related(mut self, file: &str, pos: Position, message: impl Into<String>) -> Self {
        self.details
            .get_or_insert_with(Default::default)
            .related
            .push(Related {
                file: file.into(),
                line: pos.line,
                column: pos.column,
                message: message.into(),
            });
        self
    }

    pub fn compiler(message: impl fmt::Display) -> Self {
        Self::new("CompilerError", Position::START, message.to_string())
    }

    pub fn at(&self, source: &str) -> String {
        let source = self.file.as_deref().unwrap_or(source);
        let text = format!(
            "{}  {}:{}:{}  {}",
            self.kind, source, self.pos.line, self.pos.column, self.message
        );
        #[cfg(feature = "frontend")]
        let mut text = text;
        #[cfg(feature = "frontend")]
        if let Some(details) = &self.details {
            use std::fmt::Write;
            if let Some(state) = &details.proof_state {
                let _ = write!(text, "{state}");
            }
            if let Some(hint) = &details.proof_worker {
                let _ = write!(text, "\n  help: {hint}");
            }
        }
        text
    }

    pub fn in_file(mut self, file: &str) -> Self {
        if self.file.is_none() {
            self.file = Some(file.into());
        }
        self
    }
}

impl From<std::io::Error> for Diagnostic {
    fn from(error: std::io::Error) -> Self {
        Self::new("IoError", Position::START, error.to_string())
    }
}
