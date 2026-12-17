use std::{borrow::Cow, fmt};

#[derive(Debug)]
pub struct SourceLocation(pub &'static str, pub usize, pub usize);

impl SourceLocation {
    fn index_error(&self, f: &mut fmt::Formatter<'_>, detail: fmt::Arguments<'_>) -> fmt::Result {
        let Self(file, line, column) = self;
        write!(f, "IndexError  {file}:{line}:{column}  {detail}")
    }
}

#[derive(Debug)]
pub enum RuntimeError {
    Index(&'static SourceLocation, i64, usize),
    Slice(&'static SourceLocation),
    Message(Cow<'static, str>),
}

impl fmt::Display for RuntimeError {
    #[cold]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Index(at, index, len) => at.index_error(
                f,
                format_args!("index {index} outside vector of length {len}"),
            ),
            Self::Slice(at) => at.index_error(
                f,
                format_args!("slice requires 0 <= start <= end <= vector length"),
            ),
            Self::Message(message) => f.write_str(message),
        }
    }
}

impl std::error::Error for RuntimeError {}

impl From<&'static str> for RuntimeError {
    fn from(message: &'static str) -> Self {
        Self::Message(Cow::Borrowed(message))
    }
}

impl From<String> for RuntimeError {
    fn from(message: String) -> Self {
        Self::Message(Cow::Owned(message))
    }
}
