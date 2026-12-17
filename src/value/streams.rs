use super::{Element, Ty};
#[cfg(feature = "compiler")]
use pliron::derive::format;

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum Stream {
    File,
    Stdin,
    Stdout,
    Stderr,
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum OwnerAction {
    Transfer(usize),
    Bind(usize),
    Release,
    Leave(usize, usize),
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum CloneOp {
    Start(usize, super::RecordType),
    Step,
    Input(Ty),
    Accept,
    Finish(Ty),
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum RegionStep {
    Boxed,
    Field(usize),
    Element,
    Range,
}

#[cfg_attr(
    feature = "compiler",
    format("`(` $root `,` `[` vec($path, CharSpace(`,`)) `]` `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct RegionWrite {
    pub root: String,
    pub path: Vec<RegionStep>,
}

#[cfg_attr(feature = "compiler", format("`[` vec($0, CharSpace(`,`)) `]`"))]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct RegionWrites(pub Vec<RegionWrite>);

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ThreadOp {
    Id,
    Name,
    Apply,
    Cancelled,
    Collect(usize, Element, super::ErrorSet),
    Reduce(usize, usize, Ty, super::ErrorSet),
    Fork(usize, usize, usize, super::RecordType, super::ErrorSet),
    Spawn(usize, usize, super::RecordType),
    Join(usize),
    Scope(usize),
    ScopedSpawn(usize, usize, super::RecordType, RegionWrites),
    ScopeWait(super::ErrorSet),
    ScopeMerge(String),
    ScopeEnd,
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum IoOp {
    Args,
    ArgsOs,
    OsStringText,
    Status,
    SetExitCode,
    Stdin,
    Stdout,
    Stderr,
    Open,
    Create,
    TryClone,
    Close,
    ReadChunk,
    ReadLine,
    Write,
    WriteAll,
    Flush,
    ReadToString,
    ReadLines,
    WriteText,
    PathJoin,
    PathParent,
    PathWithFileName,
}

impl IoOp {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "process_status" => Self::Status,
            "process_args_os" => Self::ArgsOs,
            "os_string_text" => Self::OsStringText,
            "process_args" => Self::Args,
            "process_set_exit_code" => Self::SetExitCode,
            "io_stdin" => Self::Stdin,
            "io_stdout" => Self::Stdout,
            "io_stderr" => Self::Stderr,
            "io_open" => Self::Open,
            "io_create" => Self::Create,
            "io_try_clone" => Self::TryClone,
            "io_close" => Self::Close,
            "io_read_chunk" => Self::ReadChunk,
            "io_read_line" => Self::ReadLine,
            "io_read_to_string" => Self::ReadToString,
            "io_read_lines" => Self::ReadLines,
            "io_write_text" => Self::WriteText,
            "path_join" => Self::PathJoin,
            "path_parent" => Self::PathParent,
            "path_with_file_name" => Self::PathWithFileName,
            "io_write" => Self::Write,
            "io_write_all" => Self::WriteAll,
            "io_flush" => Self::Flush,
            _ => return None,
        })
    }

    pub fn result_type(self, inputs: &[Ty]) -> Result<Ty, String> {
        use Stream::{File, Stderr, Stdin, Stdout};
        let ty = match (self, inputs) {
            (Self::Status, [Ty::String, Ty::Vector(Element::String)]) => {
                Ty::Struct(super::RecordType::tuple(vec![Ty::Bool, Ty::Bool, Ty::String]))
            }
            (Self::ArgsOs, []) => Ty::Vector(Element::Struct(super::RecordType::tuple(vec![Ty::Vector(Element::U8)]))),
            (Self::OsStringText, [Ty::Vector(Element::U8)]) => Ty::Struct(super::RecordType::tuple(vec![Ty::Bool, Ty::String])),
            (Self::Args, []) => Ty::Vector(Element::String),
            (Self::SetExitCode, [Ty::I64]) => Ty::Null,
            (Self::Stdin, []) => Ty::Stream(Stdin),
            (Self::Stdout, []) => Ty::Stream(Stdout),
            (Self::Stderr, []) => Ty::Stream(Stderr),
            (Self::Open | Self::Create, [Ty::String]) | (Self::TryClone, [Ty::Stream(File)]) => {
                Ty::Stream(File)
            }
            (Self::Close, [Ty::Stream(File)]) => Ty::Null,
            (Self::ReadChunk, [Ty::Stream(File | Stdin), Ty::I64]) => Ty::Vector(Element::U8),
            (Self::ReadLine, [Ty::Stream(File | Stdin)]) => Ty::String,
            (Self::ReadToString, [Ty::String]) => Ty::String,
            (Self::ReadLines, [Ty::String] | [Ty::String, Ty::Bool]) => Ty::Vector(Element::String),
            (Self::WriteText, [Ty::String, Ty::String]) => Ty::Null,
            (Self::PathJoin | Self::PathWithFileName, [Ty::String, Ty::String]) => Ty::String,
            (Self::PathParent, [Ty::String]) => {
                Ty::Struct(super::RecordType::tuple(vec![Ty::Bool, Ty::String]))
            }
            (
                Self::Write | Self::WriteAll,
                [
                    Ty::Stream(File | Stdout | Stderr),
                    Ty::ByteView | Ty::Vector(Element::U8),
                ],
            ) => {
                if self == Self::Write {
                    Ty::I64
                } else {
                    Ty::Null
                }
            }
            (Self::Flush, [Ty::Stream(File | Stdout | Stderr)]) => Ty::Null,
            _ => return Err(format!("{self:?} does not accept {inputs:?}")),
        };
        Ok(ty)
    }

    pub fn error_kind(self) -> Option<&'static str> {
        match self {
            Self::SetExitCode => Some("ArgumentError"),
            Self::Args => Some("Utf8Error"),
            Self::ArgsOs | Self::OsStringText | Self::Status | Self::Stdin
            | Self::Stdout
            | Self::Stderr
            | Self::PathJoin
            | Self::PathParent
            | Self::PathWithFileName => None,
            _ => Some("IoError"),
        }
    }
}
