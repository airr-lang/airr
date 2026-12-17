#[cfg(feature = "compiler")]
use pliron::derive::format;

macro_rules! rust_objects {
    ($($name:ident => ($origin:literal, $public:literal, $copy:literal)),+ $(,)?) => {
        #[cfg_attr(feature = "compiler", format)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
        pub enum RustObject { $($name),+ }
        impl RustObject {
            pub fn lookup(origin: &str) -> Option<Self> { match origin { $($origin => Some(Self::$name),)+ _ => None } }
            pub fn path(self) -> &'static str { match self { $(Self::$name => $public),+ } }
            pub fn copyable(self) -> bool { match self { $(Self::$name => $copy),+ } }
        }
    }
}
rust_objects! {
    Layout => ("core::alloc::layout::Layout", "::std::alloc::Layout", true),
    LayoutError => ("core::alloc::layout::LayoutError", "::std::alloc::LayoutError", false),
    ParseIntError => ("core::num::error::ParseIntError", "::std::num::ParseIntError", false),
    IntErrorKind => ("core::num::error::IntErrorKind", "::std::num::IntErrorKind", true),
    ParseFloatError => ("core::num::float_parse::ParseFloatError", "::std::num::ParseFloatError", false),
    TryFromIntError => ("core::num::error::TryFromIntError", "::std::num::TryFromIntError", true),
    TryFromCharError => ("core::char::TryFromCharError", "::std::char::TryFromCharError", true),
    ParseBoolError => ("core::str::error::ParseBoolError", "::std::str::ParseBoolError", false),
    TryReserveError => ("alloc::collections::TryReserveError", "::std::collections::TryReserveError", false),
    FromUtf8Error => ("alloc::string::FromUtf8Error", "::std::string::FromUtf8Error", false),
    FromUtf16Error => ("alloc::string::FromUtf16Error", "::std::string::FromUtf16Error", false),
    NulError => ("alloc::ffi::c_str::NulError", "::std::ffi::NulError", false),
    StripPrefixError => ("std::path::StripPrefixError", "::std::path::StripPrefixError", false),
    FileTimes => ("std::fs::FileTimes", "::std::fs::FileTimes", true),
    Chars => ("core::str::iter::Chars", "::std::str::Chars", false),
    Instant => ("std::time::Instant", "::std::time::Instant", true),
    Duration => ("core::time::Duration", "::std::time::Duration", true),
    SystemTime => ("std::time::SystemTime", "::std::time::SystemTime", true),
    SystemTimeError => ("std::time::SystemTimeError", "::std::time::SystemTimeError", false),
    Thread => ("std::thread::thread::Thread", "::std::thread::Thread", false),
    PanicPayload => ("std::thread::PanicPayload", "::std::boxed::Box<dyn ::std::any::Any + Send>", false),
    RecvError => ("std::sync::mpsc::RecvError", "::std::sync::mpsc::RecvError", true),
    TryRecvError => ("std::sync::mpsc::TryRecvError", "::std::sync::mpsc::TryRecvError", true),
    RecvTimeoutError => ("std::sync::mpsc::RecvTimeoutError", "::std::sync::mpsc::RecvTimeoutError", true),
    ThreadId => ("std::thread::id::ThreadId", "::std::thread::ThreadId", true),
    Command => ("std::process::Command", "::std::process::Command", false),
    Output => ("std::process::Output", "::std::process::Output", false),
    ExitStatus => ("std::process::ExitStatus", "::std::process::ExitStatus", true),
    ReadDir => ("std::fs::ReadDir", "::std::fs::ReadDir", false),
    DirEntry => ("std::fs::DirEntry", "::std::fs::DirEntry", false),
    Args => ("std::env::Args", "::std::env::Args", false),
    ArgsOs => ("std::env::ArgsOs", "::std::env::ArgsOs", false),
    Vars => ("std::env::Vars", "::std::env::Vars", false),
    VarsOs => ("std::env::VarsOs", "::std::env::VarsOs", false),
    File => ("std::fs::File", "::std::fs::File", false),
    Metadata => ("std::fs::Metadata", "::std::fs::Metadata", false),
    IoError => ("core::io::error::Error", "::std::io::Error", false),
    ErrorKind => ("core::io::error::ErrorKind", "::std::io::ErrorKind", true),
    VarError => ("std::env::VarError", "::std::env::VarError", false),
    PathBuf => ("std::path::PathBuf", "::std::path::PathBuf", false),
    OsString => ("std::ffi::os_str::OsString", "::std::ffi::OsString", false),
    Stdout => ("std::io::stdio::Stdout", "::std::io::Stdout", false),
    Stdin => ("std::io::stdio::Stdin", "::std::io::Stdin", false),
    Stderr => ("std::io::stdio::Stderr", "::std::io::Stderr", false),
    TcpStream => ("std::net::tcp::TcpStream", "::std::net::TcpStream", false),
    TcpListener => ("std::net::tcp::TcpListener", "::std::net::TcpListener", false),
    IpAddr => ("core::net::ip_addr::IpAddr", "::std::net::IpAddr", true),
    Ipv4Addr => ("core::net::ip_addr::Ipv4Addr", "::std::net::Ipv4Addr", true),
    Ipv6Addr => ("core::net::ip_addr::Ipv6Addr", "::std::net::Ipv6Addr", true),
    SocketAddrV4 => ("core::net::socket_addr::SocketAddrV4", "::std::net::SocketAddrV4", true),
    SocketAddrV6 => ("core::net::socket_addr::SocketAddrV6", "::std::net::SocketAddrV6", true),
    FileType => ("std::fs::FileType", "::std::fs::FileType", true),
    Permissions => ("std::fs::Permissions", "::std::fs::Permissions", false),
    AtomicUsize => ("core::sync::atomic::AtomicUsize", "::std::sync::atomic::AtomicUsize", false),
    AtomicU8 => ("core::sync::atomic::AtomicU8", "::std::sync::atomic::AtomicU8", false),
    AtomicU16 => ("core::sync::atomic::AtomicU16", "::std::sync::atomic::AtomicU16", false),
    AtomicU32 => ("core::sync::atomic::AtomicU32", "::std::sync::atomic::AtomicU32", false),
    AtomicU64 => ("core::sync::atomic::AtomicU64", "::std::sync::atomic::AtomicU64", false),
    AtomicI8 => ("core::sync::atomic::AtomicI8", "::std::sync::atomic::AtomicI8", false),
    AtomicI16 => ("core::sync::atomic::AtomicI16", "::std::sync::atomic::AtomicI16", false),
    AtomicI32 => ("core::sync::atomic::AtomicI32", "::std::sync::atomic::AtomicI32", false),
    AtomicIsize => ("core::sync::atomic::AtomicIsize", "::std::sync::atomic::AtomicIsize", false),
    AtomicI64 => ("core::sync::atomic::AtomicI64", "::std::sync::atomic::AtomicI64", false),
    AtomicBool => ("core::sync::atomic::AtomicBool", "::std::sync::atomic::AtomicBool", false),
    MemoryOrdering => ("core::sync::atomic::Ordering", "::std::sync::atomic::Ordering", true),
    SocketAddr => ("core::net::socket_addr::SocketAddr", "::std::net::SocketAddr", true),
    Utf8Error => ("core::str::error::Utf8Error", "::std::str::Utf8Error", true),
    Ordering => ("core::cmp::Ordering", "::std::cmp::Ordering", true),
    Temporary => ("airr_host_std::temporary::Resource", "::airr_host_std::temporary::Resource", false),
    Digest => ("airr_host_std::hashlib::State", "::airr_host_std::hashlib::State", false),
    TomlValue => ("airr_host_std::tomllib::Node", "::airr_host_std::tomllib::Node", false),
    CsvReader => ("airr_host_std::csv::Input", "::airr_host_std::csv::Input", false),
    CsvWriter => ("airr_host_std::csv::Output", "::airr_host_std::csv::Output", false),
    ZipArchive => ("airr_host_std::archives::Zip", "::airr_host_std::archives::Zip", false),
    TarArchive => ("airr_host_std::archives::Tar", "::airr_host_std::archives::Tar", false),
    Arguments => ("airr_host_std::shell::Parser", "::airr_host_std::shell::Parser", false),
    Namespace => ("airr_host_std::shell::Namespace", "::airr_host_std::shell::Namespace", false),
    Stream => ("airr_host_std::streams::Stream", "::airr_host_std::streams::Stream", false),
    Container => ("airr_host_std::containers::Storage", "::airr_host_std::containers::Storage", false),
}

impl RustObject {
    pub fn is_python_adapter(self) -> bool {
        matches!(
            self,
            Self::Temporary
                | Self::Digest
                | Self::TomlValue
                | Self::CsvReader
                | Self::CsvWriter
                | Self::Container
                | Self::Stream
                | Self::Arguments
                | Self::Namespace
                | Self::ZipArchive
                | Self::TarArchive
        )
    }

    pub fn storage(self) -> &'static str {
        match self {
            Self::Chars => "airr_std::native_value::OwnedChars",
            Self::PathBuf | Self::OsString => "airr_std::native_value::NativePath",
            _ => self.path(),
        }
    }
}

/// Numeric primitives carried with their exact Rust width across host calls.
#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum RustNumber {
    I8,
    I16,
    I32,
    I128,
    Isize,
    U16,
    U32,
    U64,
    U128,
    F32,
}

impl RustNumber {
    pub fn name(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I128 => "i128",
            Self::Isize => "isize",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
            Self::F32 => "f32",
        }
    }

    pub fn accepts_integer(self, n: i64) -> bool {
        match self {
            Self::I8 => i8::try_from(n).is_ok(),
            Self::I16 => i16::try_from(n).is_ok(),
            Self::I32 => i32::try_from(n).is_ok(),
            Self::Isize => isize::try_from(n).is_ok(),
            Self::I128 => true,
            Self::U16 => u16::try_from(n).is_ok(),
            Self::U32 => u32::try_from(n).is_ok(),
            Self::U64 | Self::U128 => n >= 0,
            Self::F32 => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum NativeGeneric {
    PhantomData,
    Mutex,
    MutexGuard,
    Arc,
    Weak,
    Sender,
    SyncSender,
    Receiver,
    SendError,
}

impl NativeGeneric {
    pub fn path(self) -> &'static str {
        match self {
            Self::PhantomData => "std::marker::PhantomData",
            Self::Mutex => "std::sync::Mutex",
            Self::MutexGuard => "std::sync::MutexGuard",
            Self::Arc => "std::sync::Arc",
            Self::Weak => "std::sync::Weak",
            Self::Sender => "std::sync::mpsc::Sender",
            Self::SyncSender => "std::sync::mpsc::SyncSender",
            Self::Receiver => "std::sync::mpsc::Receiver",
            Self::SendError => "std::sync::mpsc::SendError",
        }
    }
    pub fn lookup(origin: &str) -> Option<Self> {
        match origin {
            "core::marker::PhantomData" | "std::marker::PhantomData" => return Some(Self::PhantomData),
            "std::sync::poison::mutex::Mutex" => return Some(Self::Mutex),
            "alloc::rcs::arc::Arc" | "alloc::sync::Arc" => return Some(Self::Arc),
            "alloc::rcs::arc::Weak" | "alloc::sync::Weak" => return Some(Self::Weak),
            _ => {}
        }
        [
            Self::Mutex, Self::MutexGuard, Self::Arc,
            Self::Weak,
            Self::Sender,
            Self::SyncSender,
            Self::Receiver,
            Self::SendError,
        ]
        .into_iter()
        .find(|c| c.path() == origin)
    }
    pub fn layout(self, item: super::Ty) -> super::RecordType {
        use super::{Field, Layout, RecordType};
        let fields = if self == Self::SendError {
            vec![Field {
                name: "0".into(),
                ty: item.clone(),
            }]
        } else {
            vec![]
        };
        RecordType(std::sync::Arc::new(Layout {
            module: "<builtin>".into(),
            name: self.path().into(),
            arguments: vec![item],
            fields,
        }))
    }
}

/// The argument's position is part of the type even though every marker has
/// zero size. A function input reverses variance and Cell requires equality.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MarkerKind {
    Covariant,
    Contravariant,
    Invariant,
}

impl MarkerKind {
    pub fn rust(self, item: &str) -> String {
        let arg = match self {
            Self::Covariant => item.to_owned(),
            Self::Contravariant => format!("fn({item})"),
            Self::Invariant => format!("::std::cell::Cell<{item}>"),
        };
        format!("::std::marker::PhantomData<{arg}>")
    }

    pub fn layout(self, item: super::Ty) -> super::RecordType {
        let name = match self {
            Self::Covariant => return NativeGeneric::PhantomData.layout(item),
            Self::Contravariant => "fn",
            Self::Invariant => "std::cell::Cell",
        };
        super::RecordType(std::sync::Arc::new(super::Layout {
            module: "<marker>".into(),
            name: name.into(),
            arguments: vec![item],
            fields: vec![],
        }))
    }
}

impl super::RecordType {
    pub fn marker_kind(&self) -> Option<MarkerKind> {
        match (self.0.module.as_str(), self.0.name.as_str()) {
            ("<builtin>", "std::marker::PhantomData") => Some(MarkerKind::Covariant),
            ("<marker>", "fn") => Some(MarkerKind::Contravariant),
            ("<marker>", "std::cell::Cell") => Some(MarkerKind::Invariant),
            _ => None,
        }
    }

    pub fn native_generic(&self) -> Option<NativeGeneric> {
        (self.0.module == "<builtin>")
            .then(|| NativeGeneric::lookup(&self.0.name))
            .flatten()
    }
    pub fn mutex_item(&self) -> Option<&super::Ty> {
        match (self.native_generic()?, self.0.arguments.as_slice()) {
            (NativeGeneric::Mutex, [item]) => Some(item),
            (NativeGeneric::Arc, [super::Ty::Struct(s)])
                if s.native_generic() == Some(NativeGeneric::Mutex) =>
            {
                s.0.arguments.first()
            }
            _ => None,
        }
    }

    pub fn is_mutex_guard(&self) -> bool {
        self.native_generic() == Some(NativeGeneric::MutexGuard) && self.0.arguments.len() == 1
    }
    pub fn is_native_handle(&self) -> bool {
        self.opaque_path().is_some() || self.native_generic()
            .is_some_and(|c| !matches!(c, NativeGeneric::SendError | NativeGeneric::PhantomData))
    }
}

pub fn native_type_argument(ty: &super::Ty) -> Option<String> {
    use super::Ty;
    Some(match ty {
        Ty::I64 | Ty::U8 | Ty::Usize | Ty::Bool | Ty::Char | Ty::F64 | Ty::RustNumber(_) => {
            format!("{ty:?}")
        }
        Ty::Null => "()".into(),
        Ty::String => "::std::string::String".into(),
        Ty::RustObject(kind) => kind.path().into(),
        Ty::Struct(s) if let Some(kind) = s.native_generic() => format!(
            "::{}<{}>",
            kind.path(),
            native_type_argument(&s.0.arguments[0])?
        ),
        Ty::Vector(e) => format!("::std::vec::Vec<{}>", native_type_argument(&e.ty())?),
        Ty::Hash(map) => {
            let container = if map.0.len() == 1 {
                "HashSet"
            } else {
                "HashMap"
            };
            let args = map
                .0
                .iter()
                .map(native_type_argument)
                .collect::<Option<Vec<_>>>()?;
            format!("::std::collections::{container}<{}>", args.join(", "))
        }
        _ => return None,
    })
}
