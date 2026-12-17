//! Small, non-exiting command-line utilities.
use std::{
    collections::{BTreeMap, HashSet},
    io::Write,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU8, Ordering},
    },
};

pub fn split(s: &str, comments: bool) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut chars = s.chars().peekable();
    let mut token = String::new();
    let mut active = false;
    let mut quote = None;
    while let Some(c) = chars.next() {
        match quote {
            Some(q) if c == q => quote = None,
            Some('"') if c == '\\' => {
                let next = chars.next().ok_or("No escaped character")?;
                if !matches!(next, '"' | '\\') {
                    token.push(c);
                }
                token.push(next);
            }
            Some(_) => token.push(c),
            None if matches!(c, ' ' | '\t' | '\n' | '\r') || (comments && c == '#') => {
                if active {
                    out.push(std::mem::take(&mut token));
                    active = false;
                }
                if c == '#' {
                    for x in chars.by_ref() {
                        if x == '\n' {
                            break;
                        }
                    }
                }
            }
            None => {
                active = true;
                match c {
                    '\'' | '"' => quote = Some(c),
                    '\\' => token.push(chars.next().ok_or("No escaped character")?),
                    _ => token.push(c),
                }
            }
        }
    }
    if quote.is_some() {
        return Err("No closing quotation".into());
    }
    if active {
        out.push(token);
    }
    Ok(out)
}

pub fn quote(s: &str) -> String {
    if !s.is_empty()
        && s.bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_@%+=:,./-".contains(&c))
    {
        s.into()
    } else {
        format!("'{}'", s.replace('\'', "'\"'\"'"))
    }
}
pub fn join(args: &[String]) -> String {
    args.iter().map(|x| quote(x)).collect::<Vec<_>>().join(" ")
}

#[derive(Clone, Debug)]
pub struct Parser {
    prog: String,
    description: String,
    specs: Arc<Mutex<Vec<Argument>>>,
}
#[derive(Debug)]
struct Argument {
    names: Vec<String>,
    key: String,
    flag: Option<bool>,
    default: Option<String>,
    help: String,
    required: bool,
    positional: bool,
}
#[derive(Clone, Debug)]
pub struct Namespace(BTreeMap<String, String>);
impl Namespace {
    pub fn get(&self, key: &str) -> Option<String> {
        self.0.get(key).cloned()
    }
}
impl Parser {
    pub fn new(prog: &str, description: &str) -> Self {
        let prog = if prog.is_empty() {
            crate::entry_args::args_os()
                .next()
                .and_then(|s| {
                    std::path::Path::new(&s)
                        .file_name()?
                        .to_str()
                        .map(str::to_owned)
                })
                .unwrap_or_default()
        } else {
            prog.into()
        };
        Self {
            prog,
            description: description.into(),
            specs: Arc::default(),
        }
    }
    #[allow(clippy::too_many_arguments)]
    pub fn add(
        &self,
        name: &str,
        alias: &str,
        action: &str,
        default: &str,
        help: &str,
        required: bool,
        dest: &str,
    ) -> Result<(), String> {
        let mut names = vec![name.to_owned()];
        if !alias.is_empty() {
            names.push(alias.into());
        }
        let positional = !name.starts_with('-');
        if names.iter().any(|x| {
            x.is_empty()
                || x.contains([' ', '='])
                || matches!(x.as_str(), "-" | "--" | "-h" | "--help")
        }) || !alias.is_empty() && (positional || !alias.starts_with('-') || alias == name)
        {
            return Err(format!("invalid argument {name}"));
        }
        let flag = match action {
            "store" => None,
            "store_true" if !positional => Some(true),
            "store_false" if !positional => Some(false),
            _ => return Err(format!("unsupported action {action} for {name}")),
        };
        let key = if dest.is_empty() {
            names
                .iter()
                .find(|x| x.starts_with("--"))
                .map_or(name, String::as_str)
                .trim_start_matches('-')
                .replace('-', "_")
        } else {
            dest.into()
        };
        let default = if default.is_empty() {
            flag.map(|v| (!v).to_string())
        } else {
            Some(default.to_owned())
        };
        let mut specs = self.specs.lock().unwrap_or_else(|e| e.into_inner());
        if specs
            .iter()
            .any(|a| a.key == key || names.iter().any(|n| a.names.contains(n)))
        {
            return Err(format!("conflicting argument {name}"));
        }
        specs.push(Argument {
            names,
            key,
            flag,
            default,
            help: help.into(),
            required: required || positional,
            positional,
        });
        Ok(())
    }
    pub fn help(&self) -> String {
        let specs = self.specs.lock().unwrap_or_else(|e| e.into_inner());
        let mut usage = format!("usage: {} [-h]", self.prog);
        let mut rows = String::from("  -h, --help  show this help message\n");
        for a in specs.iter() {
            let suffix = if a.positional || a.flag.is_some() {
                String::new()
            } else {
                format!(" {}", a.key.to_uppercase())
            };
            let item = format!("{}{suffix}", a.names[0]);
            usage.push(' ');
            if a.required {
                usage.push_str(&item);
            } else {
                usage.push_str(&format!("[{item}]"));
            }
            rows.push_str(&format!("  {}{suffix}  {}\n", a.names.join(", "), a.help));
        }
        format!("{usage}\n\n{}\n\narguments:\n{rows}", self.description)
    }
    pub fn parse(&self, args: &[String]) -> Result<Namespace, String> {
        let cli;
        let args = if args.is_empty() && !cfg!(feature = "repl") {
            cli = std::env::args_os()
                .skip(1)
                .map(|s| s.into_string().map_err(|_| "argument is not UTF-8"))
                .collect::<Result<Vec<_>, _>>()?;
            &cli
        } else {
            args
        };
        let specs = self.specs.lock().unwrap_or_else(|e| e.into_inner());
        let mut values = BTreeMap::new();
        let mut seen = HashSet::new();
        for a in specs.iter() {
            if let Some(v) = &a.default {
                values.insert(a.key.clone(), v.clone());
            }
        }
        let mut pos = specs.iter().filter(|a| a.positional);
        let mut tokens = args.iter();
        let mut options = true;
        while let Some(arg) = tokens.next() {
            if options && arg == "--" {
                options = false;
                continue;
            }
            let (a, value) =
                if options && arg.starts_with('-') && arg != "-" && arg.parse::<f64>().is_err() {
                    let (name, inline) = arg
                        .split_once('=')
                        .map_or((arg.as_str(), None), |(k, v)| (k, Some(v)));
                    if matches!(name, "-h" | "--help") {
                        drop(specs);
                        return Err(self.help());
                    }
                    let a = specs
                        .iter()
                        .find(|a| a.names.iter().any(|n| n == name))
                        .ok_or_else(|| format!("unknown option {name}"))?;
                    let value = match (a.flag, inline) {
                        (Some(_), Some(_)) => return Err(format!("{name} takes no value")),
                        (Some(flag), None) => flag.to_string(),
                        (None, Some(text)) => text.to_owned(),
                        (None, None) => tokens
                            .next()
                            .filter(|v| {
                                !v.starts_with('-') || v.as_str() == "-" || v.parse::<f64>().is_ok()
                            })
                            .ok_or_else(|| format!("{name} needs a value"))?
                            .clone(),
                    };
                    (a, value)
                } else {
                    (
                        pos.next()
                            .ok_or_else(|| format!("unexpected argument {arg}"))?,
                        arg.clone(),
                    )
                };
            seen.insert(&a.key);
            values.insert(a.key.clone(), value);
        }
        for a in specs.iter() {
            if a.required && !seen.contains(&a.key) {
                return Err(format!("missing argument {}", a.names[0]));
            }
        }
        Ok(Namespace(values))
    }
}

static LEVEL: AtomicU8 = AtomicU8::new(2);
const LEVELS: [&str; 5] = ["DEBUG", "INFO", "WARNING", "ERROR", "CRITICAL"];
pub fn configure(level: &str) -> Result<(), String> {
    let index = LEVELS
        .iter()
        .position(|v| v.eq_ignore_ascii_case(level))
        .ok_or_else(|| format!("unknown logging level {level}"))?;
    LEVEL.store(index as u8, Ordering::Relaxed);
    Ok(())
}
pub fn log(name: &str, level: i64, msg: &str) {
    if level >= LEVEL.load(Ordering::Relaxed) as i64
        && let Some(label) = LEVELS.get(level as usize)
    {
        let _ = writeln!(std::io::stderr().lock(), "{label}:{name}:{msg}");
    }
}
#[cfg(windows)]
pub fn uname() -> (String, String, String, String, String) {
    use windows_sys::Wdk::System::SystemServices::RtlGetVersion;
    use windows_sys::Win32::System::SystemInformation::OSVERSIONINFOW;
    let mut info = OSVERSIONINFOW {
        dwOSVersionInfoSize: size_of::<OSVERSIONINFOW>() as u32,
        ..Default::default()
    };
    // SAFETY: info is writable and its size field describes the whole buffer.
    let (release, version) = if unsafe { RtlGetVersion(&mut info) } >= 0 {
        let release = format!("{}.{}", info.dwMajorVersion, info.dwMinorVersion);
        let version = format!("{release}.{}", info.dwBuildNumber);
        (release, version)
    } else {
        (String::new(), String::new())
    };
    (
        "Windows".into(),
        std::env::var("COMPUTERNAME").unwrap_or_default(),
        release,
        version,
        std::env::consts::ARCH.into(),
    )
}

#[cfg(unix)]
pub fn uname() -> (String, String, String, String, String) {
    let u = rustix::system::uname();
    let text = |s: &std::ffi::CStr| s.to_string_lossy().into_owned();
    (
        text(u.sysname()),
        text(u.nodename()),
        text(u.release()),
        text(u.version()),
        text(u.machine()),
    )
}
