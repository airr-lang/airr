use std::{
    env, fs,
    io::{self, Read},
    path::{Path, PathBuf},
};

pub(crate) fn normalize(text: String) -> String {
    if text.contains('\r') {
        text.replace("\r\n", "\n").replace('\r', "\n")
    } else {
        text
    }
}

pub fn read_text(path: &str) -> Result<String, String> {
    crate::read_to_string(path)
        .map(normalize)
        .map_err(|e| e.to_string())
}

pub fn stdin_read() -> Result<String, String> {
    if cfg!(feature = "repl") {
        return Err("stdin is reserved by the REPL".into());
    }
    let mut text = String::new();
    io::stdin()
        .read_to_string(&mut text)
        .map_err(|e| e.to_string())?;
    Ok(normalize(text))
}

fn utf8(path: PathBuf) -> Result<String, String> {
    path.into_os_string()
        .into_string()
        .map_err(|_| "path is not UTF-8".into())
}

pub fn cwd() -> Result<String, String> {
    utf8(env::current_dir().map_err(|e| e.to_string())?)
}

pub fn home() -> Result<String, String> {
    utf8(env::home_dir().ok_or("cannot determine home directory")?)
}

pub fn getenv(key: &str) -> Result<Option<String>, String> {
    match env::var(key) {
        Ok(value) => Ok(Some(value)),
        Err(env::VarError::NotPresent) => Ok(None),
        Err(e) => Err(e.to_string()),
    }
}

pub fn listdir(path: &str, full: bool) -> Result<Vec<String>, String> {
    let error = |e: io::Error| format!("{path}: {e}");
    fs::read_dir(path)
        .map_err(error)?
        .map(|entry| {
            let entry = entry.map_err(error)?;
            utf8(if full {
                entry.path()
            } else {
                entry.file_name().into()
            })
        })
        .collect()
}

pub fn join(left: &str, right: &str) -> String {
    if left.is_empty() || right.starts_with('/') {
        right.into()
    } else if left.ends_with('/') {
        format!("{left}{right}")
    } else {
        format!("{left}/{right}")
    }
}

pub fn dirname(path: &str) -> String {
    let head = &path[..path.rfind('/').map_or(0, |i| i + 1)];
    let trimmed = head.trim_end_matches('/');
    if trimmed.is_empty() {
        head.into()
    } else {
        trimmed.into()
    }
}

pub fn splitext(path: &str) -> (String, String) {
    let name = path.rsplit('/').next().unwrap_or("");
    let index = name
        .rfind('.')
        .filter(|&i| !name[..i].trim_start_matches('.').is_empty());
    let split = index.map_or(path.len(), |i| path.len() - name.len() + i);
    (path[..split].into(), path[split..].into())
}

// Pathlib drops "." and repeated separators but preserves ".." across
// possible symlinks. abspath instead collapses ".." lexically.
pub fn normalize_path(path: &str, collapse: bool) -> String {
    let root = if path.starts_with("//") && !path.starts_with("///") {
        "//"
    } else if path.starts_with('/') {
        "/"
    } else {
        ""
    };
    let mut parts = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => (),
            ".." if collapse && !root.is_empty() => {
                parts.pop();
            }
            _ => parts.push(part),
        }
    }
    if root.is_empty() && parts.is_empty() {
        ".".into()
    } else {
        format!("{}{}", root, parts.join("/"))
    }
}

pub fn abspath(path: &str) -> Result<String, String> {
    if Path::new(path).is_absolute() {
        Ok(normalize_path(path, true))
    } else {
        Ok(normalize_path(&join(&cwd()?, path), true))
    }
}

pub fn expanduser(path: &str) -> Result<String, String> {
    if path == "~" || path.starts_with("~/") {
        let expanded = format!("{}{}", home()?.trim_end_matches('/'), &path[1..]);
        Ok(if expanded.is_empty() {
            "/".into()
        } else {
            expanded
        })
    } else {
        Ok(path.into())
    }
}

pub fn getsize(path: &str) -> Result<i64, String> {
    let size = fs::metadata(path)
        .map_err(|e| format!("{path}: {e}"))?
        .len();
    i64::try_from(size).map_err(|e| e.to_string())
}

pub fn mkdir(path: &str, parents: bool, exist_ok: bool) -> Result<(), String> {
    let result = if parents {
        if let Some(parent) = Path::new(path).parent() {
            fs::create_dir_all(parent).map_err(|e| format!("{path}: {e}"))?;
        }
        fs::create_dir(path)
    } else {
        fs::create_dir(path)
    };
    match result {
        Err(e)
            if exist_ok && e.kind() == io::ErrorKind::AlreadyExists && Path::new(path).is_dir() =>
        {
            Ok(())
        }
        other => other.map_err(|e| format!("{path}: {e}")),
    }
}
