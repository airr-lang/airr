//! The native guard owns the resource. AirR name fields are only a display
//! path and are never consulted for cleanup.
use std::{
    fs::File,
    io::{self, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
};
use tempfile::{Builder, NamedTempFile, TempDir};

enum Entry {
    Directory(TempDir),
    Named(NamedTempFile),
    Anonymous(File),
}

// Internal copies made by the REPL refer to the same guard. At the AirR
// boundary this is an owned, non-Copy value, just like an open file.
#[derive(Clone)]
pub struct Resource {
    name: String,
    entry: Arc<Mutex<Option<Entry>>>,
}

impl std::fmt::Debug for Resource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<temporary resource>")
    }
}

fn base(dir: &str) -> PathBuf {
    if dir.is_empty() {
        std::env::temp_dir()
    } else {
        PathBuf::from(dir)
    }
}

pub fn anonymous(dir: &str) -> Result<Resource, String> {
    let file = tempfile::tempfile_in(base(dir)).map_err(|e| e.to_string())?;
    Ok(Resource {
        name: String::new(),
        entry: Arc::new(Mutex::new(Some(Entry::Anonymous(file)))),
    })
}

pub fn create(dir: &str, prefix: &str, suffix: &str, directory: bool) -> Result<Resource, String> {
    if prefix.contains('/') || suffix.contains('/') {
        return Err("temporary prefix and suffix must not contain a path separator".into());
    }
    let dir = base(dir);
    let mut builder = Builder::new();
    builder.prefix(prefix).suffix(suffix);
    let error = |e: io::Error| format!("{}: {e}", dir.display());
    let path = |p: &Path| {
        p.to_str()
            .map(str::to_owned)
            .ok_or("temporary path is not UTF-8")
    };
    let (name, entry) = if directory {
        let d = builder.tempdir_in(&dir).map_err(error)?;
        (path(d.path())?, Entry::Directory(d))
    } else {
        let file = builder.tempfile_in(&dir).map_err(error)?;
        (path(file.path())?, Entry::Named(file))
    };
    Ok(Resource {
        name,
        entry: Arc::new(Mutex::new(Some(entry))),
    })
}

impl Resource {
    pub fn name(&self) -> String {
        self.name.clone()
    }

    pub fn close(&self) -> Result<(), String> {
        let mut entry = self
            .entry
            .lock()
            .map_err(|_| "temporary resource lock failed")?;
        let result = match entry.take() {
            Some(Entry::Directory(dir)) => dir.close(),
            Some(Entry::Named(file)) => file.close(),
            Some(Entry::Anonymous(_)) | None => Ok(()),
        };
        match result {
            Err(e) if e.kind() != io::ErrorKind::NotFound => Err(e.to_string()),
            _ => Ok(()),
        }
    }

    fn with_file<T>(&self, action: impl FnOnce(&mut File) -> io::Result<T>) -> Result<T, String> {
        let mut entry = self
            .entry
            .lock()
            .map_err(|_| "temporary resource lock failed")?;
        let file = match entry.as_mut() {
            Some(Entry::Anonymous(file)) => file,
            Some(Entry::Named(file)) => file.as_file_mut(),
            Some(Entry::Directory(_)) => return Err("expected a temporary file".into()),
            None => return Err("temporary file is closed".into()),
        };
        action(file).map_err(|e| e.to_string())
    }

    pub fn write(&self, text: &str) -> Result<i64, String> {
        self.with_file(|file| file.write_all(text.as_bytes()))?;
        Ok(text.chars().count() as i64)
    }

    pub fn read(&self) -> Result<String, String> {
        self.with_file(|file| {
            let mut s = String::new();
            file.read_to_string(&mut s)?;
            Ok(crate::script_io::normalize(s))
        })
    }

    pub fn seek(&self, offset: i64) -> Result<i64, String> {
        let pos = u64::try_from(offset).map_err(|_| "negative seek offset")?;
        self.with_file(|file| file.seek(SeekFrom::Start(pos)))?;
        Ok(offset)
    }

    pub fn tell(&self) -> Result<i64, String> {
        let pos = self.with_file(File::stream_position)?;
        i64::try_from(pos).map_err(|_| "file offset exceeds i64".into())
    }

    pub fn flush(&self) -> Result<(), String> {
        self.with_file(File::flush)
    }
}
