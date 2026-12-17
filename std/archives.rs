//! Access individual members. No filesystem extraction.
use std::{
    fs::{File, OpenOptions},
    io::{self, Read, Seek, Write},
    path::Path,
    sync::{Arc, Mutex},
};
use zip::{ZipArchive, ZipWriter, write::SimpleFileOptions};

fn error(e: impl std::fmt::Display) -> String {
    e.to_string()
}

enum Archive {
    Reader(ZipArchive<File>),
    Writer(Box<ZipWriter<File>>, Vec<String>),
}
#[derive(Clone)]
pub struct Zip(Arc<Mutex<Option<Archive>>>);
impl std::fmt::Debug for Zip {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<ZipFile>")
    }
}
impl Zip {
    pub fn open(path: &str, mode: &str) -> Result<Self, String> {
        let archive = match mode {
            "r" => {
                Archive::Reader(ZipArchive::new(File::open(path).map_err(error)?).map_err(error)?)
            }
            "w" | "x" | "a" => {
                let mut file = OpenOptions::new()
                    .write(true)
                    .read(mode == "a")
                    .create_new(mode == "x")
                    .create(mode != "x")
                    .truncate(mode == "w")
                    .open(path)
                    .map_err(error)?;
                let mut names = Vec::new();
                let writer = if mode == "a" && file.metadata().map_err(error)?.len() > 0 {
                    names = ZipArchive::new(&mut file)
                        .map_err(error)?
                        .file_names()
                        .map(str::to_owned)
                        .collect();
                    ZipWriter::new_append(file).map_err(error)?
                } else {
                    ZipWriter::new(file)
                };
                Archive::Writer(Box::new(writer), names)
            }
            _ => return Err("ZIP mode must be r, w, x or a".into()),
        };
        Ok(Self(Arc::new(Mutex::new(Some(archive)))))
    }
    fn with<T>(&self, f: impl FnOnce(&mut Archive) -> Result<T, String>) -> Result<T, String> {
        let mut guard = self.0.lock().unwrap_or_else(|e| e.into_inner());
        f(guard.as_mut().ok_or("closed ZIP archive")?)
    }
    pub fn names(&self) -> Result<Vec<String>, String> {
        self.with(|a| {
            Ok(match a {
                Archive::Reader(r) => r.file_names().map(str::to_owned).collect(),
                Archive::Writer(_, names) => names.clone(),
            })
        })
    }
    pub fn read(&self, name: &str) -> Result<Vec<u8>, String> {
        self.with(|a| {
            let Archive::Reader(reader) = a else {
                return Err("ZIP archive is not open for reading".into());
            };
            let mut out = Vec::new();
            reader
                .by_name(name)
                .map_err(error)?
                .read_to_end(&mut out)
                .map_err(error)?;
            Ok(out)
        })
    }
    fn add(&self, name: &str, mut source: impl Read) -> Result<(), String> {
        if name.is_empty() || name.contains('\0') {
            return Err("invalid member name".into());
        }
        self.with(|a| {
            let Archive::Writer(writer, names) = a else {
                return Err("ZIP archive is not open for writing".into());
            };
            writer
                .start_file(
                    name,
                    SimpleFileOptions::default()
                        .compression_method(zip::CompressionMethod::Deflated),
                )
                .map_err(error)?;
            io::copy(&mut source, writer).map_err(error)?;
            names.push(name.into());
            Ok(())
        })
    }
    pub fn write(&self, path: &str, arcname: &str) -> Result<(), String> {
        let name = if arcname.is_empty() {
            Path::new(path)
                .file_name()
                .and_then(|x| x.to_str())
                .ok_or("invalid filename")?
        } else {
            arcname
        };
        self.add(name, File::open(path).map_err(error)?)
    }
    pub fn write_bytes(&self, name: &str, data: &[u8]) -> Result<(), String> {
        self.add(name, data)
    }
    pub fn close(&self) -> Result<(), String> {
        let state = self.0.lock().unwrap_or_else(|e| e.into_inner()).take();
        if let Some(Archive::Writer(writer, _)) = state {
            writer
                .finish()
                .and_then(|mut f| Ok(f.flush()?))
                .map_err(error)?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct Tar(Arc<Mutex<Option<File>>>);
impl Tar {
    pub fn open(path: &str, mode: &str) -> Result<Self, String> {
        if !matches!(mode, "r" | "r:*" | "r:gz" | "r:") {
            return Err("only read-only TAR and TAR.GZ are supported".into());
        }
        let mut f = File::open(path).map_err(error)?;
        let mut magic = [0; 2];
        f.read_exact(&mut magic).map_err(error)?;
        let gzip = magic == [31, 139];
        if mode == "r:gz" && !gzip || mode == "r:" && gzip {
            return Err("TAR compression mismatch".into());
        }
        let handle = Self(Arc::new(Mutex::new(Some(f))));
        handle.scan(None)?;
        Ok(handle)
    }
    fn scan(&self, wanted: Option<&str>) -> Result<(Vec<String>, Vec<u8>), String> {
        let mut slot = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let f = slot.as_mut().ok_or("closed TAR archive")?;
        f.rewind().map_err(error)?;
        let mut magic = [0; 2];
        f.read_exact(&mut magic).map_err(error)?;
        f.rewind().map_err(error)?;
        let mut source: Box<dyn Read + '_> = if magic == [31, 139] {
            Box::new(flate2::read::MultiGzDecoder::new(f))
        } else {
            Box::new(f)
        };
        let mut header = [0; 512];
        source.read_exact(&mut header).map_err(error)?;
        let mut archive = tar::Archive::new(header.as_slice().chain(source));
        let mut names = Vec::new();
        let mut data = None;
        for entry in archive.entries().map_err(error)? {
            let mut member = entry.map_err(error)?;
            let name = String::from_utf8(member.path_bytes().into_owned()).map_err(error)?;
            if Some(name.as_str()) == wanted {
                if !member.header().entry_type().is_file() {
                    return Err(format!("not a regular member: {name}"));
                }
                let mut bytes = Vec::new();
                member.read_to_end(&mut bytes).map_err(error)?;
                data = Some(bytes);
            }
            names.push(name);
        }
        if let Some(key) = wanted
            && data.is_none()
        {
            return Err(format!("no such member: {key}"));
        }
        Ok((names, data.unwrap_or_default()))
    }
    pub fn names(&self) -> Result<Vec<String>, String> {
        self.scan(None).map(|p| p.0)
    }
    pub fn read(&self, name: &str) -> Result<Vec<u8>, String> {
        self.scan(Some(name)).map(|p| p.1)
    }
    pub fn close(&self) {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).take();
    }
}
