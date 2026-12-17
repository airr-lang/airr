use crate::CommandError;
use percent_encoding::{NON_ALPHANUMERIC, percent_decode_str, percent_encode};
#[cfg(unix)]
use rustix::fs::{Dir, Mode, OFlags};
use std::{ffi::OsString, fs::File, io, path::Path, process::ExitCode};
use tiny_http::{Header, Method, Response, ResponseBox, Server};

const USAGE: &str = "Usage: airr -m http.server [PORT] [--directory DIR]
Serve DIR (default .) read-only on 127.0.0.1 (default port 8000). Ctrl-C stops the server.";

pub fn command(args: &[OsString]) -> Result<ExitCode, CommandError> {
    let usage = || CommandError::Usage(USAGE.into());
    let Some((module, args)) = args.split_first() else {
        return Err(usage());
    };
    if module != "http.server" {
        return Err(usage());
    }
    let mut directory = None;
    let mut port = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("-h" | "--help") => {
                println!("{USAGE}");
                return Ok(ExitCode::SUCCESS);
            }
            Some("--directory") if directory.is_none() => {
                directory = Some(Path::new(args.next().ok_or_else(usage)?))
            }
            Some(value) if port.is_none() => {
                port = Some(value.parse::<u16>().map_err(|_| usage())?)
            }
            _ => return Err(usage()),
        }
    }
    let path = directory.unwrap_or(Path::new("."));
    #[cfg(unix)]
    let root = rustix::fs::open(path, OFlags::DIRECTORY | OFlags::CLOEXEC, Mode::empty())
        .map(File::from)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    #[cfg(windows)]
    let root = {
        use std::os::windows::fs::OpenOptionsExt;
        use windows_sys::Win32::Storage::FileSystem::FILE_FLAG_BACKUP_SEMANTICS;
        let root = File::options()
            .read(true)
            .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
            .open(path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if !root.metadata().is_ok_and(|m| m.is_dir()) {
            return Err(format!("{}: expected a directory", path.display()).into());
        }
        root
    };
    let server = Server::http(("127.0.0.1", port.unwrap_or(8000))).map_err(|e| e.to_string())?;
    eprintln!(
        "Serving {} at http://{}/",
        path.display(),
        server.server_addr()
    );
    loop {
        let request = server.recv().map_err(|e| e.to_string())?;
        let response = match request.method() {
            Method::Get | Method::Head => {
                serve(&root, request.url()).unwrap_or_else(|_| Response::empty(404).boxed())
            }
            _ => Response::empty(405)
                .with_header(header("Allow", "GET, HEAD"))
                .boxed(),
        };
        // A disconnected client must not stop subsequent requests.
        let _ = request.respond(response);
    }
}

fn header(name: &str, value: &str) -> Header {
    Header::from_bytes(name, value).expect("ASCII HTTP header")
}

#[cfg(unix)]
fn open(root: &File, path: &Path) -> io::Result<File> {
    let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NONBLOCK | OFlags::NOCTTY;
    #[cfg(target_os = "linux")]
    let file = rustix::fs::openat2(
        root,
        path,
        flags,
        Mode::empty(),
        rustix::fs::ResolveFlags::BENEATH | rustix::fs::ResolveFlags::NO_MAGICLINKS,
    )?;
    // serve() rejects absolute paths and parent components. On macOS deny
    // symlinks in every component during the same directory-relative open.
    #[cfg(target_os = "macos")]
    let file = rustix::fs::openat(root, path, flags | OFlags::NOFOLLOW_ANY, Mode::empty())?;
    Ok(file.into())
}

fn serve(root: &File, url: &str) -> io::Result<ResponseBox> {
    let raw = url.split('?').next().unwrap_or_default();
    let decoded = percent_decode_str(raw)
        .decode_utf8()
        .map_err(|_| io::ErrorKind::InvalidInput)?;
    let Some(relative) = decoded.strip_prefix('/') else {
        return Ok(Response::empty(400).boxed());
    };
    if relative.starts_with('/') || relative.split('/').any(|p| p == "..") {
        return Ok(Response::empty(403).boxed());
    }
    #[cfg(windows)]
    if relative.contains(['\\', ':', '\0']) {
        return Ok(Response::empty(403).boxed());
    }
    let path = Path::new(if relative.is_empty() { "." } else { relative });
    let file = open(root, path)?;
    if !file.metadata()?.is_dir() {
        return send_file(file, path);
    }
    if !raw.ends_with('/') {
        let location = relative
            .split('/')
            .map(|s| percent_encode(s.as_bytes(), NON_ALPHANUMERIC).to_string())
            .collect::<Vec<_>>()
            .join("/");
        return Ok(Response::empty(301)
            .with_header(header("Location", &format!("/{location}/")))
            .boxed());
    }
    let index = path.join("index.html");
    match open(root, &index) {
        Ok(index_file) => return send_file(index_file, &index),
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(e),
    }
    let mut names = list(file)?;
    names.sort();
    let mut html =
        String::from("<!doctype html><meta charset=utf-8><title>Directory listing</title><ul>");
    for name in names {
        let href = percent_encode(name.as_encoded_bytes(), NON_ALPHANUMERIC);
        let label = name
            .to_string_lossy()
            .replace('&', "&amp;")
            .replace('<', "&lt;")
            .replace('>', "&gt;");
        html.push_str(&format!("<li><a href=\"{href}\">{label}</a></li>"));
    }
    html.push_str("</ul>");
    Ok(Response::from_string(html)
        .with_header(header("Content-Type", "text/html; charset=utf-8"))
        .boxed())
}

fn send_file(file: File, path: &Path) -> io::Result<ResponseBox> {
    if !file.metadata()?.is_file() {
        return Err(io::ErrorKind::NotFound.into());
    }
    let mime = match path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or_default()
        .to_ascii_lowercase()
        .as_str()
    {
        "html" | "htm" => "text/html; charset=utf-8",
        "css" => "text/css",
        "js" | "mjs" => "text/javascript",
        "json" => "application/json",
        "txt" | "airr" | "md" => "text/plain; charset=utf-8",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "gif" => "image/gif",
        "webp" => "image/webp",
        "wasm" => "application/wasm",
        "pdf" => "application/pdf",
        _ => "application/octet-stream",
    };
    Ok(Response::from_file(file)
        .with_header(header("Content-Type", mime))
        .boxed())
}

#[cfg(unix)]
fn list(file: File) -> io::Result<Vec<OsString>> {
    use std::os::unix::ffi::OsStringExt;
    let mut names = Vec::new();
    for entry in Dir::new(file)? {
        let entry = entry?;
        let name = entry.file_name().to_bytes();
        if !matches!(name, b"." | b"..") {
            names.push(OsString::from_vec(name.to_vec()));
        }
    }
    Ok(names)
}

#[cfg(windows)]
use windows::{list, open};

#[cfg(windows)]
mod windows {
    use super::*;
    use std::mem::{offset_of, size_of};
    use std::os::windows::{
        ffi::{OsStrExt, OsStringExt},
        fs::MetadataExt,
        io::{AsRawHandle, FromRawHandle},
    };
    use windows_sys::{
        Wdk::{
            Foundation::OBJECT_ATTRIBUTES,
            Storage::FileSystem::{
                FILE_OPEN, FILE_OPEN_REPARSE_POINT, FILE_SYNCHRONOUS_IO_NONALERT, NtCreateFile,
            },
        },
        Win32::{
            Foundation::{
                ERROR_NO_MORE_FILES, OBJ_CASE_INSENSITIVE, OBJ_DONT_REPARSE, RtlNtStatusToDosError,
                UNICODE_STRING,
            },
            Storage::FileSystem::*,
            System::IO::IO_STATUS_BLOCK,
        },
    };

    // Resolve each component from its open parent. A junction or symlink
    // must never redirect a lookup or a directory listing outside the root.
    pub(super) fn open(root: &File, path: &Path) -> io::Result<File> {
        use std::path::Component;
        let mut parent = root.try_clone()?;
        for part in path.components() {
            let name = match part {
                Component::CurDir => continue,
                Component::Normal(name) => name,
                _ => return Err(io::ErrorKind::PermissionDenied.into()),
            };
            let mut wide: Vec<u16> = name.encode_wide().collect();
            let len = u16::try_from(wide.len() * 2).map_err(|_| io::ErrorKind::InvalidInput)?;
            let name = UNICODE_STRING {
                Length: len,
                MaximumLength: len,
                Buffer: wide.as_mut_ptr(),
            };
            let attrs = OBJECT_ATTRIBUTES {
                Length: size_of::<OBJECT_ATTRIBUTES>() as u32,
                RootDirectory: parent.as_raw_handle(),
                ObjectName: &name,
                Attributes: OBJ_CASE_INSENSITIVE | OBJ_DONT_REPARSE,
                ..Default::default()
            };
            let mut handle = std::ptr::null_mut();
            let mut status = IO_STATUS_BLOCK::default();
            // SAFETY: All buffers and the parent handle remain live during
            // this synchronous, read-only open. Success transfers one handle.
            let file = unsafe {
                let code = NtCreateFile(
                    &mut handle,
                    FILE_GENERIC_READ,
                    &attrs,
                    &mut status,
                    std::ptr::null(),
                    0,
                    FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                    FILE_OPEN,
                    FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
                    std::ptr::null(),
                    0,
                );
                if code < 0 {
                    return Err(io::Error::from_raw_os_error(
                        RtlNtStatusToDosError(code) as i32
                    ));
                }
                File::from_raw_handle(handle)
            };
            if file.metadata()?.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                return Err(io::ErrorKind::PermissionDenied.into());
            }
            parent = file;
        }
        Ok(parent)
    }

    pub(super) fn list(file: File) -> io::Result<Vec<OsString>> {
        let mut names = Vec::new();
        let mut class = FileIdBothDirectoryRestartInfo;
        let mut buffer = vec![0u64; 8192];
        loop {
            let size = size_of_val(buffer.as_slice());
            // SAFETY: The directory is open. The initialized buffer is
            // eight-byte aligned and writable for exactly size bytes.
            let ok = unsafe {
                GetFileInformationByHandleEx(
                    file.as_raw_handle(),
                    class,
                    buffer.as_mut_ptr().cast(),
                    size as u32,
                )
            };
            if ok == 0 {
                let error = io::Error::last_os_error();
                if error.raw_os_error() == Some(ERROR_NO_MORE_FILES as i32) {
                    return Ok(names);
                }
                return Err(error);
            }
            class = FileIdBothDirectoryInfo;
            // SAFETY: All bits are valid u16 values. The shared slice is
            // aligned and stays inside the initialized buffer until reuse.
            let mut data =
                unsafe { std::slice::from_raw_parts(buffer.as_ptr().cast::<u16>(), size / 2) };
            loop {
                let invalid = io::ErrorKind::InvalidData;
                let field = |offset: usize| -> io::Result<usize> {
                    let words = data.get(offset / 2..offset / 2 + 2).ok_or(invalid)?;
                    Ok(usize::from(words[0]) | (usize::from(words[1]) << 16))
                };
                let next = field(offset_of!(FILE_ID_BOTH_DIR_INFO, NextEntryOffset))?;
                let len = field(offset_of!(FILE_ID_BOTH_DIR_INFO, FileNameLength))?;
                let start = offset_of!(FILE_ID_BOTH_DIR_INFO, FileName) / 2;
                let name = OsString::from_wide(data.get(start..start + len / 2).ok_or(invalid)?);
                if name != "." && name != ".." {
                    names.push(name);
                }
                if next == 0 {
                    break;
                }
                if !next.is_multiple_of(8) {
                    return Err(invalid.into());
                }
                data = data.get(next / 2..).ok_or(invalid)?;
            }
        }
    }
}
