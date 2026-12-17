//! Single-file operations and environment queries for std.python.shutil.
#[cfg(unix)]
use rustix::fs::{Access, access, statvfs};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::{env, fs, io};

fn destination(src: &Path, dst: &Path) -> PathBuf {
    if dst.is_dir()
        && let Some(file) = src.file_name()
    {
        dst.join(file)
    } else {
        dst.to_owned()
    }
}

#[cfg(windows)]
fn identical(a: &Path, b: &Path) -> io::Result<bool> {
    use std::os::windows::fs::OpenOptionsExt;
    use windows_sys::Win32::Storage::FileSystem::FILE_FLAG_OPEN_REPARSE_POINT;
    let id = |path| {
        crate::file_id(
            &fs::File::options()
                .access_mode(0)
                .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
                .open(path)?,
        )
    };
    Ok(id(a)? == id(b)?)
}

#[cfg(unix)]
fn identical(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    a.dev() == b.dev() && a.ino() == b.ino()
}

fn copy_to(src: &Path, dst: &Path, permissions: bool) -> io::Result<()> {
    // Check open descriptors before truncating, including hard links and
    // symlinks to the source. Never wait for a peer on a named pipe.
    let mut options = fs::File::options();
    #[cfg(unix)]
    options.custom_flags(rustix::fs::OFlags::NONBLOCK.bits() as i32);
    let mut input = options.read(true).open(src)?;
    let source = input.metadata()?;
    if !source.is_file() {
        return Err(io::Error::other("expected a regular source file"));
    }
    let mut output = options
        .read(false)
        .write(true)
        .create(true)
        .truncate(false)
        .open(dst)?;
    let target = output.metadata()?;
    if !target.is_file() {
        return Err(io::Error::other("expected a regular destination file"));
    }
    if crate::file_id(&input)? == crate::file_id(&output)? {
        return Err(io::Error::other("source and destination are the same file"));
    }
    output.set_len(0)?;
    io::copy(&mut input, &mut output)?;
    if permissions {
        output.set_permissions(source.permissions())?;
    }
    Ok(())
}

pub fn copy(src: &str, dst: &str, permissions: bool) -> Result<String, String> {
    let source = Path::new(src);
    let target = if permissions {
        destination(source, Path::new(dst))
    } else {
        PathBuf::from(dst)
    };
    copy_to(source, &target, permissions)
        .map_err(|e| format!("{src} -> {}: {e}", target.display()))?;
    Ok(target.to_string_lossy().into_owned())
}

pub fn move_file(src: &str, dst: &str) -> Result<String, String> {
    let source = Path::new(src);
    let target = destination(source, Path::new(dst));
    let error = |e: io::Error| format!("{src} -> {}: {e}", target.display());
    let info = fs::symlink_metadata(source).map_err(error)?;
    if !(info.is_file() || info.is_symlink()) {
        return Err(format!("{src}: expected a single file or symbolic link"));
    }
    if let Ok(_existing) = fs::symlink_metadata(&target) {
        if target != Path::new(dst) {
            return Err(format!("{} already exists", target.display()));
        }
        #[cfg(unix)]
        let same = identical(&info, &_existing);
        #[cfg(windows)]
        let same = identical(source, &target).map_err(error)?;
        if same {
            return Err("source and destination are the same file".into());
        }
    }
    match fs::rename(source, &target) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::CrossesDevices => {
            // Publish a complete copy on the target filesystem before unlinking
            // the source. Never follow an existing destination symlink.
            let parent = target
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let staging = tempfile::tempdir_in(parent).map_err(error)?;
            let staged = staging.path().join("item");
            if info.is_symlink() {
                #[cfg(unix)]
                use std::os::unix::fs::symlink;
                #[cfg(windows)]
                use std::os::windows::fs::symlink_file as symlink;
                symlink(fs::read_link(source).map_err(error)?, &staged).map_err(error)?;
            } else {
                copy_to(source, &staged, true).map_err(error)?;
            }
            fs::rename(staged, &target).map_err(error)?;
            fs::remove_file(source).map_err(error)?;
        }
        Err(e) => return Err(error(e)),
    }
    Ok(target.to_string_lossy().into_owned())
}

#[cfg(windows)]
pub fn which(cmd: &str) -> Result<Option<String>, String> {
    let path = env::var_os("PATH").unwrap_or_default();
    let extensions = env::var("PATHEXT").unwrap_or_else(|_| ".COM;.EXE;.BAT;.CMD".into());
    let dirs = if cmd.contains(['/', '\\', ':']) {
        vec![PathBuf::new()]
    } else {
        env::split_paths(&path)
            .filter(|p| !p.as_os_str().is_empty())
            .collect()
    };
    for dir in dirs {
        for ext in std::iter::once("").chain(extensions.split(';')) {
            let path = dir.join(format!("{cmd}{ext}"));
            if path.is_file() {
                return path
                    .into_os_string()
                    .into_string()
                    .map(Some)
                    .map_err(|_| "executable path is not UTF-8".into());
            }
        }
    }
    Ok(None)
}

#[cfg(unix)]
pub fn which(cmd: &str) -> Result<Option<String>, String> {
    let executable = |path: &Path| path.is_file() && access(path, Access::EXEC_OK).is_ok();
    if cmd.contains('/') {
        return Ok(executable(Path::new(cmd)).then(|| cmd.to_owned()));
    }
    let paths = env::var_os("PATH").unwrap_or_else(|| "/bin:/usr/bin".into());
    if paths.is_empty() {
        return Ok(None);
    }
    for dir in env::split_paths(&paths) {
        let path = dir.join(cmd);
        if executable(&path) {
            return path
                .into_os_string()
                .into_string()
                .map(Some)
                .map_err(|_| "executable path is not UTF-8".into());
        }
    }
    Ok(None)
}

#[cfg(windows)]
pub fn disk_usage(path: &str) -> Result<(i64, i64, i64), String> {
    use std::os::windows::ffi::OsStrExt;
    use windows_sys::Win32::Storage::FileSystem::GetDiskFreeSpaceExW;
    let full = fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
    let dir = if full.is_dir() {
        &full
    } else {
        full.parent().ok_or("missing directory")?
    };
    let wide: Vec<u16> = dir.as_os_str().encode_wide().chain([0]).collect();
    let (mut available, mut total, mut free) = (0, 0, 0);
    // SAFETY: The directory is nul-terminated and the outputs are disjoint.
    if unsafe { GetDiskFreeSpaceExW(wide.as_ptr(), &mut available, &mut total, &mut free) } == 0 {
        return Err(format!("{path}: {}", io::Error::last_os_error()));
    }
    let bytes = |n| i64::try_from(n).map_err(|_| "disk size exceeds i64");
    Ok((
        bytes(total)?,
        bytes(total.saturating_sub(free))?,
        bytes(available)?,
    ))
}

#[cfg(unix)]
pub fn disk_usage(path: &str) -> Result<(i64, i64, i64), String> {
    let s = statvfs(path).map_err(|e| format!("{path}: {e}"))?;
    let bytes = |n: u64| {
        n.checked_mul(s.f_frsize)
            .and_then(|b| i64::try_from(b).ok())
            .ok_or("disk size exceeds i64")
    };
    let used = s
        .f_blocks
        .checked_sub(s.f_bfree)
        .ok_or("invalid free block count")?;
    Ok((bytes(s.f_blocks)?, bytes(used)?, bytes(s.f_bavail)?))
}

#[cfg(windows)]
fn terminal_size() -> Option<(u16, u16)> {
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::System::Console::{
        CONSOLE_SCREEN_BUFFER_INFO, GetConsoleScreenBufferInfo,
    };
    let console = fs::File::open("CONOUT$").ok()?;
    let mut info = CONSOLE_SCREEN_BUFFER_INFO::default();
    // SAFETY: console is open and info is writable during this call.
    if unsafe { GetConsoleScreenBufferInfo(console.as_raw_handle(), &mut info) } == 0 {
        return None;
    }
    let rect = info.srWindow;
    Some((
        (rect.Right - rect.Left + 1) as u16,
        (rect.Bottom - rect.Top + 1) as u16,
    ))
}

#[cfg(unix)]
fn terminal_size() -> Option<(u16, u16)> {
    use rustix::termios::tcgetwinsize;
    let size = tcgetwinsize(io::stdout()).ok().or_else(|| {
        // The REPL worker redirects stdout to a capture file, but the
        // terminal session still has a controlling tty.
        if !cfg!(feature = "repl") {
            return None;
        }
        tcgetwinsize(fs::File::open("/dev/tty").ok()?).ok()
    });
    size.map(|s| (s.ws_col, s.ws_row))
}

pub fn get_terminal_size() -> (i64, i64) {
    let size = terminal_size();
    let dimension = |key: &str, measured: Option<u16>, fallback| {
        env::var(key)
            .ok()
            .and_then(|s| s.trim().parse::<i64>().ok())
            .filter(|n| *n > 0)
            .or_else(|| measured.filter(|&n| n != 0).map(i64::from))
            .unwrap_or(fallback)
    };
    (
        dimension("COLUMNS", size.map(|s| s.0), 80),
        dimension("LINES", size.map(|s| s.1), 24),
    )
}
