use super::format_source;
use crate::CommandError;
use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

const HELP: &str = "Usage: airr fmt [--check] [FILE|DIRECTORY ...]
       airr fmt --stdout FILE
       airr fmt [--check] -
Format files in place. Directories default to . and include non-ignored .airr files.
Use - to read stdin and write stdout, or --stdout to preview one file.
--check lists files that need formatting and exits with status 1 without writing.";

fn sources(path: &Path, files: &mut BTreeSet<PathBuf>) -> Result<(), String> {
    let kind = path
        .symlink_metadata()
        .map_err(|e| format!("{}: {e}", path.display()))?
        .file_type();
    if kind.is_file()
        && (path.extension().is_some_and(|s| s == "airr")
            || path.file_name().is_some_and(|s| s == ".airrrc"))
    {
        files.insert(path.to_owned());
    } else if kind.is_dir() {
        let mut walk = ignore::WalkBuilder::new(path);
        walk.require_git(false).filter_entry(|e| {
            e.depth() == 0 || !matches!(e.file_name().to_str(), Some("target" | "node_modules"))
        });
        for entry in walk.build() {
            let entry = entry.map_err(|e| e.to_string())?;
            if entry.file_type().is_some_and(|t| t.is_file())
                && entry.path().extension().is_some_and(|s| s == "airr")
            {
                files.insert(entry.into_path());
            }
        }
    } else {
        return Err(format!(
            "{}: expected a regular AirR file or directory",
            path.display()
        ));
    }
    Ok(())
}

fn replace(path: &Path, text: &str) -> io::Result<()> {
    let permissions = path.metadata()?.permissions();
    if permissions.readonly() {
        return Err(io::Error::from(io::ErrorKind::PermissionDenied));
    }
    let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
    tmp.write_all(text.as_bytes())?;
    tmp.as_file().set_permissions(permissions)?;
    tmp.persist(path)?;
    Ok(())
}

pub(crate) fn command(args: &[OsString]) -> Result<ExitCode, CommandError> {
    use CommandError::Usage;
    let mut check = false;
    let mut stdout = false;
    let mut paths = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("-h" | "--help") => {
                println!("{HELP}");
                return Ok(ExitCode::SUCCESS);
            }
            Some("--check") => check = true,
            Some("--stdout") => stdout = true,
            Some("--") => {
                paths.extend(args.map(Path::new));
                break;
            }
            Some(s) if s != "-" && s.starts_with('-') => {
                return Err(Usage(format!("unknown option {s}\n{HELP}")));
            }
            _ => paths.push(Path::new(arg)),
        }
    }
    let stdin = paths.contains(&Path::new("-"));
    if (stdin || stdout) && paths.len() != 1 {
        return Err(Usage(HELP.into()));
    }
    if stdout && (check || paths[0].is_dir()) {
        return Err(Usage(HELP.into()));
    }
    let mut files = BTreeSet::new();
    if stdin {
        files.insert(PathBuf::from("-"));
    } else {
        if paths.is_empty() {
            paths.push(Path::new("."));
        }
        for path in paths {
            sources(path, &mut files)?;
        }
    }

    // Validate the entire batch before replacing the first file.
    let mut changes = Vec::new();
    let mut failed = false;
    for path in files {
        let name = if stdin {
            "<stdin>".into()
        } else {
            path.to_string_lossy()
        };
        let source = if stdin {
            let mut input = String::new();
            io::stdin().read_to_string(&mut input).map(|_| input)
        } else {
            fs::read_to_string(&path)
        }
        .map_err(|e| format!("{name}: {e}"))?;
        let edit = match format_source(&source, "    ", None) {
            Ok(edit) => edit,
            Err(error) => {
                eprintln!("{}", error.at(&name));
                failed = true;
                continue;
            }
        };
        if check {
            if edit.is_some() {
                println!("{name}");
                failed = true;
            }
        } else if stdin || stdout {
            let text = edit.as_ref().map_or(source.as_str(), |e| &e.text);
            io::stdout()
                .write_all(text.as_bytes())
                .map_err(|e| e.to_string())?;
        } else if let Some(edit) = edit {
            debug_assert_eq!(edit.range, 0..source.len());
            changes.push((path, edit.text));
        }
    }
    if failed {
        return Ok(ExitCode::FAILURE);
    }
    for (path, text) in changes {
        replace(&path, &text).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(ExitCode::SUCCESS)
}
