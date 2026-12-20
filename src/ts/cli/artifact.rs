//! Inspect staged build products before replacing a previous successful build.
use super::{Module, Path, fs, invoke, io_error, parent};
use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, utf8_percent_encode};
use regex::bytes::Regex;
use std::{collections::BTreeSet, env, io::Read};

const CHUNK: usize = 128 * 1024;
const URI_COMPONENT: AsciiSet = NON_ALPHANUMERIC
    .remove(b'.')
    .remove(b'_')
    .remove(b'-')
    .remove(b'~');

// Match the spellings used in source, JSON and URLs without decoding the
// entire executable. A URL may encode a slash as either %2F or %2f.
fn spellings(path: &str, roots: &mut BTreeSet<String>) {
    let json = super::quote(path);
    let escaped = &json[1..json.len() - 1];
    roots.insert(path.to_owned());
    roots.insert(escaped.to_owned());
    roots.insert(escaped.replace('/', r"\/"));
    roots.insert(escaped.replace('/', r"\\/"));
    let encoded = utf8_percent_encode(path, &URI_COMPONENT).to_string();
    roots.insert(encoded.replace("%2F", "/"));
    roots.insert(encoded.replace("%2F", "%2f"));
    #[cfg(windows)]
    {
        roots.insert(path.replace(' ', "%20"));
        roots.insert(encoded.replace("%2F", "/").replace("%3A", ":"));
    }
    roots.insert(encoded);
}

pub(super) struct LocalPaths {
    pattern: Regex,
    overlap: usize,
}

impl LocalPaths {
    pub(super) fn new(file: &Path, dir: &Path, product: &Module) -> Result<Self, String> {
        let mut roots = BTreeSet::new();
        let mut add = |path: &Path| {
            // System roots such as /tmp and /root occur in Bun itself.
            if path.is_absolute() && path.ancestors().count() > 2 {
                let path = path.to_string_lossy();
                spellings(&path, &mut roots);
                #[cfg(windows)]
                {
                    // Canonical Windows paths may use a verbatim prefix, while
                    // JS paths and file URLs use normal drive or UNC paths.
                    let native = path.strip_prefix(r"\\?\").unwrap_or(&path);
                    let native = match native.strip_prefix(r"UNC\") {
                        Some(unc) => format!(r"\\{unc}"),
                        None => native.to_owned(),
                    };
                    spellings(&native, &mut roots);
                    spellings(&native.replace('\\', "/"), &mut roots);
                }
            }
        };
        if let Some(home) = env::var_os("HOME") {
            add(Path::new(&home));
        }
        add(&env::current_dir().map_err(io_error)?);
        add(&dir.canonicalize().map_err(io_error)?);
        for input in std::iter::once(file).chain(product.imports.iter().map(|i| i.module.as_path()))
        {
            let path = input.canonicalize().map_err(io_error)?;
            let root = parent(&path);
            add(root);
            // Bun can embed real dependency paths even when the adapter only
            // mentions a bare package name.
            if let Some(packages) = super::node_modules(root) {
                add(&packages.canonicalize().map_err(io_error)?);
            }
        }
        Self::from_roots(roots)
    }

    fn from_roots(roots: BTreeSet<String>) -> Result<Self, String> {
        // A path may be preceded by ../ or Bun's virtual filesystem prefix.
        // Require a component boundary to avoid matching longer names.
        // An encoded slash can straddle two chunks after the prefix.
        let overlap = roots.iter().map(String::len).max().unwrap_or(0) + 2;
        let alternatives = roots
            .iter()
            .map(|s| regex::escape(s))
            .collect::<Vec<_>>()
            .join("|");
        let pattern = if roots.is_empty() {
            r"[^\s\S]".to_owned()
        } else {
            let flags = if cfg!(windows) { "(?i)" } else { "" };
            format!(r#"{flags}(?:{alternatives})(?-u:[/\\\x00\s"'`?#]|%2[Ff]|%5[Cc])"#)
        };
        Ok(Self {
            pattern: Regex::new(&pattern).map_err(|e| e.to_string())?,
            overlap,
        })
    }

    pub(super) fn check(&self, name: &str, bytes: &[u8]) -> Result<(), String> {
        if self.pattern.is_match(bytes) {
            return Err(format!(
                "refusing to publish {name}: contains a local build path"
            ));
        }
        Ok(())
    }

    pub(super) fn check_file(&self, dir: &Path, name: &str) -> Result<(), String> {
        let mut file = fs::File::open(dir.join(name)).map_err(io_error)?;
        let mut buffer = vec![0; CHUNK + self.overlap];
        let mut kept = 0;
        loop {
            let read = file.read(&mut buffer[kept..]).map_err(io_error)?;
            let size = kept + read;
            if read == 0 {
                buffer[size] = 0;
                return self.check(name, &buffer[..=size]);
            }
            self.check(name, &buffer[..size])?;
            kept = self.overlap.min(size);
            buffer.copy_within(size - kept..size, 0);
        }
    }
}

// Bun rewrites whitespace and key ordering in package.json. Compare its
// parsed value and require byte-for-byte equality for both code files.
pub(super) fn verify_package(dir: &Path) -> Result<(), String> {
    const VERIFY: &str = r#"
function reject(reason) {
    console.error("refusing to publish npm archive: " + reason);
    process.exit(1);
}
const files = await new Bun.Archive(await Bun.file("package.tgz").arrayBuffer()).files();
const expected = ["index.d.ts", "index.js", "package.json"];
if (!Bun.deepEquals([...files.keys()].sort(), expected.map(name => "package/" + name))) {
    reject("unexpected file list");
}
for (const name of expected) {
    const read = file => name === "package.json" ? file.json() : file.bytes();
    const packed = await read(files.get("package/" + name));
    const staged = await read(Bun.file(name));
    if (!Bun.deepEquals(packed, staged)) reject("npm pack changed " + name);
}
"#;
    invoke(dir, &["--eval", VERIFY])
}
