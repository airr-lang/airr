//! Line-oriented diagnostics on a single input. Only Pending and its
//! structural indexes survive a request. No proof evidence leaves this mode.
use crate::survey::{self, Compatibility};
use airr_proof_ir::{Bundle, BundleOrigins, Module, Pending, Trial};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::fs::{self, File};
use std::io::{self, BufRead, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Deserialize)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
enum Request {
    Compat(Vec<String>),
    Expressions(Vec<String>),
    Impact {
        roots: Vec<String>,
        blockers: Vec<String>,
    },
}

#[derive(Serialize)]
struct Reply {
    ok: bool,
    reused: bool,
    load_ms: u64,
    elapsed_ms: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    source_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    trials: Option<Vec<Trial>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resources: Option<survey::Resources>,
    #[serde(skip_serializing_if = "Option::is_none")]
    impact: Option<Vec<Impact>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    expressions: Option<Vec<usize>>,
}

#[derive(Serialize)]
struct Impact {
    blocker: String,
    roots: usize,
}

// A changed file discards the entire decoded selection. Checking ctime
// as well as mtime catches in-place changes with a restored timestamp.
#[derive(PartialEq, Eq)]
struct Stamp {
    dev: u64,
    ino: u64,
    len: u64,
    modified: (i64, i64),
    changed: (i64, i64),
}

impl Stamp {
    fn new(m: fs::Metadata) -> Result<Self> {
        ensure!(m.is_file(), "expected a regular file");
        Ok(Self {
            dev: m.dev(),
            ino: m.ino(),
            len: m.len(),
            modified: (m.mtime(), m.mtime_nsec()),
            changed: (m.ctime(), m.ctime_nsec()),
        })
    }

    fn read(path: &Path) -> Result<Self> {
        Self::new(fs::metadata(path).with_context(|| path.display().to_string())?)
    }
}

struct Snapshot {
    files: Vec<(PathBuf, Stamp)>,
    selection: Vec<String>,
    digest: Option<String>,
    env: Pending,
    origins: Option<BundleOrigins>,
}

impl Snapshot {
    fn current(&self) -> bool {
        self.files
            .iter()
            .all(|(path, prior)| Stamp::read(path).is_ok_and(|s| s == *prior))
    }

    fn open(
        path: &Path,
        selection: &[String],
        pin: Option<&str>,
        origins: Option<&Path>,
        root_list: Option<&Path>,
    ) -> Result<Self> {
        let mut files = vec![(path.to_owned(), Stamp::read(path)?)];
        for path in origins.into_iter().chain(root_list) {
            files.push((path.to_owned(), Stamp::read(path)?));
        }
        let mut digest = None;
        let env = match path.extension().and_then(|s| s.to_str()) {
            Some("airpi") => {
                let bundle = Bundle::open(path)?;
                for part in bundle.parts(selection)? {
                    let stamp = Stamp::read(&part)?;
                    files.push((part, stamp));
                }
                bundle.load(selection)?
            }
            Some("airp") => Module::open(path)?.load()?,
            _ => {
                let file = File::open(path)?;
                ensure!(
                    Stamp::new(file.metadata()?)? == files[0].1,
                    "source changed before import"
                );
                let (env, hash) = Pending::read_hashed(&file)?;
                ensure!(
                    Stamp::new(file.metadata()?)? == files[0].1,
                    "source changed during import"
                );
                ensure!(pin.is_none_or(|p| p == hash), "source digest mismatch");
                digest = Some(hash);
                env
            }
        };
        let env = env.with_dependency_index();
        let env = if let Some(list) = root_list {
            env.into_diagnostic_closure(&fs::read_to_string(list)?)?
        } else {
            env
        };
        let snapshot = Self {
            files,
            selection: selection.to_vec(),
            digest,
            env,
            origins: origins.map(BundleOrigins::open).transpose()?,
        };
        ensure!(snapshot.current(), "input changed during import");
        Ok(snapshot)
    }
}

struct Input<'a> {
    path: &'a str,
    pin: Option<&'a str>,
    origins: Option<&'a Path>,
    root_list: Option<&'a Path>,
    snapshot: Option<Snapshot>,
}

impl Input<'_> {
    fn request(&mut self, request: Request) -> Result<Reply> {
        let start = Instant::now();
        let compat = match &request {
            Request::Compat(args) => Some(Compatibility::parse(self.path, args)?),
            Request::Expressions(roots) => {
                ensure!(
                    self.origins.is_some(),
                    "expressions requires --origins FILE"
                );
                ensure!(!roots.is_empty(), "expected roots");
                None
            }
            Request::Impact { roots, blockers } => {
                ensure!(
                    !roots.is_empty() && !blockers.is_empty(),
                    "expected roots and blockers"
                );
                None
            }
        };
        let path = Path::new(self.path);
        // Only a bundle index has a root-dependent visibility boundary.
        // Never answer a narrower request from a previous superset.
        let selection = if path.extension().is_some_and(|s| s == "airpi") {
            match &request {
                Request::Compat(_) => compat.as_ref().unwrap().selection(),
                Request::Impact { roots, .. } | Request::Expressions(roots) => roots,
            }
        } else {
            &[][..]
        };
        let reused = self
            .snapshot
            .as_ref()
            .is_some_and(|s| s.selection == selection && s.current());
        if !reused {
            self.snapshot = None;
            self.snapshot = Some(Snapshot::open(
                path,
                selection,
                self.pin,
                self.origins,
                self.root_list,
            )?);
        }
        let input = self.snapshot.as_ref().unwrap();
        let mut reply = Reply {
            ok: true,
            reused,
            load_ms: start.elapsed().as_millis() as u64,
            elapsed_ms: 0,
            source_sha256: input.digest.clone(),
            trials: None,
            impact: None,
            expressions: None,
            resources: None,
        };
        if let Some(compat) = compat {
            let mut rows = vec![];
            reply.ok = compat.run(&input.env, |row| {
                rows.push(row);
                Ok(())
            })? == 0;
            reply.trials = Some(rows);
            if compat.resources {
                reply.resources = Some(survey::resources(start, false));
            }
        } else if let Request::Expressions(roots) = request {
            let origins = input.origins.as_ref().context("missing origin table")?;
            reply.expressions = Some(origins.expression_counts(&input.env, &roots)?);
        } else if let Request::Impact { roots, blockers } = request {
            let counts = input.env.dependency_counts(&roots, &blockers)?;
            reply.impact = Some(
                blockers
                    .into_iter()
                    .zip(counts)
                    .map(|(blocker, roots)| Impact { blocker, roots })
                    .collect(),
            );
        }
        if !input.current() {
            self.snapshot = None;
            anyhow::bail!("input changed during request");
        }
        reply.elapsed_ms = start.elapsed().as_millis() as u64;
        Ok(reply)
    }
}

pub(super) fn run(path: &str, options: &[String]) -> Result<()> {
    let mut pin = None;
    let mut origins = None;
    let mut root_list = None;
    for pair in options.chunks(2) {
        match pair {
            [flag, hash] if flag == "--sha256" && pin.is_none() => {
                ensure!(
                    hash.len() == 64
                        && hash
                            .bytes()
                            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()),
                    "expected lowercase SHA-256"
                );
                pin = Some(hash.as_str());
            }
            [flag, file] if flag == "--origins" && origins.is_none() => {
                origins = Some(Path::new(file));
            }
            [flag, file] if flag == "--root-list" && root_list.is_none() => {
                root_list = Some(Path::new(file));
            }
            _ => anyhow::bail!(
                "expected --resident FILE [--sha256 DIGEST] [--origins FILE] [--root-list FILE]"
            ),
        }
    }
    if matches!(
        Path::new(path).extension().and_then(|s| s.to_str()),
        Some("airpi" | "airp")
    ) {
        ensure!(pin.is_none(), "--sha256 requires a raw export");
        ensure!(origins.is_none(), "--origins requires a raw export");
        ensure!(root_list.is_none(), "--root-list requires a raw export");
    }
    let executable = std::env::current_exe()?;
    let tool = Stamp::read(&executable)?;
    let mut input = Input {
        path,
        pin,
        origins,
        root_list,
        snapshot: None,
    };
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let line = line?;
        ensure!(
            Stamp::read(&executable)? == tool,
            "tool changed, restart the resident process"
        );
        let result = serde_json::from_str(&line)
            .context("invalid diagnostic request")
            .and_then(|r| input.request(r));
        ensure!(
            Stamp::read(&executable)? == tool,
            "tool changed, restart the resident process"
        );
        match result {
            Ok(reply) => serde_json::to_writer(&mut out, &reply)?,
            Err(error) => serde_json::to_writer(
                &mut out,
                &serde_json::json!({
                    "ok": false, "error": format!("{error:#}")
                }),
            )?,
        }
        writeln!(out)?;
        out.flush()?;
    }
    Ok(())
}
