use std::collections::BTreeSet;
#[cfg(feature = "compiler")]
use std::{borrow::Cow, ffi::OsString};

#[cfg(feature = "compiler")]
mod proof;
mod target;
#[cfg(feature = "compiler")]
pub(crate) use target::triple;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum VcMode {
    #[default]
    Z3WithoutNative,
    Native,
    Smt,
    Z3Only,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum RewriteMode {
    #[cfg(feature = "compiler")]
    Direct,
    #[default]
    Known,
    Search,
}

#[cfg(feature = "compiler")]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ReadAction {
    Export,
    Lean,
    ProofIr,
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ReadRequest {
    #[cfg(feature = "compiler")]
    pub action: ReadAction,
    pub function: String,
    pub operation: usize,
    #[cfg(feature = "compiler")]
    pub file: std::path::PathBuf,
}

#[cfg(feature = "compiler")]
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ProofRequest {
    pub action: ReadAction,
    pub name: String,
    pub file: std::path::PathBuf,
}

// A clone of a command observes the same cancellation source. The current
// flag value must never affect configuration equality or cache selection.
#[cfg(feature = "compiler")]
#[derive(Clone)]
pub(crate) struct ProofCancellation(pub std::sync::Arc<std::sync::atomic::AtomicBool>);

#[cfg(feature = "compiler")]
impl PartialEq for ProofCancellation {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

#[cfg(feature = "compiler")]
impl Eq for ProofCancellation {}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Runtime {
    #[default]
    Native,
    #[cfg(feature = "ts")]
    Portable,
    #[cfg(all(feature = "compiler", feature = "ts"))]
    Bun,
    #[cfg(feature = "ts")]
    Browser,
}

impl Runtime {
    fn name(self) -> &'static str {
        match self {
            Self::Native => "native",
            #[cfg(feature = "ts")]
            Self::Portable => "portable",
            #[cfg(all(feature = "compiler", feature = "ts"))]
            Self::Bun => "bun",
            #[cfg(feature = "ts")]
            Self::Browser => "browser",
        }
    }
}

#[cfg(feature = "compiler")]
#[derive(Clone, Copy, Default)]
pub(crate) struct Profiles {
    dev: Option<bool>,
    release: Option<bool>,
}

#[cfg(feature = "compiler")]
impl Profiles {
    pub(crate) fn read(table: &toml::Table) -> Result<Self, String> {
        let Some(profiles) = table.get("profile") else {
            return Ok(Self::default());
        };
        let profiles = profiles.as_table().ok_or("profile must be a table")?;
        let read = |name: &str| {
            let Some(profile) = profiles.get(name) else {
                return Ok(None);
            };
            let profile = profile
                .as_table()
                .ok_or_else(|| format!("profile.{name} must be a table"))?;
            profile
                .get("debug-assertions")
                .map(|value| {
                    value.as_bool().ok_or_else(|| {
                        format!("profile.{name}.debug-assertions must be a boolean")
                    })
                })
                .transpose()
        };
        Ok(Self {
            dev: read("dev")?,
            release: read("release")?,
        })
    }

    pub(crate) fn apply(self, mut cfg: Cow<'_, Cfg>) -> Cow<'_, Cfg> {
        let value = if cfg.release() { self.release } else { self.dev };
        if let Some(value) = value && value != cfg.debug_assertions() {
            cfg.to_mut().debug_assertions = Some(value);
        }
        cfg
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
pub struct Cfg {
    pub(crate) runtime: Runtime,
    #[cfg(feature = "cpp-codegen")]
    pub(crate) cpp: bool,
    #[cfg(feature = "cpp-codegen")]
    pub(crate) cpp_debug: bool,
    build_release: Option<bool>,
    debug_assertions: Option<bool>,
    #[cfg(feature = "compiler")]
    pub(crate) server: crate::server::Mode,
    #[cfg(feature = "compiler")]
    pub(crate) preview: crate::plan::Preview,
    pub(crate) single_file: bool,
    pub(crate) resident: bool,
    pub(crate) offline: bool,
    pub(crate) editor: bool,
    pub(crate) jsonl: bool,
    pub(crate) sync_after_launch: bool,
    pub(crate) vc: VcMode,
    pub(crate) vc_output: Option<std::path::PathBuf>,
    pub(crate) vc_input: Option<std::path::PathBuf>,
    pub(crate) reuse_vc: bool,
    pub(crate) reuse_goals: bool,
    pub(crate) vc_profile: bool,
    pub(crate) contract_file: Option<std::path::PathBuf>,
    pub(crate) editable: Option<String>,
    pub(crate) validator: Option<std::path::PathBuf>,
    pub(crate) read_request: Option<ReadRequest>,
    #[cfg(feature = "compiler")]
    pub(crate) proof_request: Option<ProofRequest>,
    pub(crate) vc_report: bool,
    pub(crate) resource_report: bool,
    pub(crate) prefix_rewrites: bool,
    pub(crate) rewrite_mode: RewriteMode,
    pub(crate) explain_rewrites: bool,
    pub(crate) passes: Vec<String>,
    pub(crate) plugin_syntax: std::collections::BTreeMap<String, String>,
    pub(crate) offload: Option<String>,
    pub(crate) proof_report: bool,
    pub(crate) proof_workers: std::collections::BTreeMap<(String, String), std::path::PathBuf>,
    #[cfg(feature = "compiler")]
    pub(crate) proof_cancel: Option<ProofCancellation>,
    pub(crate) proof_policy: Option<airr_proof_ir::AxiomPolicy>,
    proof_depth: Option<usize>,
    proof_memory: Option<usize>,
    pub(crate) vc_trace: bool,
    pub(crate) skip_panic_check: bool,
    pub(crate) compact: Option<bool>,
    custom: BTreeSet<(String, Option<String>)>,
}

impl Cfg {
    pub(crate) fn planned(&self, owner: usize, f: &crate::parser::Function<'_>) -> bool {
        #[cfg(feature = "compiler")]
        return self.preview.planned(owner, f);
        #[cfg(not(feature = "compiler"))]
        {
            let _ = (owner, f);
            false
        }
    }

    pub(crate) fn single_file() -> Self {
        Self {
            single_file: true,
            offline: true,
            jsonl: true,
            vc: VcMode::Native,
            ..Self::default()
        }
    }

    pub(crate) fn collect_hints(&self) -> bool {
        cfg!(feature = "analysis") && self.editor && !self.is_build()
    }

    pub(crate) fn release(&self) -> bool {
        self.build_release == Some(true)
    }

    pub(crate) fn is_build(&self) -> bool {
        self.build_release.is_some()
    }

    pub(crate) fn is_ts(&self) -> bool {
        self.runtime != Runtime::Native
    }

    #[cfg(any(feature = "ts", feature = "cpp-codegen"))]
    pub(crate) fn keep_binding_names(&self) -> bool {
        #[cfg(feature = "cpp-codegen")]
        if self.cpp_debug {
            return true;
        }
        self.is_ts()
    }

    pub(crate) fn debug_assertions(&self) -> bool {
        self.debug_assertions.unwrap_or(cfg!(debug_assertions))
    }

    pub fn enabled(&self, key: &str, value: Option<&str>, testing: bool) -> bool {
        match (key, value) {
            ("test", None) => testing,
            ("debug_assertions", None) => self.debug_assertions(),
            #[cfg(feature = "cpp-codegen")]
            ("target_backend", Some(v)) if self.cpp => v == "cpp",
            ("target_backend", Some(v)) => v == if self.is_ts() { "ts" } else { "rust" },
            ("target_runtime", Some(v)) => v == self.runtime.name(),
            ("target_pointer_width", Some(v)) if self.is_ts() => v == "64",
            _ => {
                (!self.is_ts() && target::enabled(key, value))
                    || self
                        .custom
                        .iter()
                        .any(|(k, v)| k == key && v.as_deref() == value)
            }
        }
    }
}

#[cfg(feature = "compiler")]
impl Cfg {
    #[cfg(feature = "analysis")]
    pub(crate) fn editor() -> Self {
        Self { offline: true, editor: true, ..Self::default() }
    }

    pub(crate) fn proof_option(
        &mut self,
        flag: &std::ffi::OsStr,
        file: &std::ffi::OsStr,
        names: Option<&std::ffi::OsStr>,
    ) -> Result<(), String> {
        if flag == "--lean-validator" {
            if self.validator.is_some() {
                return Err("select one Lean validator".into());
            }
            self.validator = Some(file.into());
        } else {
            if self.contract_file.is_some() {
                return Err("select one contract input or output".into());
            }
            if let Some(names) = names {
                self.editable = Some(names.to_str().ok_or("expected function names")?.to_owned());
            }
            self.contract_file = Some(file.into());
        }
        Ok(())
    }

    pub(crate) fn vc_archive(
        &mut self,
        flag: &std::ffi::OsStr,
        file: &std::ffi::OsStr,
    ) -> Result<(), String> {
        let strict = self.vc_input.is_some() && !self.reuse_vc;
        if flag == "--emit-vc" {
            if self.vc_output.is_some() || strict {
                return Err("select one VC input or output".into());
            }
            self.vc_output = Some(file.into());
        } else {
            let reuse = flag == "--reuse-vc" || flag == "--reuse-goals";
            if self.vc_input.is_some() || (!reuse && self.vc_output.is_some()) {
                return Err("select one VC input or output".into());
            }
            self.reuse_vc = reuse;
            self.reuse_goals = flag == "--reuse-goals";
            self.vc_input = Some(file.into());
        }
        Ok(())
    }

    pub(crate) fn select_evidence(
        &mut self,
        flag: &std::ffi::OsStr,
        site: &std::ffi::OsStr,
        file: &std::ffi::OsStr,
    ) -> Result<(), String> {
        let site = site.to_str().ok_or("expected a proof name or FUNC:OP")?;
        if self.read_request.is_some() || self.proof_request.is_some() {
            return Err("select one proof or read operation".into());
        }
        let action = if flag == "--emit-lean" {
            ReadAction::Export
        } else if flag == "--use-lean" {
            ReadAction::Lean
        } else {
            ReadAction::ProofIr
        };
        let Some((function, id)) = site.rsplit_once(':') else {
            if site.is_empty() || !site.chars().all(|c| c.is_alphanumeric() || c == '_') {
                return Err("expected a proof name or FUNC:OP".into());
            }
            self.proof_request = Some(ProofRequest {
                action,
                name: site.into(),
                file: file.into(),
            });
            return Ok(());
        };
        if function.is_empty() {
            return Err("expected FUNC:OP for one read".into());
        }
        self.read_request = Some(ReadRequest {
            action,
            function: function.into(),
            file: file.into(),
            operation: id.parse().map_err(|_| "expected numeric operation id")?,
        });
        Ok(())
    }

    pub(crate) fn validate_read(&mut self) -> Result<(), String> {
        if let Some(request) = &self.proof_request {
            if self.contract_file.is_some() && request.action == ReadAction::Export {
                return Err("write contract and evidence in separate steps".into());
            }
            if let Some(out) = &self.vc_output
                && (request.action == ReadAction::Export
                    || *out == request.file
                    || out
                        .canonicalize()
                        .is_ok_and(|p| Some(p) == request.file.canonicalize().ok()))
            {
                return Err(
                    "write VC archive and Lean evidence to distinct files in separate steps".into(),
                );
            }
        }
        if self.validator.is_some() || self.contract_file.is_some() {
            if !matches!(self.vc, VcMode::Z3WithoutNative | VcMode::Native) || self.skip_panic_check {
                return Err("protected checks require native verification and panic checks".into());
            }
            self.vc = VcMode::Native;
        }
        if let Some(file) = &self.contract_file {
            if self
                .read_request
                .as_ref()
                .is_some_and(|r| r.action == ReadAction::Export)
                || self.vc_output.as_ref().is_some_and(|out| {
                    self.editable.is_some()
                        || out == file
                        || out
                            .canonicalize()
                            .is_ok_and(|p| Some(p) == file.canonicalize().ok())
                })
            {
                return Err(
                    "write contract and evidence to distinct files in separate steps".into(),
                );
            }
        }
        if self.vc_profile || self.validator.is_some() {
            self.vc_report = true;
        }
        let Some(request) = &self.read_request else {
            return Ok(());
        };
        if self.vc_input.is_some() || !matches!(self.vc, VcMode::Z3WithoutNative | VcMode::Native) {
            return Err(
                "a selected read requires native verification without --replay-vc or --reuse-vc"
                    .into(),
            );
        }
        if let Some(output) = &self.vc_output
            && (request.action == ReadAction::Export
                || output == &request.file
                || output
                    .canonicalize()
                    .is_ok_and(|p| Some(p) == request.file.canonicalize().ok()))
        {
            return Err("use a distinct --emit-vc path when importing a read proof".into());
        }
        self.vc = VcMode::Native;
        self.vc_report = true;
        Ok(())
    }

    pub(crate) fn set_proof_policy(&mut self, value: &str) -> Result<(), String> {
        if self.proof_policy.is_some() {
            return Err("duplicate --proof-axioms".into());
        }
        self.proof_policy = Some(value.parse()?);
        self.proof_report = true;
        Ok(())
    }

    // The operator supplies a trusted executable built from Validator.lean.
    // Never execute a path or arguments from the evidence archive.
    pub(crate) fn validate_plan(&self, kind: &str, values: &[i64]) -> Result<(), String> {
        let Some(path) = &self.validator else {
            return Ok(());
        };
        let exe = path
            .canonicalize()
            .map_err(|e| format!("Lean validator {}: {e}", path.display()))?;
        let result = std::process::Command::new(exe)
            .arg(kind)
            .args(values.iter().map(i64::to_string))
            .output()
            .map_err(|e| format!("cannot run Lean validator: {e}"))?;
        if !result.status.success() || result.stdout != b"airr-validator-1 accept\n" {
            return Err(format!("Lean validator rejected {kind} {values:?}"));
        }
        eprintln!("Lean validator accepted {kind} {values:?}");
        Ok(())
    }

    pub(crate) fn with_features(&self, features: &BTreeSet<String>) -> std::borrow::Cow<'_, Self> {
        if features.is_empty() {
            return std::borrow::Cow::Borrowed(self);
        }
        let mut cfg = self.clone();
        cfg.custom.extend(
            features
                .iter()
                .map(|name| ("feature".into(), Some(name.clone()))),
        );
        std::borrow::Cow::Owned(cfg)
    }

    pub fn for_build(&self, release: bool) -> Self {
        Self {
            build_release: Some(release),
            debug_assertions: Some(!release),
            ..self.clone()
        }
    }

    // Include compiler-selected targets in cache and proof keys only. They
    // cannot be supplied on the command line when replaying user flags.
    pub(crate) fn cache_flags(&self) -> Vec<String> {
        let mut flags = self.flags();
        #[cfg(feature = "cpp-codegen")]
        if self.cpp {
            flags.push("target_backend=\"cpp\"".into());
        }
        if self.is_ts() {
            flags.push(format!("target_runtime=\"{}\"", self.runtime.name()));
        }
        flags
    }

    pub fn flags(&self) -> Vec<String> {
        self.custom
            .iter()
            .map(|(key, value)| match value {
                None => key.clone(),
                Some(value) => format!("{key}={}", serde_json::Value::String(value.clone())),
            })
            .collect()
    }

    pub fn from_args(
        args: impl Iterator<Item = OsString>,
    ) -> Result<(Self, Vec<OsString>), String> {
        let mut cfg = Self::default();
        let mut rest = Vec::new();
        let mut args = args.peekable();
        while let Some(arg) = args.next() {
            if arg == "--"
                || (rest.is_empty()
                    && (arg == "-m" || arg == "-c" || arg == "-i" || script_operand(&arg)))
            {
                rest.push(arg);
                rest.extend(args);
                break;
            }
            if (rest.is_empty() || rest.first().is_some_and(|cmd| cmd == "check" || cmd == "build" || cmd == "lsp" || cmd == "query"))
                && let Some(mode) = arg.to_str().and_then(|v| v.strip_prefix("--server="))
            {
                cfg.server = match mode {
                    "off" => crate::server::Mode::Off,
                    "auto" => crate::server::Mode::Auto,
                    _ => return Err("expected --server=off or --server=auto".into()),
                };
                continue;
            }
            if arg == "--skip-panic-check" {
                cfg.skip_panic_check = true;
                continue;
            }
            let spec = if arg == "--cfg" {
                args.next()
                    .ok_or("--cfg requires a flag or key=\"value\"")?
            } else if let Some(value) = arg.to_str().and_then(|s| s.strip_prefix("--cfg=")) {
                OsString::from(value)
            } else {
                rest.push(arg);
                continue;
            };
            let spec = spec.to_str().ok_or("--cfg expects UTF-8")?;
            let (key, value) = match spec.split_once('=') {
                Some((key, literal)) => {
                    let mut table = format!("value = {literal}")
                        .parse::<toml::Table>()
                        .map_err(|_| "expected a quoted --cfg value")?;
                    let Some(toml::Value::String(value)) = table.remove("value") else {
                        return Err("expected a quoted --cfg value".into());
                    };
                    if !table.is_empty() {
                        return Err("expected one --cfg value".into());
                    }
                    (key, Some(value))
                }
                None => (spec, None),
            };
            if !key.starts_with(|c: char| c == '_' || c.is_alphabetic())
                || !key.chars().all(|c| c == '_' || c.is_alphanumeric())
            {
                return Err(format!("invalid --cfg name {key:?}"));
            }
            if key.starts_with("target_")
                || matches!(
                    key,
                    "test" | "unix" | "windows" | "panic" | "debug_assertions" | "true" | "false"
                )
            {
                return Err(format!("--cfg cannot override built-in {key}"));
            }
            cfg.custom.insert((key.into(), value));
        }
        Ok((cfg, rest))
    }
}

#[cfg(feature = "compiler")]
pub fn script_operand(arg: &std::ffi::OsStr) -> bool {
    arg == "-"
        || (!arg.as_encoded_bytes().starts_with(b"-")
            && std::path::Path::new(arg)
                .extension()
                .is_some_and(|ext| ext == "airr"))
}
