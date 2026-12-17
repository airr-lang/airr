//! Ask the project's Cargo/rustc for the MIR of the imported standard-library
//! calls. Cargo fingerprints the toolchain, target, flags and profile. Save the
//! analysis separately so several AirR processes can reuse the same result.
use super::signature::{Effects, Guarantee, RustFunction, RustType};
use crate::value::Ty;
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::{
    fmt::Write,
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    path::Path,
    rc::Rc,
    sync::LazyLock,
};

pub(super) fn check(base: &Path, release: bool, origin: &str, function: &Rc<RustFunction>) {
    if function.constant {
        function.effects.set(Effects::PURE_NO_ALLOC_NO_PANIC);
        return;
    }
    let mut effects = super::cache_dir()
        .ok()
        .and_then(|cache| native_records(base, release, std::slice::from_ref(function), &cache))
        .and_then(|records| records.into_iter().next())
        .unwrap_or_default();
    // Known hazards are also useful when MIR contains opaque calls.
    match origin {
        "enum:core::option::Option::unwrap" | "primitive:i64::div_euclid" => {
            effects.no_panic = Guarantee::MayViolate
        }
        "function:std::thread::functions::panicking" => effects.pure = Guarantee::MayViolate,
        "primitive:str::to_ascii_uppercase" => effects.no_alloc = Guarantee::MayViolate,
        _ => {}
    }
    function.effects.set(effects);
}

fn probe_type(ty: &RustType) -> Option<String> {
    Some(match ty {
        RustType::Scalar(t) => match t {
            Ty::I64 => "i64",
            Ty::Usize => "usize",
            Ty::RustNumber(n) => n.name(),
            Ty::U8 => "u8",
            Ty::Bool => "bool",
            Ty::F64 => "f64",
            Ty::Char => "char",
            Ty::Null => "()",
            _ => return None,
        }
        .into(),
        RustType::Str | RustType::TextArgument(_) | RustType::BorrowedStr(_) => "&str".into(),
        RustType::StaticStr => "&'static str".into(),
        RustType::StringSlice => "&[String]".into(),
        RustType::Slice(t) => format!("&[{}]", probe_type(t)?),
        RustType::Mutable(t) => match &**t {
            RustType::Slice(item) => format!("&mut [{}]", probe_type(item)?),
            _ => format!("&mut {}", probe_type(t)?),
        },
        RustType::DynTrait(kind) => kind.rust_parameter()?,
        RustType::String => "String".into(),
        RustType::Option(t) => format!("Option<{}>", probe_type(t)?),
        RustType::Shared(t) => format!("&{}", probe_type(t)?),
        RustType::Parameter | RustType::OrderedParameter => "T".into(),
        _ => return None,
    })
}

fn probe_source(items: &[Rc<RustFunction>]) -> String {
    let mut source = String::new();
    for (i, f) in items.iter().enumerate() {
        let Ok(sig) = &f.signature else { continue };
        // Inspecting the constructor of a Future cannot prove effects of polling it.
        if sig.is_async || sig.explicit_type || sig.callable.is_some() {
            continue;
        }
        let Some(mut output) = probe_type(&sig.output) else {
            continue;
        };
        let Some(mut types) = sig
            .inputs
            .iter()
            .map(|(_, t)| probe_type(t))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let mut parameters = Vec::new();
        if let RustType::BorrowedStr(origins) = &sig.output {
            for &index in origins {
                types[index] = types[index].replacen('&', "&'a ", 1);
            }
            output = "&'a str".into();
            parameters.push("'a");
        }
        if let Some((_, _, ordered)) = sig.parameter() {
            parameters.push(if ordered { "T: Ord" } else { "T" });
        }
        let args: Vec<_> = (0..types.len()).map(|i| format!("a{i}")).collect();
        let params = args
            .iter()
            .zip(types)
            .map(|(n, t)| format!("{n}: {t}"))
            .collect::<Vec<_>>()
            .join(", ");
        let generic = if parameters.is_empty() {
            String::new()
        } else {
            format!("<{}>", parameters.join(", "))
        };
        writeln!(
            source,
            "pub fn probe{i}{generic}({params}) -> {output} {{ {}({}) }}",
            f.path,
            args.join(", ")
        )
        .unwrap();
    }
    source
}

#[derive(Serialize, Deserialize)]
struct Cached {
    mir_fingerprint: [u8; 16],
    records: Vec<Effects>,
}

fn native_records(
    base: &Path,
    release: bool,
    items: &[Rc<RustFunction>],
    cache: &Path,
) -> Option<Vec<Effects>> {
    let source = probe_source(items);
    if source.is_empty() {
        return None;
    }
    let mut hash = DefaultHasher::new();
    source.hash(&mut hash);
    // Re-run the scan when its interpretation of MIR changes.
    include_bytes!("effects.rs").hash(&mut hash);
    let dir = cache.join(format!("std-effects-{:016x}", hash.finish()));
    if !dir.is_dir() {
        let stage = tempfile::tempdir_in(cache).ok()?;
        fs::write(stage.path().join("lib.rs"), &source).ok()?;
        fs::write(stage.path().join("Cargo.toml"),
            "[package]\nname=\"airr_std_effects\"\nversion=\"0.0.0\"\nedition=\"2024\"\n[lib]\npath=\"lib.rs\"\n[workspace]\n").ok()?;
        if fs::rename(stage.path(), &dir).is_err() && !dir.is_dir() {
            return None;
        }
    }
    if fs::read(dir.join("lib.rs")).ok()? != source.as_bytes() {
        return None;
    }
    let mut cargo = super::cargo_command(base, &dir, &dir.join("target"), true, "rustc");
    if release {
        cargo.arg("--release");
    }
    let output = super::run(cargo.args([
        "--lib",
        "--message-format=json",
        "--",
        "--emit=mir",
        "-Zmir-opt-level=2",
        "-Zinline-mir=yes",
    ]))
    .ok()?;
    let artifact = serde_json::Deserializer::from_slice(&output)
        .into_iter::<serde_json::Value>()
        .filter_map(Result::ok)
        .find(|j| {
            j["reason"] == "compiler-artifact" && j["target"]["name"] == "airr_std_effects"
        })?;
    let lib = artifact["filenames"]
        .as_array()?
        .iter()
        .filter_map(|s| s.as_str())
        .map(Path::new)
        .find(|p| p.extension().is_some_and(|s| s == "rlib"))?;
    let stem = lib.file_stem()?.to_str()?.strip_prefix("lib")?;
    let path = lib.with_file_name(format!("{stem}.mir"));
    let mir = fs::read_to_string(&path).ok()?;
    let mir_fingerprint = siphasher::sip128::SipHasher13::new()
        .hash(mir.as_bytes())
        .as_bytes();
    let path = path.with_extension("effects.json");
    if let Some(hit) = fs::read(&path)
        .ok()
        .and_then(|b| serde_json::from_slice::<Cached>(&b).ok())
        && hit.mir_fingerprint == mir_fingerprint
        && hit.records.len() == items.len()
    {
        return Some(hit.records);
    }
    let mut records = vec![Effects::default(); items.len()];
    for item in mir.split("\nfn probe").skip(1) {
        let Some((index, definition)) = item.split_once('(') else {
            continue;
        };
        if let Ok(i) = index.parse::<usize>()
            && let Some(slot) = records.get_mut(i)
            && let Some((function, _)) = definition.split_once("\n}")
            && let Some((_, body)) = function.split_once("\n    bb0: {\n")
        {
            *slot = scan_blocks(body);
        }
    }
    let result = Cached {
        mir_fingerprint,
        records,
    };
    if let Ok(mut tmp) = tempfile::NamedTempFile::new_in(path.parent()?)
        && serde_json::to_writer(&mut tmp, &result).is_ok()
    {
        let _ = tmp.persist(&path);
    }
    Some(result.records)
}

// Prove only complete bodies made of scalar operations, a shared Option
// discriminant or slice metadata. An unrecognised statement, call or MIR
// syntax invalidates the proof. In particular nounwind does not prove no_panic.
fn scan_blocks(body: &str) -> Effects {
    static LOCAL_OP: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(concat!(
        r"^(?:return;|Storage(?:Live|Dead)\(_[0-9]+\);|bb[0-9]+: \{|",
        r"_[0-9]+ = (?:discriminant\(\(\*_[0-9]+\)\)|(?:PtrMetadata|Not)\((?:copy|move) _[0-9]+\)|",
        r"(?:Add|Sub|Mul|BitAnd|BitOr|BitXor|Eq|Ne|Lt|Le|Gt|Ge)\((?:copy|move) _[0-9]+, (?:(?:copy|move) _[0-9]+|const [0-9]+_[iu]size)\)|",
        r"(?:copy|move) _[0-9]+ as &\[u8\] \(Transmute\)|",
        r"std::intrinsics::saturating_add::<i64>\((?:copy|move) _[0-9]+, (?:copy|move) _[0-9]+\) -> \[return: bb[0-9]+, unwind unreachable\]);)$"
    )).unwrap()
    });
    let mut proven = true;
    let mut returns = false;
    let mut effects = Effects::default();
    for line in body
        .lines()
        .map(str::trim)
        .filter(|s| !s.is_empty() && *s != "}")
    {
        returns |= line == "return;";
        proven &= LOCAL_OP.is_match(line);
        if line.starts_with("assert(")
            || line.contains("::unwrap_failed(")
            || line.contains("::panic_fmt(")
        {
            effects.no_panic = Guarantee::MayViolate;
        }
        if line.contains("::atomic_load::") || line.contains("::atomic_store::") {
            effects.pure = Guarantee::MayViolate;
        }
        if line.contains("::__rust_alloc(")
            || line.contains("::allocate(")
            || line.contains("::grow_amortized(")
        {
            effects.no_alloc = Guarantee::MayViolate;
        }
    }
    if proven && returns {
        Effects::PURE_NO_ALLOC_NO_PANIC
    } else {
        effects
    }
}
