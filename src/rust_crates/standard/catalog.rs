//! Build a compact index from the selected sysroot. A warm lookup reads only
//! the modules on the requested path. rustdoc ids are local to each JSON file.
use super::super::{
    cache_dir, cargo_command, run,
    signature::{self, Signature},
};
use serde::{Deserialize, Serialize};
use serde_json::Value as Json;
use std::{
    collections::{BTreeMap, HashMap},
    fs,
    hash::{DefaultHasher, Hash, Hasher},
    path::{Path, PathBuf},
};

#[derive(Default, Deserialize, Serialize)]
pub(super) struct Scope {
    pub entries: BTreeMap<String, Member>,
    pub globs: Vec<String>,
}

#[derive(Clone, Default, Deserialize, Serialize)]
pub(super) struct Member {
    pub namespace: Option<String>,
    pub function: Option<(String, Result<Signature, String>)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub declaration: Option<String>,
}

#[derive(Default)]
struct Links {
    namespaces: BTreeMap<String, String>,
    functions: BTreeMap<String, String>,
    declarations: BTreeMap<String, String>,
    globs: Vec<String>,
}

#[derive(Default)]
struct Graph {
    namespaces: BTreeMap<String, Links>,
    iterator_items: HashMap<crate::value::Ty, signature::RustType>,
    receivers: HashMap<String, BTreeMap<String, crate::value::Ty>>,
    signatures: HashMap<String, Result<Signature, String>>,
}

fn stable(item: &Json) -> bool {
    let level = &item["stability"]["level"];
    level != "unstable"
        && level.get("unstable").is_none()
        && !item["attrs"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|attr| {
                attr["other"]
                    .as_str()?
                    .strip_prefix("#[doc(cfg")?
                    .strip_suffix(")]")
            })
            .any(|expr| crate::parser::target_condition(expr) == Some(false))
}

fn key(doc: &Json, id: u64) -> Option<(String, &str)> {
    let path = &doc["paths"][id.to_string()];
    let kind = path["kind"].as_str()?;
    let parts: Vec<_> = path["path"]
        .as_array()?
        .iter()
        .map(Json::as_str)
        .collect::<Option<_>>()?;
    let path = if kind == "primitive" {
        (*parts.last()?).into()
    } else {
        parts.join("::")
    };
    Some((format!("{kind}:{path}"), kind))
}

fn receiver_key(doc: &Json, ty: &Json) -> Option<String> {
    if let Some(name) = ty["primitive"].as_str() {
        return Some(format!("primitive:{name}"));
    }
    key(doc, ty["resolved_path"]["id"].as_u64()?).map(|(k, _)| k)
}

fn substitute_self(ty: &mut Json, receiver: &Json) {
    if ty.get("generic").is_some_and(|p| p == "Self") {
        *ty = receiver.clone();
    } else {
        match ty {
            Json::Object(fields) => fields
                .values_mut()
                .for_each(|field| substitute_self(field, receiver)),
            Json::Array(items) => items
                .iter_mut()
                .for_each(|item| substitute_self(item, receiver)),
            _ => {}
        }
    }
}

impl Graph {
    fn add(&mut self, doc: &Json) -> Result<(), String> {
        if doc["target"]["triple"] != crate::cfg::triple() {
            return Err(format!(
                "Rust API metadata targets {}, expected {}",
                doc["target"]["triple"],
                crate::cfg::triple()
            ));
        }
        let index = doc["index"].as_object().ok_or("missing rustdoc index")?;
        for item in index.values() {
            let inner = &item["inner"];
            if let Some(imp) = inner.get("impl") {
                // Inherent methods may carry their own stable export even when
                // the defining core module/impl is unstable (e.g. std::io::Error).
                if imp["trait"].is_null() || stable(item) {
                    self.methods(doc, imp);
                }
                continue;
            }
            if item["crate_id"] != 0 || !stable(item) {
                continue;
            }
            let Some((id, _)) = item["id"].as_u64().and_then(|i| key(doc, i)) else {
                continue;
            };
            if let Some(alias) = inner.get("type_alias")
                && id
                    .strip_prefix("type_alias:")
                    .and_then(crate::value::RustObject::lookup)
                    .is_some()
                && let Some(target) = alias["type"]["resolved_path"]["id"].as_u64()
            {
                let target_item = &doc["index"][target.to_string()];
                let nominal = serde_json::json!({"resolved_path":{"id":item["id"],"path":item["name"],"args":null}});
                for imp_id in target_item["inner"]["struct"]["impls"]
                    .as_array()
                    .into_iter()
                    .flatten()
                {
                    let imp = &doc["index"][imp_id.to_string()]["inner"]["impl"];
                    if imp["trait"].is_null() && imp["for"] == alias["type"] {
                        let mut specialized = imp.clone();
                        specialized["for"] = nominal.clone();
                        self.methods(doc, &specialized);
                    }
                }
            } else if let Some(function) = inner.get("function") {
                let sig = match signature::target_features(item) {
                    Some(why) => Err(why),
                    None => signature::signature(doc, function, &[], true),
                };
                self.signatures.insert(id, sig);
            } else if let Some(c) = inner.get("constant") {
                self.signatures
                    .insert(id, signature::constant(doc, &c["type"]));
            } else if let Some(s) = inner.get("static") {
                let sig = if s["is_mutable"] == false && s["is_unsafe"] != true {
                    signature::constant(doc, &s["type"])
                } else {
                    Err("mutable or unsafe Rust static requires explicit access".into())
                };
                self.signatures.insert(id, sig);
            } else if let Some(module) = inner.get("module") {
                let links = self.namespaces.entry(id.clone()).or_default();
                for child in module["items"]
                    .as_array()
                    .ok_or("missing rustdoc module members")?
                {
                    let child = &doc["index"][child.to_string()];
                    if child["visibility"] != "public" || !stable(child) {
                        continue;
                    }
                    let u = &child["inner"]["use"];
                    let name = u["name"].as_str().or_else(|| child["name"].as_str());
                    let Some(name) = name else { continue };
                    let target = if u.is_null() { &child["id"] } else { &u["id"] };
                    let target = target.as_u64().and_then(|i| key(doc, i));
                    if let Some((k, kind)) = target {
                        if u["is_glob"] == true {
                            links.globs.push(k);
                        } else if matches!(kind, "constant" | "function" | "static" | "variant") {
                            links.functions.insert(name.into(), k);
                        } else if matches!(kind, "macro" | "proc_attribute" | "proc_derive") {
                            links.declarations.insert(name.into(), k);
                        } else if kind == "primitive" && !u.is_null() {
                            // Root primitive pages document builtins. Only an
                            // actual use item defines a Rust path to the type.
                            links.namespaces.entry(name.into()).or_insert(k);
                        } else if matches!(
                            kind,
                            "module" | "struct" | "enum" | "union" | "trait" | "type_alias"
                        ) {
                            links.namespaces.insert(name.into(), k);
                        }
                    } else if id == "module:core::primitive" && u["source"] == name {
                        // rustdoc uses a null target id for a built-in primitive.
                        links
                            .namespaces
                            .insert(name.into(), format!("primitive:{name}"));
                    }
                }
            } else if let Some(decl) = inner.get("enum") {
                let kind = id
                    .strip_prefix("enum:")
                    .and_then(crate::value::RustObject::lookup);
                let links = self.namespaces.entry(id.clone()).or_default();
                for child in decl["variants"].as_array().into_iter().flatten() {
                    let v = &doc["index"][child.to_string()];
                    if stable(v)
                        && let Some(name) = v["name"].as_str()
                    {
                        let origin = format!("variant:{}::{name}", id.trim_start_matches("enum:"));
                        links.functions.insert(name.into(), origin.clone());
                        let sig = if let Some(kind) = kind
                            && v["inner"]["variant"]["kind"] == "plain"
                        {
                            Ok(signature::Signature::concrete(
                                vec![],
                                signature::RustType::Object(kind),
                            ))
                        } else {
                            Err("Rust enum variant requires a supported enum layout".into())
                        };
                        self.signatures.insert(origin, sig);
                    }
                }
            } else if let Some(decl) = inner.get("trait") {
                let links = self.namespaces.entry(id.clone()).or_default();
                for method in decl["items"].as_array().into_iter().flatten() {
                    let m = &doc["index"][method.to_string()];
                    if let Some(name) = m["name"].as_str()
                        && stable(m)
                    {
                        let path = format!("{id}::{name}");
                        if let Some(f) = m["inner"].get("function") {
                            links.functions.insert(name.into(), path.clone());
                            let sig = match signature::target_features(m) {
                                Some(why) => Err(why),
                                None => signature::trait_method(doc, f, decl),
                            };
                            self.signatures.insert(path, sig);
                        } else if m["inner"].get("assoc_type").is_some() {
                            links
                                .declarations
                                .insert(name.into(), format!("assoc_type:{path}"));
                        } else if m["inner"].get("assoc_const").is_some() {
                            let origin = format!("assoc_const:{path}");
                            links.functions.insert(name.into(), origin.clone());
                            self.signatures.insert(
                                origin,
                                Err("trait constant needs a concrete Rust Self type".into()),
                            );
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn methods(&mut self, doc: &Json, imp: &Json) {
        if !imp["trait"].is_null() {
            // These prelude methods can be called through the handle's public
            // path. Check the impl's payload and allocator bounds on that type.
            if imp["is_negative"] == false
                && let Some((trait_key, _)) = imp["trait"]["id"].as_u64().and_then(|i| key(doc, i))
                && let Some(method_name) = match trait_key.as_str() {
                    "trait:core::clone::Clone" => Some("clone"),
                    "trait:core::convert::AsRef"
                        if imp["trait"]["args"]["angle_bracketed"]["args"][0]["type"]["generic"]
                            .is_string()
                            && imp["trait"]["args"]["angle_bracketed"]["args"][0]
                                == imp["for"]["resolved_path"]["args"]["angle_bracketed"]["args"]
                                    [0] =>
                    {
                        Some("as_ref")
                    }
                    _ => None,
                }
                && let Some(scope) = receiver_key(doc, &imp["for"])
                && scope
                    .strip_prefix("struct:")
                    .and_then(crate::value::NativeGeneric::lookup)
                    .is_some()
            {
                for id in imp["items"].as_array().into_iter().flatten() {
                    let method = &doc["index"][id.to_string()];
                    if method["name"] == method_name
                        && stable(method)
                        && let Some(mut f) = method["inner"].get("function").cloned()
                    {
                        substitute_self(&mut f["sig"], &imp["for"]);
                        if let Some(sig) =
                            signature::container_method(doc, &f, &imp["for"], &imp["generics"])
                        {
                            let origin = format!("{scope}::{method_name}");
                            self.namespaces
                                .entry(scope.clone())
                                .or_default()
                                .functions
                                .insert(method_name.into(), origin.clone());
                            self.signatures.insert(origin, match signature::target_features(method) {
                                Some(why) => Err(why),
                                None => sig,
                            });
                        }
                    }
                }
            }
            if imp["is_negative"] == false
                && imp["generics"]["params"].as_array().is_some_and(|params| {
                    params.iter().all(|p| {
                        p["kind"]["lifetime"]["outlives"]
                            .as_array()
                            .is_some_and(Vec::is_empty)
                    })
                })
                && imp["generics"]["where_predicates"]
                    .as_array()
                    .is_some_and(Vec::is_empty)
                && let Some((id, _)) = imp["trait"]["id"].as_u64().and_then(|i| key(doc, i))
                && let Some(ty) = signature::concrete_receiver(doc, &imp["for"])
                && imp["trait"]["args"]["angle_bracketed"]["args"]
                    .as_array()
                    .is_none_or(|args| {
                        args.iter().all(|a| {
                            signature::concrete_receiver(doc, &a["type"]).as_ref() == Some(&ty)
                        })
                    })
            {
                if id == "trait:core::iter::traits::iterator::Iterator" {
                    for a in imp["items"].as_array().into_iter().flatten() {
                        let item = &doc["index"][a.to_string()];
                        if item["name"] == "Item"
                            && let Ok(t) = signature::RustType::read(
                                doc,
                                &item["inner"]["assoc_type"]["type"],
                                false,
                                0,
                                None,
                            )
                        {
                            self.iterator_items.insert(ty.clone(), t);
                        }
                    }
                }
                self.receivers
                    .entry(id)
                    .or_default()
                    .insert(format!("{ty:?}"), ty);
            }
            return;
        }
        let receiver = &imp["for"];
        let Some(scope) = receiver_key(doc, receiver) else {
            return;
        };
        let parent = &imp["generics"];
        let Some(params) = parent["params"].as_array() else {
            return;
        };
        let plain = parent["where_predicates"]
            .as_array()
            .is_some_and(Vec::is_empty);
        let option = scope == "enum:core::option::Option"
            && params.len() == 1
            && receiver["resolved_path"]["args"]["angle_bracketed"]["args"][0]["type"]["generic"]
                == params[0]["name"];
        let links = self.namespaces.entry(scope.clone()).or_default();
        for m in imp["items"].as_array().into_iter().flatten() {
            let item = &doc["index"][m.to_string()];
            let Some(name) = item["name"].as_str() else {
                continue;
            };
            if item["visibility"] != "public" || !stable(item) {
                continue;
            }
            if let Some(c) = item["inner"].get("assoc_const") {
                let path = format!("assoc_const:{scope}::{name}");
                let mut ty = c["type"].clone();
                substitute_self(&mut ty, receiver);
                let sig = if params.is_empty() && plain {
                    signature::constant(doc, &ty)
                } else {
                    Err("associated constant needs a concrete Rust receiver".into())
                };
                self.signatures.insert(path.clone(), sig);
                links.functions.insert(name.into(), path);
                continue;
            }
            let Some(function) = item["inner"].get("function") else {
                continue;
            };
            let path = format!("{scope}::{name}");
            let sig = if let Some(why) = signature::target_features(item) {
                Err(why)
            } else if plain
                && (option || params.iter().all(|p| p["kind"].get("lifetime").is_some()))
            {
                let mut function = function.clone();
                substitute_self(&mut function["sig"], receiver);
                // These std builders document that the returned reference is self.
                // Keep the receiver's AirR storage path after its writeback.
                let builder = scope == "struct:std::process::Command"
                    && matches!(
                        name,
                        "arg" | "args" | "env" | "env_remove" | "env_clear" | "current_dir"
                    )
                    && function["sig"]["output"]["borrowed_ref"]["is_mutable"] == true
                    && receiver_key(doc, &function["sig"]["output"]["borrowed_ref"]["type"])
                        .as_deref()
                        == Some(scope.as_str());
                if builder {
                    function["sig"]["output"] = Json::Null;
                }
                signature::signature(doc, &function, params, true).map(|mut sig| {
                    sig.returns_receiver = builder;
                    sig
                })
            } else {
                let mut function = function.clone();
                substitute_self(&mut function["sig"], receiver);
                signature::container_method(doc, &function, receiver, parent).unwrap_or_else(|| {
                    Err("generic Rust receiver or impl bounds require an adapter".into())
                })
            };
            links.functions.insert(name.into(), path.clone());
            self.signatures.entry(path).or_insert(sig);
        }
    }

    fn publish(self, dir: &Path) -> Result<(), String> {
        let mut pending = vec!["module:std".to_owned()];
        let mut namespaces = self.namespaces;
        while let Some(key) = pending.pop() {
            let Some(links) = namespaces.remove(&key) else {
                continue;
            };
            let mut scope = Scope {
                globs: links.globs,
                ..Scope::default()
            };
            pending.extend(scope.globs.iter().cloned());
            for (name, origin) in links.declarations {
                scope.entries.entry(name).or_default().declaration = Some(origin);
            }
            for (name, target) in links.namespaces {
                pending.push(target.clone());
                scope.entries.entry(name).or_default().namespace = Some(target);
            }
            for (name, target) in links.functions {
                let mut signature = self.signatures.get(&target).cloned().unwrap_or_else(|| {
                    Err("the toolchain does not provide this function's Rust signature".into())
                });
                if let Ok(sig) = &mut signature
                    && let Some(receivers) = &mut sig.receivers
                {
                    if let Some(implementors) = self.receivers.get(&key) {
                        receivers.extend(implementors.values().map(|ty| signature::NativeImpl {
                            ty: ty.clone(),
                            iterator_item: self.iterator_items.get(ty).cloned(),
                        }));
                    }
                    if receivers.is_empty() {
                        signature =
                            Err("trait has no supported concrete Rust implementation".into());
                    }
                }
                scope.entries.entry(name).or_default().function = Some((target, signature));
            }
            let data = serde_json::to_vec(&(key.as_str(), scope)).map_err(|e| e.to_string())?;
            fs::write(scope_file(dir, &key), data).map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

pub(super) fn scope_file(dir: &Path, key: &str) -> PathBuf {
    let mut hash = DefaultHasher::new();
    key.hash(&mut hash);
    dir.join(format!("{:016x}.json", hash.finish()))
}

fn library_source(sysroot: &Path, name: &str) -> PathBuf {
    sysroot.join(format!("lib/rustlib/src/rust/library/{name}/src/lib.rs"))
}

// Some nightlies distribute the Apple silicon rust-docs-json package to Intel Macs.
// Rebuild from the selected sysroot, including private paths needed to resolve
// public re-exports. Graph::add still checks the generated target and visibility.
fn intel_mac_doc(sysroot: &Path, name: &str, out: &Path) -> Result<PathBuf, String> {
    let source = library_source(sysroot, name);
    if !source.is_file() {
        return Err(format!(
            "Intel Mac Rust API metadata requires rust-src for the selected toolchain; \
             run `rustup component add rust-src` (missing {})",
            source.display()
        ));
    }
    let mut cmd = std::process::Command::new(sysroot.join("bin/rustdoc"));
    cmd.arg("--sysroot")
        .arg(sysroot)
        .args(["--target", crate::cfg::triple(), "--crate-name", name])
        .args(["--edition=2024", "-Zunstable-options"])
        .arg("--output-format=json")
        .args(["--document-private-items", "--document-hidden-items"])
        .args(["--cap-lints=allow", "-o"])
        .arg(out)
        .arg(source);
    if name == "std" {
        // Supply std/build.rs settings and use the dependencies already built
        // into this sysroot. No Cargo resolution or network access is needed.
        cmd.env("STD_ENV_ARCH", "x86_64")
            .args(["--cfg", "backtrace_in_libstd"])
            .arg("-Zcrate-attr=feature(rustc_private)");
        for dep in [
            "alloc",
            "cfg_if",
            "hashbrown",
            "rustc_demangle",
            "std_detect",
        ] {
            cmd.args(["--extern", dep]);
        }
    }
    run(&mut cmd)?;
    Ok(out.join(format!("{name}.json")))
}

fn read_doc<T: serde::de::DeserializeOwned>(file: &Path) -> Result<T, String> {
    let bytes = fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", file.display()))
}

pub(super) fn directory(base: &Path) -> Result<PathBuf, String> {
    let cache = cache_dir().map_err(|e| e.to_string())?;
    // Cargo selects rustc, flags and sysroot with the same project config as the host.
    let probe = tempfile::tempdir_in(&cache).map_err(|e| e.to_string())?;
    fs::write(probe.path().join("Cargo.toml"),"[package]\nname='airr_query_std'\nversion='0.0.0'\nedition='2024'\n[lib]\npath='lib.rs'\n[workspace]\n").map_err(|e|e.to_string())?;
    fs::write(probe.path().join("lib.rs"), "").map_err(|e| e.to_string())?;
    let mut cargo = cargo_command(
        base,
        probe.path(),
        &probe.path().join("target"),
        true,
        "rustc",
    );
    let bytes = run(cargo.args(["-Z", "unstable-options", "--lib", "--print", "sysroot"]))?;
    let sysroot = std::str::from_utf8(&bytes)
        .map_err(|e| e.to_string())?
        .trim();
    let sysroot = Path::new(sysroot);
    let docs = sysroot.join("share/doc/rust/json");
    let mut hash = DefaultHasher::new();
    docs.hash(&mut hash);
    crate::cfg::triple().hash(&mut hash);
    include_bytes!("../../value/native.rs").hash(&mut hash);
    include_bytes!("catalog.rs").hash(&mut hash);
    include_bytes!("../signature.rs").hash(&mut hash);
    include_bytes!("../signature/traits.rs").hash(&mut hash);
    include_bytes!("../signature/callbacks.rs").hash(&mut hash);
    include_bytes!("../signature/text.rs").hash(&mut hash);
    include_bytes!("../signature/containers.rs").hash(&mut hash);
    let intel_mac = crate::cfg::triple() == "x86_64-apple-darwin";
    if intel_mac && let Ok(meta) = fs::metadata(sysroot.join("bin/rustdoc")) {
        crate::rust_crates::hash_metadata(&meta, &mut hash);
    }
    let files = ["core", "alloc", "std"].map(|name| (name, docs.join(format!("{name}.json"))));
    for (name, file) in &files {
        let m = fs::metadata(file).map_err(|e| {
            format!(
                "{}: {e}; install rust-docs-json for the selected Rust toolchain",
                file.display()
            )
        })?;
        crate::rust_crates::hash_metadata(&m, &mut hash);
        if intel_mac && let Ok(meta) = fs::metadata(library_source(sysroot, name)) {
            crate::rust_crates::hash_metadata(&meta, &mut hash);
        }
    }
    let dir = cache.join(format!("std-api-{:016x}", hash.finish()));
    if dir.is_dir() {
        return Ok(dir);
    }
    let lock = fs::File::create(dir.with_extension("lock")).map_err(|e| e.to_string())?;
    lock.lock().map_err(|e| e.to_string())?;
    if !dir.is_dir() {
        let stage = tempfile::tempdir_in(cache).map_err(|e| e.to_string())?;
        let mut graph = Graph::default();
        // Skip the large item graph when inspecting a foreign index.
        #[derive(Deserialize)]
        struct Header {
            target: Json,
        }
        for (name, mut file) in files {
            if intel_mac && read_doc::<Header>(&file)?.target["triple"] == "aarch64-apple-darwin" {
                file = intel_mac_doc(sysroot, name, probe.path())?;
            }
            graph.add(&read_doc(&file)?)?;
        }
        graph.publish(stage.path())?;
        if !scope_file(stage.path(), "module:std").is_file() {
            return Err("missing Rust standard library root in toolchain index".into());
        }
        fs::rename(stage.path(), &dir).map_err(|e| e.to_string())?;
    }
    Ok(dir)
}
