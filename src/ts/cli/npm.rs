//! Derive the published dependencies from the JavaScript consumers receive.
use super::{Path, Runtime, fs, invoke_output, io_error};
use serde_json::Value;
use std::collections::BTreeSet;

// Bun 1.5's input graph includes imports erased by tree shaking and its
// library output graph can omit external imports. Parse the final module
// without executing it. Apply defines only to a throwaway copy so strings,
// object keys and local variables named Bun don't count as global accesses.
const SCAN: &str = r#"
const js = await Bun.file("package/index.js").text();
const marker = "__airr_Bun_" + crypto.randomUUID().replaceAll("-", "");
const parser = new Bun.Transpiler({
    loader: "js", target: "browser",
    define: { Bun: marker, "globalThis.Bun": marker }
});
const imports = parser.scan(js).imports.map(item => item.path);
const bun = js.includes("Bun") && parser.transformSync(js).includes(marker);
console.log(JSON.stringify({imports, bun}));
"#;

#[derive(serde::Deserialize)]
struct Imports {
    imports: BTreeSet<String>,
    bun: bool,
}

pub(super) fn dependencies(
    dir: &Path,
    runtime: Runtime,
    type_imports: &BTreeSet<String>,
    manifest: &Value,
    package: &mut Value,
) -> Result<(), String> {
    let meta: Value = serde_json::from_slice(&fs::read(dir.join("graph.json")).map_err(io_error)?)
        .map_err(|e| e.to_string())?;
    // The three-file npm layout has no place for a side asset or split chunk.
    let outputs = meta["outputs"]
        .as_object()
        .ok_or("missing Bun output graph")?;
    if outputs.len() != 1 || !outputs.contains_key("./index.js") {
        return Err("npm export requires a single JS bundle without side files. Inline text resources with type: \"text\" or build a Bun executable.".into());
    }
    let Imports { mut imports, bun } =
        serde_json::from_slice(&invoke_output(dir, &["--eval", SCAN])?)
            .map_err(|e| format!("invalid Bun import scan: {e}"))?;
    if bun && runtime != Runtime::Bun {
        return Err("npm export uses the Bun global. Move it to an adapter with runtime = \"bun\" and use --backend=bun".into());
    }
    // A CommonJS require can become a call to a generated createRequire
    // helper, so the final module no longer has the original import syntax.
    let inputs = meta["inputs"]
        .as_object()
        .ok_or("missing Bun dependency graph")?;
    for input in inputs.values() {
        for import in input["imports"].as_array().into_iter().flatten() {
            if import["external"] == true && import["kind"] == "require-call" {
                imports.insert(
                    import["path"]
                        .as_str()
                        .ok_or("invalid Bun import")?
                        .to_owned(),
                );
            }
        }
    }
    for spec in imports.union(type_imports) {
        if spec == "bun" || spec.starts_with("bun:") || spec.starts_with("node:") {
            if runtime != Runtime::Bun {
                return Err(format!("npm import {spec} requires --backend=bun"));
            }
            continue;
        }
        let mut parts = spec.split('/');
        let first = parts.next().unwrap();
        let root = if first.starts_with('@') {
            format!(
                "{first}/{}",
                parts.next().ok_or("invalid npm package name")?
            )
        } else {
            first.to_owned()
        };
        let peer = manifest["peerDependencies"].get(&root);
        let version = peer
            .or_else(|| manifest["dependencies"].get(&root))
            .and_then(Value::as_str)
            .ok_or_else(|| {
                format!("declare {root} in package.json dependencies or peerDependencies")
            })?;
        if version.is_empty()
            || !version
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b".-*+~^<>=| ".contains(&c))
        {
            return Err(format!("expected a registry version for {root}"));
        }
        let key = if peer.is_some() {
            "peerDependencies"
        } else {
            "dependencies"
        };
        package[key][&root] = version.into();
    }
    Ok(())
}
