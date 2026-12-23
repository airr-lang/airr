use super::{Kind, Ty, Write};

#[cfg(any(feature = "compiler", feature = "cpp-codegen"))]
pub(super) use super::airr::native_symbol::check_name;

/// Public scalar entry convention, shared by both Rust representations.
pub(super) fn emit(
    rust: &mut String,
    symbol: &str,
    inputs: &[Ty],
    result: Option<&Ty>,
    kind: Kind,
    is_async: bool,
    direct: Option<(&str, bool)>,
    overflow_error: bool,
    local_items: Option<&str>,
) {
    let args: Vec<_> = (0..inputs.len()).map(|i| format!("a{i}")).collect();
    let mut call_args = Vec::new();
    if direct.is_none() {
        call_args.push("&code".to_owned());
    }
    call_args.extend(args.iter().cloned());
    let (function, fallible) = direct.unwrap_or(("program", true));
    let call = format!("{function}({})", call_args.join(", "));
    let (call, fallible) = if is_async {
        // Even an infallible main can fail to start its executor.
        let future = if !fallible {
            format!("async {{ Ok({call}.await) }}")
        } else if direct.is_some() {
            // Structured functions retain RuntimeError until the executor's
            // String error boundary. Format only on the failure path.
            format!("async {{ {call}.await.map_err(|error| error.to_string()) }}")
        } else {
            call
        };
        (format!("airr_host_std::block_on({future})"), true)
    } else {
        (call, fallible)
    };
    let error = result.and_then(super::host::result_items).map(|(_, e)| e);
    let result = result.map(|ty| super::host::result_items(ty).map_or(ty, |(ok, _)| ok));
    let evaluate = |rust: &mut String, failure: &str| {
        if direct.is_none() {
            rust.push_str("    let code = std::cell::Cell::new(0);\n");
        }
        let binding = if result.is_some() { "let value = " } else { "" };
        if fallible {
            writeln!(rust, "    {binding}match {call} {{\n        Ok(value) => value,\n        Err(message) => {{ eprintln!(\"{{message}}\"); return {failure}; }}\n    }};").unwrap();
        } else {
            writeln!(rust, "    {binding}{call};").unwrap();
        }
        if let Some(error) = error {
            let report = if overflow_error && direct.is_none() && matches!(error, Ty::Struct(s) if s.named_layout()) {
                "eprintln!(\"{}\", error.message)".to_string()
            } else if overflow_error {
                "eprintln!(\"{}\", error.0)".to_string()
            } else {
                format!("eprintln!({:?})", format!("uncaught {error:?}"))
            };
            writeln!(rust, "    let value = match value {{ Ok(value) => value, Err(error) => {{ {report}; return {failure}; }} }};").unwrap();
        }
    };
    if kind == Kind::ProofWorker {
        rust.push_str("fn main() -> std::io::Result<()> {\n    airr_host_std::proof_search::serve(|a0: i64| {\n");
        evaluate(rust, "None");
        rust.push_str("        Some(value)\n    })\n}\n");
        return;
    }
    if kind != Kind::Exe {
        let mut params: Vec<_> = inputs
            .iter()
            .zip(&args)
            .map(|(ty, arg)| format!("{arg}: {}", super::host::rust_type(ty).unwrap()))
            .collect();
        if let Some(ty) = result {
            params.push(format!("out: *mut {}", super::host::rust_type(ty).unwrap()));
        }
        writeln!(rust, "#[unsafe(export_name = {symbol:?})]\npub unsafe extern \"C\" fn airr_export({}) -> i32 {{", params.join(", ")).unwrap();
        if result.is_some() {
            rust.push_str("    if out.is_null() { return -1; }\n");
        }
        evaluate(rust, "1");
        if result.is_some() {
            rust.push_str("    // SAFETY: the C caller supplies a writable, aligned output of the declared type.\n    unsafe { out.write(value) };\n");
        }
        rust.push_str("    0\n}\n");
        return;
    }
    // A structured script has no CLI arguments, output slot or exit-code cell.
    if direct.is_some() && result.is_none() {
        if fallible {
            writeln!(rust, r#"fn main() -> std::process::ExitCode {{
    use std::process::ExitCode;
    match {call} {{
        Ok(_) => ExitCode::SUCCESS,
        Err(message) => {{ eprintln!("{{message}}"); ExitCode::FAILURE }}
    }}
}}"#).unwrap();
        } else {
            writeln!(rust, "fn main() {{ {call}; }}").unwrap();
        }
        return;
    }
    rust.push_str("fn main() -> std::process::ExitCode {\n    use std::process::ExitCode;\n");
    if let Some(items) = local_items {
        rust.push_str(&super::structured::indent(items));
    }
    if result.is_some() {
        let n = inputs.len();
        writeln!(rust, "    let mut args = std::env::args_os().skip(1);\n    if args.len() != {n} {{ eprintln!(\"expected {n} scalar arguments\"); return ExitCode::from(2); }}").unwrap();
        for (ty, arg) in inputs.iter().zip(&args) {
            let (parse, category) = match ty {
                Ty::Bool => (
                    "match arg.to_str() { Some(\"TRUE\" | \"true\") => Some(true), Some(\"FALSE\" | \"false\") => Some(false), _ => None }",
                    "bool",
                ),
                Ty::I64 => ("entry_args::int(&arg)", "numeric"),
                Ty::F64 => ("entry_args::float(&arg)", "numeric"),
                _ => unreachable!("checked scalar ABI"),
            };
            writeln!(rust, "    let arg = args.next().unwrap();\n    let Some({arg}) = ({parse}) else {{ eprintln!(\"invalid {category} argument\"); return ExitCode::from(2); }};").unwrap();
        }
    }
    evaluate(rust, "ExitCode::FAILURE");
    rust.push_str(match result {
        Some(Ty::Bool | Ty::I64) => "    println!(\"{value}\");\n",
        Some(Ty::F64) => "    entry_args::print_float(value);\n",
        None => "",
        _ => unreachable!("checked scalar ABI"),
    });
    rust.push_str(if direct.is_some() {
        "    ExitCode::SUCCESS\n}\n"
    } else {
        "    ExitCode::from(code.get())\n}\n"
    });
    if inputs.iter().any(|t| matches!(t, Ty::F64 | Ty::I64)) || result == Some(&Ty::F64) {
        rust.push_str("use airr_host_std::entry_args;\n");
    }
}
