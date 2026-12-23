mod aggregates;
mod elements;
#[cfg(feature = "compiler")]
pub(super) use aggregates::variant as enum_variant;
mod airr {
    airr_embed::compiler_modules!();
}
mod files;
mod maps;
mod rust_calls;
mod scalars;
pub(super) use scalars::natural;
mod scoped;
mod tensor;
mod vectors;
use super::columns::{Columns, scalar_vector};
use crate::{
    check::{Checked, Instruction, Step, Terminator},
    diagnostic::Diagnostic,
    rewrites::{Rewrites, WordAccess, WordOp},
    modules::Project,
    rust_crates::RustType,
    storage::{self, VectorStorage, live},
    value::{CharOp, HashOp, IoOp, Operator, ResultDiagnostic, Stream, Ty, Value},
};
use std::{collections::BTreeSet, fmt::Write};

/// Emit ordinary Rust values when all the program's operations have direct representations.
pub(super) fn source(
    program: &Checked,
    entry: bool,
    testing: bool,
    project: &Project<'_>,
    features: &mut BTreeSet<&'static str>,
) -> Result<String, Diagnostic> {
    source_with_items(program, entry, testing, project, features, None)
}

pub(super) fn source_with_items(
    program: &Checked,
    entry: bool,
    testing: bool,
    project: &Project<'_>,
    features: &mut BTreeSet<&'static str>,
    items: Option<(&mut String, &mut BTreeSet<String>, &mut Vec<u64>)>,
) -> Result<String, Diagnostic> {
    let mut rust = String::from("use airr_host_std as airr_std;\n");
    if testing && program.frames().any(Checked::has_panic) {
        rust.push_str(
            r#"fn __airr_record_panic(location: &'static str) {
    std::thread_local! {
        static LOCATION: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    }
    static INSTALL: std::sync::Once = std::sync::Once::new();
    INSTALL.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if let Some(location) = LOCATION.take() {
                let message = info.payload_as_str().unwrap_or_default();
                eprintln!("Panic  {location}  {message}");
            } else {
                previous(info);
            }
        }));
    });
    LOCATION.set(Some(location));
}
"#,
        );
    }
    if program.is_async || script_awaits(program) {
        features.insert("async-runtime");
    }
    for step in program.frames().flat_map(|frame| &frame.steps) {
        use crate::value::{TensorBackend, TensorOp};
        if let Instruction::Apply(Operator::Tensor(op), _) = &step.instruction {
            if let TensorOp::CudaCapture(plan, _) = op
                && plan.nodes.iter().any(|n| matches!(n.op, TensorOp::LaunchMatrix(..)))
            {
                features.insert("cutile");
            }
            let feature = match op {
                TensorOp::Parallel(..) => "parallel",
                TensorOp::Launch(..)
                | TensorOp::LaunchMatrix(..)
                | TensorOp::LaunchTiles(..)
                | TensorOp::LaunchDenseTiles(..)
                | TensorOp::LaunchIndices(..)
                | TensorOp::LaunchHistogram(..)
                | TensorOp::LaunchLastIndex(..)
                | TensorOp::LaunchScan(..)
                | TensorOp::LaunchReduction(..)
                | TensorOp::LaunchBoundReduction(..)
                | TensorOp::LaunchProduct(..)
                | TensorOp::LaunchGroupedProduct(..)
                | TensorOp::LaunchCountedProduct(..) => "cutile",
                TensorOp::Simt(..)
                | TensorOp::LaunchCute(..)
                | TensorOp::ViewCopy
                | TensorOp::ViewPack
                | TensorOp::CudaCapture(..)
                | TensorOp::CudaReplay
                | TensorOp::CudaRebind => "simt",
                TensorOp::SaveCheckpoint | TensorOp::LoadCheckpoint => "checkpoint",
                TensorOp::ToDevice(_)
                | TensorOp::CudaStream(_)
                | TensorOp::CudaMemoryInfo
                | TensorOp::CudaPoolLimit
                | TensorOp::ToCpuAsync
                | TensorOp::ItemAsync => "cuda-driver",
                TensorOp::Jit(TensorBackend::Xla | TensorBackend::XlaCuda(_) | TensorBackend::XlaTpu(_)) => "pjrt",
                TensorOp::JitPartition(_) | TensorOp::Jit(TensorBackend::TensorIr(_) | TensorBackend::CudaWithCpuFallback(_)
                    | TensorBackend::Input | TensorBackend::Latency) => "tensor-ir",
                _ => continue,
            };
            let missing = match feature {
                "pjrt" if !cfg!(feature = "pjrt") => Some("pjrt"),
                "cutile" | "simt" | "cuda-driver" | "tensor-ir" if !cfg!(feature = "cuda") => Some("cuda"),
                _ => None,
            };
            // A read-only preview only prints the host calls. Linking and
            // running them still require the corresponding runtime feature.
            if let Some(name) = missing && !project.cfg.editor {
                return Err(Diagnostic::new("BackendError", step.pos,
                    format!("rebuild AirR with --features {name}")).in_file(&step.source));
            }
            features.insert(feature);
        }
    }
    let parameters = if let Some((items, published, parameters)) = items {
        aggregates::declarations(project, program, items, features, Some(published))?;
        Some(parameters)
    } else {
        aggregates::declarations(project, program, &mut rust, features, None)?;
        None
    };
    let mut emitted = BTreeSet::new();
    for frame in program.frames() {
        for step in &frame.steps {
            if let (Instruction::RustCall(f, _), Ty::Future(future)) = (&step.instruction, &step.ty)
                && emitted.insert(&future.0.producer)
            {
                let sig = f.signature.as_ref().expect("checked async signature");
                let params = sig
                    .inputs
                    .iter()
                    .enumerate()
                    .map(|(i, (_, t))| {
                        let ty = if matches!(t, RustType::Str) {
                            "impl AsRef<str>".into()
                        } else {
                            rust_api_type(t)?
                        };
                        Some(format!("a{i}: {ty}"))
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(|| unsupported(step))?;
                let args = sig
                    .inputs
                    .iter()
                    .enumerate()
                    .map(|(i, (_, t))| {
                        if matches!(t, RustType::Str) {
                            format!("a{i}.as_ref()")
                        } else {
                            format!("a{i}")
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let output = rust_type(&future.0.output).ok_or_else(|| unsupported(step))?;
                let result = rust_result(&sig.output, "result", VectorStorage::SharedView);
                writeln!(rust, "async fn {}({}) -> Result<{output}, String> {{\n    let result = {}({args}).await;\n    Ok({result})\n}}",
                    future.0.producer, params.join(", "), f.path).unwrap();
            }
        }
    }
    for (index, function) in program.functions.iter().enumerate() {
        body(
            &mut rust,
            function,
            &format!("airr_fn_{index}"),
            true,
            testing,
            project,
            Context::Program(None),
        )?;
    }
    body(
        &mut rust,
        program,
        "program",
        entry,
        testing,
        project,
        Context::Program(parameters),
    )?;
    Ok(rust)
}

pub(super) fn owned_text(text: &str) -> String {
    if text.is_empty() {
        "String::new()".into()
    } else {
        format!("{text:?}.to_owned()")
    }
}

pub(super) fn rust_type(ty: &Ty) -> Option<String> {
    local_type(ty, VectorStorage::SharedView)
}

fn local_type(ty: &Ty, vector: VectorStorage) -> Option<String> {
    Some(
        match ty {
            Ty::Future(_) => "_",
            Ty::I64 => "i64",
            Ty::Usize => "usize",
            Ty::RustNumber(n) => n.name(),
            Ty::RustObject(o) => return Some(format!("airr_std::native_value::NativeValue<{}>", o.storage())),
            Ty::Struct(s) if let Some(path) = s.opaque_path() => return Some(format!("airr_std::native_value::NativeValue<{path}>")),
            Ty::F64 => "f64",
            Ty::Char => "char",
            Ty::U8 => "u8",
            Ty::Bool => "bool",
            Ty::String => "String",
            Ty::Regex => "airr_std::pattern::Pattern",
            Ty::BigInt => "airr_std::BigInt",
            Ty::Nat => "airr_std::Nat",
            Ty::ByteView => "airr_std::ByteView",
            Ty::Null => "()",
            Ty::Stream(Stream::Stdin | Stream::Stdout | Stream::Stderr) => "()",
            Ty::Stream(Stream::File) => "airr_std::scoped_file::FileHandle",
            Ty::Type => "&'static str",
            ty if ty.is_symbolic_graph() && ty.graph_inputs(false).is_some() => "airr_std::tensor::SymbolicGraph",
            ty if ty.is_symbolic_graph() => "airr_std::tensor::SymbolicExecutable",
            ty if ty.is_fp16_graph() && ty.graph_inputs(false).is_some() => "airr_std::tensor::Fp16Graph",
            ty if ty.is_fp16_graph() => "airr_std::tensor::Fp16Executable",
            ty if ty.graph_inputs(false).is_some() => "airr_std::tensor::Graph",
            ty if ty.graph_inputs(true).is_some() => "airr_std::tensor::Executable",
            ty if ty.is_symbolic_shape() => "airr_std::tensor::SymbolicShape",
            ty if ty.is_dimension() => "airr_std::tensor::Dimension",
            ty if ty.is_tensor_layout() => "airr_std::tensor::Layout",
            ty if ty.is_thread_layout() => "airr_std::tensor::ThreadLayout",
            ty if ty.is_cuda_stream() => "airr_std::tensor::CudaStream",
            ty if ty.is_cuda_graph() => "airr_std::tensor::CudaGraph",
            ty if let Some(format) = ty.float16() => if format == "bf16" { "airr_std::tensor::Bf16" } else { "airr_std::tensor::Fp16" },
            ty if let Some((kind, item)) = ty.tensor_parts() => {
                return Some(format!("airr_std::tensor::{}<{}>", kind.name(), rust_type(item)?));
            }
            Ty::Struct(s) if let Some(marker) = s.marker_kind() => {
                return Some(marker.rust(&crate::value::native_type_argument(&s.0.arguments[0])?));
            }
            Ty::Struct(s) if let Some(kind)=s.native_generic() => {
                let t=&s.0.arguments[0];
                if kind==crate::value::NativeGeneric::MutexGuard {return Some(format!("airr_std::native_value::NativeValue<airr_std::native_value::HeldLock<{}>>",crate::value::native_type_argument(t)?));}
                if kind==crate::value::NativeGeneric::Mutex {return Some(format!("airr_std::native_value::NativeValue<::std::sync::Arc<::std::sync::Mutex<{}>>>",crate::value::native_type_argument(t)?));}
                if kind==crate::value::NativeGeneric::SendError {return Some(tuple(vec![local_type(t,vector)?]));}
                return Some(format!("airr_std::native_value::NativeValue<::{}<{}>>",kind.path(),crate::value::native_type_argument(t)?));
            }
            Ty::Struct(s) if s.is_native_join_handle() => return Some(format!("airr_std::native_value::NativeValue<Box<dyn airr_std::native_value::NativeJoin<{}>>>", rust_type(&s.0.arguments[0])?)),
            Ty::Struct(s) if s.is_thread_scope() => "()",
            Ty::Struct(s) if s.is_scoped_handle() => {
                return Some(format!(
                    "airr_std::scoped::Task<'_, {}>",
                    rust_type(&s.0.arguments[0])?
                ));
            }
            Ty::Struct(s) if s.rust_path().is_some() => "(&str,)",
            Ty::Struct(s)
                if s.is_box()
                    && (matches!(
                        s.0.arguments[0],
                        Ty::I64
                            | Ty::Usize
                            | Ty::U8
                            | Ty::Char
                            | Ty::Bool
                            | Ty::F64
                            | Ty::String
                            | Ty::Stream(Stream::File)
                    ) || matches!(&s.0.arguments[0], Ty::Struct(inner) if inner.is_box())) =>
            {
                return Some(format!("Box<{}>", local_type(&s.0.arguments[0], vector)?));
            }
            Ty::Struct(s) if s.arena_element().is_some() => return None,
            Ty::Struct(s) if s.is_borrow() || s.is_entry() => {
                return local_type(&s.0.fields[0].ty, vector);
            }
            Ty::Hash(map) => return maps::table_type(map, vector),
            Ty::Vector(element) if scalar_vector(ty) => {
                let item = rust_type(&element.ty())?;
                return Some(match vector {
                    VectorStorage::SharedView => format!("airr_std::ScalarVector<{item}>"),
                    VectorStorage::FixedView => format!("airr_std::FixedVector<{item}>"),
                    VectorStorage::Owned | VectorStorage::Snapshot => format!("Vec<{item}>"),
                });
            }
            Ty::Closure(c) => {
                return Some(tuple(
                    c.0.captures
                        .iter()
                        .map(|f| local_type(&f.ty, vector))
                        .collect::<Option<_>>()?,
                ));
            }
            Ty::Vector(element) => {
                return Some(format!(
                    "airr_std::SharedVector<{}>",
                    local_type(&element.ty(), vector)?
                ));
            }
            Ty::Struct(record) if record.is_array() => {
                let item = local_type(&record.0.arguments[0], vector)?;
                return Some(format!("[{item}; {}]", record.0.fields.len()));
            }
            Ty::Struct(record) if record.named_layout() => return aggregates::record_path(record),
            Ty::Struct(record) if record.is_tuple() || record.0.module != "<builtin>" => {
                return Some(tuple(
                    record
                        .0
                        .fields
                        .iter()
                        .map(|f| local_type(&f.ty, vector))
                        .collect::<Option<_>>()?,
                ));
            }
            Ty::Enum(_) => {
                if let Some(item) = option_item(ty) {
                    return Some(format!("Option<{}>", local_type(item, vector)?));
                }
                let Some((ok, err)) = result_items(ty) else {
                    if let Ty::Enum(e) = ty {
                        return aggregates::enum_type(e, vector);
                    }
                    return None;
                };
                return Some(format!(
                    "Result<{}, {}>",
                    local_type(ok, vector)?,
                    local_type(err, vector)?
                ));
            }
            _ => return None,
        }
        .into(),
    )
}

pub(super) fn option_item(ty: &Ty) -> Option<&Ty> {
    let Ty::Enum(e) = ty else { return None };
    let [some, none] = &e.0.variants[..] else {
        return None;
    };
    let [value] = &some.fields[..] else {
        return None;
    };
    (e.0.name == "Option" && some.name == "Some" && none.name == "None" && none.fields.is_empty())
        .then_some(value)
}

pub(super) fn result_items(ty: &Ty) -> Option<(&Ty, &Ty)> {
    let Ty::Enum(layout) = ty else { return None };
    let [ok, err] = &layout.0.variants[..] else {
        return None;
    };
    let ([value], [error]) = (&ok.fields[..], &err.fields[..]) else {
        return None;
    };
    (layout.0.name == "Result" && ok.name == "Ok" && err.name == "Err").then_some((value, error))
}

pub(super) fn tuple(items: Vec<String>) -> String {
    if items.is_empty() {
        "()".into()
    } else {
        format!("({},)", items.join(", "))
    }
}

fn initial_value(ty: &Ty) -> String {
    // Rust implements Default for tuples of limited arity. AirR tuples can be wider.
    match ty {
        ty if ty.tensor_parts().is_some() || ty.is_dimension() || ty.is_symbolic_shape() || ty.float16().is_some() => "Default::default()".into(),
        ty if ty.graph_inputs(false).is_some() || ty.graph_inputs(true).is_some() || ty.is_tensor_layout() || ty.is_thread_layout() || ty.is_cuda_stream() || ty.is_cuda_graph() => "Default::default()".into(),
        Ty::Struct(s) if s.named_layout() || s.rust_path().is_some() || s.marker_kind().is_some() => "Default::default()".into(),
        Ty::Struct(s) if s.is_entry() || s.is_borrow() => initial_value(&s.0.fields[0].ty),
        Ty::Struct(s) if s.is_box() || s.is_thread_scope() || s.is_scoped_handle() || s.is_native_join_handle() || s.is_native_handle() => {
            "Default::default()".into()
        }
        Ty::Struct(s) if s.is_array() => format!(
            "std::array::from_fn(|_| {})",
            initial_value(&s.0.arguments[0])
        ),
        Ty::Struct(_) | Ty::Closure(_) => tuple(
            ty.fields()
                .unwrap()
                .iter()
                .map(|f| initial_value(&f.ty))
                .collect(),
        ),
        ty if let Some((ok, _)) = result_items(ty) => format!("Ok({})", initial_value(ok)),
        _ => "Default::default()".into(),
    }
}

pub(super) fn take(input: usize) -> String {
    format!("std::mem::take(&mut _value{input})")
}

pub(super) fn value(steps: &[Step], id: usize) -> String {
    if matches!(&steps[id].ty, Ty::Struct(s) if s.marker_kind().is_some()) {
        return format!("_value{id}");
    }
    if matches!(
        steps[id].ty,
        Ty::String
            | Ty::Stream(Stream::File)
            | Ty::RustObject(_)
            | Ty::Regex
            | Ty::BigInt
            | Ty::Nat
            | Ty::ByteView
            | Ty::Struct(_)
            | Ty::Enum(_)
            | Ty::Vector(_)
            | Ty::Closure(_)
            | Ty::Hash(_)
    ) {
        format!("_value{id}.clone()")
    } else {
        format!("_value{id}")
    }
}

// A proven entry update already names its unique allocation. When all map
// uses are such updates or SSA forwarding, the map can live in one Rust
// local; no handle needs to be carried around the loop.
fn local_tables(
    program: &Checked,
    rewrites: &Rewrites,
    live: &[bool],
    returns_value: bool,
) -> bool {
    let is_map = |id: usize| matches!(program.steps[id].ty, Ty::Hash(_));
    !rewrites.word_maps.is_empty()
        && !(returns_value && is_map(program.outputs[0]))
        && !program.blocks[0].arguments.iter().any(|&i| is_map(i))
        && crate::check::graph::entry_once(&program.blocks)
        && program
            .steps
            .iter()
            .enumerate()
            .filter(|(i, s)| live[*i] && !s.analysis_only)
            .all(|(i, s)| {
                if rewrites.word_maps.contains_key(&i) || rewrites.map_lengths.contains_key(&i) {
                    return true;
                }
                match rewrites.instructions.get(&i).unwrap_or(&s.instruction) {
                    #[cfg(feature = "ts")]
                    Instruction::TsCall(..) => false,
                    Instruction::BlockArgument(_) | Instruction::Alias(_) => true,
                    Instruction::Apply(_, inputs) | Instruction::RustCall(_, inputs) => {
                        !is_map(i) && !inputs.iter().any(|&a| is_map(a))
                    }
                    Instruction::Literal(_) => !is_map(i),
                }
            })
}

fn table_access(
    rust: &mut String,
    indent: &str,
    access: &WordAccess,
    args: &[usize],
    local: bool,
) -> String {
    let table = access.allocation;
    match access.operation {
        WordOp::New if local => format!("{{ table{table} = std::collections::HashMap::new(); }}"),
        WordOp::New => "Default::default()".into(),
        WordOp::Read(pair) => {
            let (map, key, default) = (args[0], args[1], args[2]);
            let table = if local {
                table
            } else {
                writeln!(rust, "{indent}let table{pair} = &mut _value{map};").unwrap();
                pair
            };
            writeln!(
                rust,
                "{indent}let slot{pair} = table{table}.entry(_value{key}).or_insert(_value{default});"
            ).unwrap();
            format!("*slot{pair}")
        }
        WordOp::Write(pair) => {
            let (map, item) = (args[0], args[2]);
            if local {
                format!("{{ *slot{pair} = _value{item}; }}")
            } else {
                format!("{{ *slot{pair} = _value{item}; _value{map}.clone() }}")
            }
        }
    }
}

fn unsupported(step: &Step) -> Diagnostic {
    use crate::value::ThreadOp;
    let operation = match &step.instruction {
        #[cfg(feature = "ts")]
        Instruction::TsCall(..) => "TypeScript call".into(),
        Instruction::Apply(Operator::Thread(op), _) => match op {
            ThreadOp::Id => "std::thread::current",
            ThreadOp::Name => "Thread::name",
            ThreadOp::Spawn(..) => "std::thread::spawn",
            ThreadOp::Join(..) => "JoinHandle::join",
            ThreadOp::Scope(..) => "std::thread::scope",
            ThreadOp::ScopedSpawn(..) => "Scope::spawn",
            ThreadOp::ScopeEnd | ThreadOp::ScopeWait(..) | ThreadOp::ScopeMerge(_) => {
                "thread scope exit"
            }
            ThreadOp::Fork(..) => "rayon::join",
            ThreadOp::Collect(..) => "ParallelIterator::collect",
            ThreadOp::Reduce(..) => "ParallelIterator::reduce",
            ThreadOp::Apply => "parallel callback",
            ThreadOp::Cancelled => "parallel cancellation check",
        }
        .into(),
        Instruction::Apply(Operator::Io(op, _), _) => format!("I/O operation {op:?}"),
        Instruction::Apply(Operator::Hash(op), _) => match op {
            HashOp::Finish => "hash input finalization",
            HashOp::Bytes => "structural hash input",
            HashOp::Keys => "hash key traversal",
            HashOp::New(_) => "hash table construction",
            HashOp::Entry(..) => "HashMap::entry",
            HashOp::Get(..) => "HashMap::get",
            HashOp::Previous(_) => "previous hash table value",
            HashOp::Rebind => "hash table assignment",
            HashOp::Entries => "hash table traversal",
            HashOp::Contains => "hash table lookup",
            HashOp::SlotValue => "hash entry read",
            HashOp::Put | HashOp::SetInsert => "hash table insertion",
            HashOp::Ensure => "hash entry insertion",
            HashOp::Replace => "hash entry update",
            HashOp::Remove | HashOp::SetRemove => "hash table removal",
            HashOp::Len => "hash table length",
            HashOp::GetOrDefault => "hash entry lookup with default",
        }
        .into(),
        Instruction::Apply(op, _) => format!("{op:?}"),
        Instruction::RustCall(f, _) => f.path.clone(),
        Instruction::Literal(_) => "literal".into(),
        Instruction::BlockArgument(_) => "block parameter".into(),
        Instruction::Alias(_) => "assignment".into(),
    };
    Diagnostic::new(
        "BackendError",
        step.pos,
        format!("Rust backend cannot emit {operation} for {:?}", step.ty),
    )
    .in_file(&step.source)
}

pub(super) fn script_awaits(program: &Checked) -> bool {
    !program.is_async
        && program
            .steps
            .iter()
            .any(|step| matches!(step.instruction, Instruction::Apply(Operator::Await, _)))
}

enum Context<'a> {
    Program(Option<&'a mut Vec<u64>>),
    Helper,
}

// A local checked body has the caller's ordinary Rust signature. Keep
// anything that needs program-wide state or private types on the full path.
pub(super) fn helper(program: &Checked, name: &str, project: &Project<'_>) -> Option<String> {
    if program.is_async
        || !program.functions.is_empty()
        || !program.workers.is_empty()
        || program.steps.iter().any(|s| {
            s.allocation_bound || matches!(
                s.instruction,
                Instruction::RustCall(..)
                    | Instruction::Apply(
                        Operator::Io(IoOp::SetExitCode, _) | Operator::Tensor(_) | Operator::Await, _
                    )
            )
        })
    {
        return None;
    }
    let mut rust = String::new();
    let mut features = BTreeSet::new();
    aggregates::declarations(project, program, &mut rust, &mut features, None).ok()?;
    if !rust.is_empty() || !features.is_empty() {
        return None;
    }
    body(&mut rust, program, name, true, false, project, Context::Helper).ok()?;
    Some(rust)
}

fn body(
    rust: &mut String,
    program: &Checked,
    name: &str,
    returns_value: bool,
    testing: bool,
    project: &Project<'_>,
    context: Context<'_>,
) -> Result<(), Diagnostic> {
    let scoped_threads = program.steps.iter().any(|s| {
        matches!(
            s.instruction,
            Instruction::Apply(Operator::Thread(crate::value::ThreadOp::Scope(_)), _)
        )
    });
    if program.steps.iter().any(|s| {
                matches!(
                    s.instruction,
                    Instruction::Apply(
                        Operator::Thread(
                            crate::value::ThreadOp::Spawn(..)
                                | crate::value::ThreadOp::Collect(..)
                                | crate::value::ThreadOp::Reduce(..)
                                | crate::value::ThreadOp::Fork(..)
                        ),
                        _
                    )
                )
            })
    {
        let launch = program
            .steps
            .iter()
            .find(|step| matches!(step.instruction, Instruction::Apply(Operator::Thread(_), _)))
            .unwrap_or(&program.steps[0]);
        return Err(unsupported(launch));
    }
    let mut rewrites = Rewrites::analyze(program);
    scalars::scalar_multipliers(program, &mut rewrites);
    let columns = Columns::analyze(program, &rewrites, returns_value);
    if columns.fixed {
        super::columns::reuse_slices(program, &mut rewrites);
    }
    if columns.owned {
        columns.forward_values(program, &mut rewrites);
    }
    let views = if columns.fixed {
        Default::default()
    } else {
        // Snapshot and owned columns use the same Rust Vec type.
        let storage = if columns.owned {
            VectorStorage::Owned
        } else {
            VectorStorage::SharedView
        };
        super::record_views::analyze(program, &mut rewrites, |ty| local_type(ty, storage))
    };
    let mut live = live::values(program, &rewrites);
    let chunks = if columns.owned {
        Default::default()
    } else {
        super::chunks::analyze(program, &rewrites, &mut live, columns.fixed)
    };
    let borrowed = chunks
        .values()
        .filter(|c| c.direct)
        .map(|c| c.cursor.source)
        .collect();
    let moves = if program.steps.iter().any(|s| {
        matches!(
            s.ty,
            Ty::Hash(_) | Ty::Vector(_) | Ty::String | Ty::ByteView | Ty::BigInt | Ty::Nat
        ) || s.ty.tensor_parts().is_some()
    }) {
        live::VecMoves::analyze(program, &mut rewrites, &live, columns.owned, &borrowed)
    } else {
        Default::default()
    };
    let local_tables = local_tables(program, &rewrites, &live, returns_value);
    let steps = &program.steps;
    let qualifier = if program.is_async { "async " } else { "" };
    write!(rust, "{qualifier}fn {name}(").unwrap();
    let helper = matches!(context, Context::Helper);
    let mut parameters = match context {
        Context::Program(parameters) => {
            rust.push_str("_exit_code: &std::cell::Cell<u8>");
            parameters
        }
        Context::Helper => None,
    };
    if parameters.is_some() {
        rust.push_str(", _repl_args: &[u64]");
    }
    for (i, &arg) in program.blocks[0].arguments.iter().enumerate() {
        let mutable = if matches!(
            steps[arg].ty,
            Ty::Hash(_) | Ty::Vector(_) | Ty::String | Ty::ByteView | Ty::BigInt | Ty::Nat
        ) || steps[arg].ty.tensor_parts().is_some()
            || steps[arg].ty.is_cuda_graph()
        {
            "mut "
        } else {
            ""
        };
        if !helper || i > 0 {
            rust.push_str(", ");
        }
        write!(
            rust,
            "{mutable}_value{arg}: {}",
            rust_type(&steps[arg].ty).ok_or_else(|| unsupported(&steps[arg]))?
        )
        .unwrap();
    }
    let result = program.outputs[0];
    let output = if returns_value {
        rust_type(&steps[result].ty).ok_or_else(|| unsupported(&steps[result]))?
    } else {
        "()".into()
    };
    let returned = if returns_value {
        format!("_value{result}")
    } else {
        "()".into()
    };
    writeln!(rust, ") -> Result<{output}, String> {{").unwrap();
    let body_start = rust.len();
    if script_awaits(program) {
        rust.push_str("let mut runtime = airr_std::ScriptRuntime::default();\n");
    }

    let has_files = program.steps.iter().any(|s| files::contains_file(&s.ty));
    if has_files {
        rust.push_str("let mut files = airr_std::scoped_file::Files::default(); let mut native_scopes = airr_std::native_value::NativeScopes::default();\n");
        if parameters.is_some() {
            for &arg in &program.blocks[0].arguments {
                files::borrow_input(&steps[arg].ty, arg, rust)
                    .ok_or_else(|| unsupported(&steps[arg]))?;
            }
        }
    }
    // Checking a higher-order caller can instantiate the same worker several
    // times. Share only identical Rust bodies, including diagnostics and locations.
    let mut workers = Vec::with_capacity(program.workers.len());
    let mut definitions = std::collections::HashMap::new();
    for (i, worker) in program.workers.iter().enumerate() {
        let mut code = String::new();
        body(&mut code, worker, "worker", true, testing, project, Context::Program(None))?;
        let canonical = *definitions.entry(code).or_insert_with_key(|code| {
            rust.push_str(&code.replacen("fn worker(", &format!("fn worker{i}("), 1));
            i
        });
        workers.push(canonical);
    }
    if scoped_threads {
        rust.push_str("std::thread::scope(|thread_scope| {\n");
        scoped::declarations(program, rust)?;
    }
    if name.starts_with("worker") {
        for (i, function) in program.functions.iter().enumerate() {
            body(
                rust,
                function,
                &format!("airr_fn_{i}"),
                true,
                testing,
                project,
                Context::Program(None),
            )?;
        }
    }

    // A retained field can hold an older version across a write. If every
    // scalar-vector projection was forwarded, the cursor only needs its other fields.
    let snapshots = columns.owned
        && steps.iter().enumerate().any(|(i, s)| {
            live[i]
                && !s.analysis_only
                && scalar_vector(&s.ty)
                && matches!(
                    rewrites.instructions.get(&i).unwrap_or(&s.instruction),
                    Instruction::Apply(
                        Operator::Field(_) | Operator::Capture(_) | Operator::Payload(..),
                        _
                    )
                )
        });
    let vector = if snapshots {
        VectorStorage::Snapshot
    } else if columns.owned {
        VectorStorage::Owned
    } else if columns.fixed {
        VectorStorage::FixedView
    } else {
        VectorStorage::SharedView
    };
    // Keep both outputs of the machine's checked operation. Recomputing the
    // sum on the successful edge produces a separate compare and add on arm64.
    let mut overflow_tests = vec![false; steps.len()];
    for (id, step) in steps.iter().enumerate() {
        if live[id]
            && let Some(test) = step.overflow_guard
            && live[test]
        {
            overflow_tests[test] = true;
            writeln!(
                rust,
                "    let mut arithmetic{test}: ({}, bool) = (0, false);",
                rust_type(&step.ty).ok_or_else(|| unsupported(step))?
            )
            .unwrap();
        }
    }
    let mut outer = live::outer_locals(program, &rewrites);
    for (&block, c) in &chunks {
        if c.direct {
            for id in [c.cursor.source, c.cursor.width, c.cursor.offset] {
                outer[id] |= steps[id].block != block;
            }
        }
    }
    let receiver_views =
        rust_calls::ReceiverViews::analyze(program, &rewrites, &live, &mut outer, vector)?;
    let native_records = rust_calls::local_records(program, &rewrites, &live, &outer);
    // A native record may carry a substring through a branch. Keep each
    // possible string owner alive for the lifetime of the borrowed field.
    for (id, step) in steps.iter().enumerate() {
        if live[id]
            && !native_records[id]
            && let Instruction::RustCall(f, args) = &step.instruction
            && let Ok(sig) = &f.signature
            && let RustType::StrRecord(_, origins) = &sig.output
        {
            for &i in origins {
                if steps[args[i]].ty == Ty::String {
                    outer[args[i]] = true;
                }
            }
        }
    }
    let static_inputs = static_str_inputs(program, &rewrites, &live);
    let values = super::flow::Values(steps, &moves, &static_inputs, &receiver_views.types);
    let str_views = local_str_views(
        program,
        &rewrites,
        &live,
        &outer,
        returns_value,
        &native_records,
        &static_inputs,
    );
    // The formatting expression belongs to this panic terminator. Emit the
    // original format arguments directly in Rust's panic macro.
    let panic_messages: BTreeSet<_> = program
        .blocks
        .iter()
        .filter_map(|block| {
            let Some(Terminator::Panic(message)) = block.end else {
                return None;
            };
            super::flow::panic_arguments(&steps[message], steps).map(|_| message)
        })
        .collect();
    let lowering = storage::Lowering::analyze(program, &rewrites, &moves, &live, &outer, vector);
    let elements = &lowering.elements;
    lowering.check_borrows(project, None)?;
    #[cfg(feature = "compiler")]
    if project.cfg.resource_report
        || project.cfg.vc_input.is_some()
        || project.cfg.vc_output.is_some()
    {
        project
            .contracts
            .borrow_mut()
            .record_storage(lowering.loops(name));
    }
    let mut blocks = vec![vec![]; program.blocks.len()];
    for (id, step) in steps
        .iter()
        .enumerate()
        .filter(|(id, s)| !s.analysis_only && live[*id] && !panic_messages.contains(id))
    {
        if elements.omitted.contains(&id)
            || step.block == 0 && matches!(step.instruction, Instruction::BlockArgument(_))
        {
            continue;
        }
        let ty = if let Some(ty) = receiver_views.types.get(&id) {
            ty.clone()
        } else if elements.borrowed(id) {
            format!(
                "&{}",
                local_type(&step.ty, vector).ok_or_else(|| unsupported(step))?
            )
        } else if native_records[id] {
            let Ty::Struct(record) = &step.ty else {
                unreachable!()
            };
            format!("{}<'_>", record.rust_path().unwrap())
        } else if let Some(ty) = views.local_type(id) {
            ty.into()
        } else if str_views[id] {
            "&str".into()
        } else if columns.length_only_masks.contains(&id) {
            "i64".into()
        } else if local_tables && let Ty::Hash(map) = &step.ty {
            if rewrites
                .word_maps
                .get(&id)
                .is_some_and(|a| matches!(a.operation, WordOp::New))
            {
                writeln!(
                    rust,
                    "    let mut table{id}: std::collections::HashMap<{}, {}>;",
                    rust_type(map.key()).ok_or_else(|| unsupported(step))?,
                    map.value()
                        .and_then(rust_type)
                        .ok_or_else(|| unsupported(step))?,
                )
                .unwrap();
            }
            "()".into()
        } else {
            local_type(&step.ty, vector).ok_or_else(|| unsupported(step))?
        };
        if outer[id] && moves.owner(id).is_none_or(|root| root == id) {
            if static_inputs[id] {
                writeln!(rust, "    let mut _static{id}: &'static str = \"\";").unwrap();
            }
            if matches!(step.ty, Ty::Future(_)) {
                writeln!(rust, "    let mut _value{id};").unwrap();
            } else {
                writeln!(
                    rust,
                    "    let mut _value{id}: {ty} = {};",
                    initial_value(&step.ty)
                )
                .unwrap();
            }
        }
        let instruction = rewrites.instructions.get(&id).unwrap_or(&step.instruction);
        if !matches!(instruction, Instruction::BlockArgument(_)) || static_inputs[id] {
            let items = match instruction {
                Instruction::Apply(op, args) => columns.allocation(id, step, op, args),
                _ => None,
            };
            if columns.fixed && items.is_some() {
                writeln!(rust, "    let mut storage{id}: Vec<_>;").unwrap();
            }
            blocks[step.block].push((id, ty, instruction, items));
        }
    }
    let scans = if columns.fixed {
        super::slice_loop::analyze(program, &rewrites, &live)
    } else {
        Default::default()
    };
    super::flow::write(
        rust,
        &program.blocks,
        values,
        &super::flow::Loops { scans, chunks },
        &returned,
        testing,
        |rust, block_id, indent, item| {
            let mut last_site = None;
            let mut previous = None;
            let block = &blocks[block_id];
            #[cfg(feature = "compiler")]
            if !project.cfg.preview.lookup_sites.is_empty() {
                let mut visited = BTreeSet::new();
                for (id, ..) in block {
                    let step = &steps[*id];
                    let site = (step.pos.line, step.pos.column);
                    if let Some(name) = project.cfg.preview.lookup_sites.get(&site)
                        && visited.insert(name) {
                        writeln!(rust, "{indent}eprintln!(\"airr-plan-lookup {name}\");").unwrap();
                    }
                }
            }
            for (index, (id, ty, instruction, items)) in block.iter().enumerate() {
                let id = *id;
                // The checked IR separates the old value and the new table.
                // Rust insert/remove already return that value in one lookup.
                if let Instruction::Apply(Operator::Hash(HashOp::Previous(_)), query) = instruction
                    && let Some((next, _, Instruction::Apply(Operator::Hash(HashOp::Put | HashOp::Remove), update), _)) = block.get(index + 1)
                    && update.starts_with(query)
                    && !rewrites.word_maps.contains_key(&id) && !rewrites.word_maps.contains_key(next)
                    && !receiver_views.releases.contains_key(&id)
                {
                    if !outer[id] {
                        writeln!(rust, "{indent}let _value{id}: {ty};").unwrap();
                    }
                    previous = Some(id);
                    continue;
                }
                let step = &steps[id];
                let site = (&*step.artifact_source, step.pos);
                // Line comments from the growing script would change the cache key.
                if parameters.is_none() && last_site != Some(site) {
                    writeln!(rust, "{indent}{}", project.file_comment(site.0, site.1)).unwrap();
                    last_site = Some(site);
                }
                if let Some(root) = moves.owner(id)
                    && root != id
                {
                    if let Instruction::Apply(
                        op @ (Operator::Append | Operator::ReserveHint),
                        args,
                    ) = instruction
                    {
                        writeln!(
                            rust,
                            "{indent}{}",
                            grow_vec(op, &format!("_value{root}"), args[1])
                        )
                        .unwrap();
                    }
                    continue;
                }
                if let Some(owner) = receiver_views.guards.get(&id) {
                    writeln!(rust, "{indent}let _guard{id} = _value{owner}.get();").unwrap();
                }
                // Parameterize only emitted scalar loads, after checking and
                // specialization. Constants folded into code remain in its key.
                let expr = if let Some(args) = parameters.as_deref_mut()
                    && &*step.source == "<repl>"
                    && let Instruction::Literal(value @ (Value::I64(_) | Value::F64(_))) = instruction
                {
                    let index = args.len();
                    match value {
                        Value::I64(n) => {
                            args.push(*n as u64);
                            format!("_repl_args[{index}] as i64")
                        }
                        Value::F64(bits) => {
                            args.push(*bits);
                            format!("f64::from_bits(_repl_args[{index}])")
                        }
                        _ => unreachable!(),
                    }
                } else if let Some(args) = parameters.as_deref_mut()
                    && &*step.source == "<repl>"
                    && let Instruction::Apply(Operator::CheckResult { diagnostic }, ids) = instruction
                    && let [item] = ids.as_slice()
                {
                    // Changing the binding name can shift the '?' without
                    // changing the query. Report this submission's position.
                    let line = args.len();
                    let column = line + 1;
                    args.extend([step.pos.line as u64, step.pos.column as u64]);
                    let kind = diagnostic.kind();
                    let message = result_message(*diagnostic, &steps[*item].ty, vector)
                        .ok_or_else(|| unsupported(step))?;
                    format!(
                        "if let Err(e) = &_value{item} {{ return Err(format!(\"{kind}  <repl>:{{}}:{{}}  {{}}\", _repl_args[{line}], _repl_args[{column}], {message})); }}"
                    )
                } else if let Some(access) = elements.accesses.get(&id) {
                    elements::expression(steps, id, *access)
                } else if let Some(expr) = receiver_views.expressions.get(&id) {
                    expr.clone()
                } else if static_inputs[id] {
                    // Keep the original pointer even when another consumer
                    // also requires an owned String. Evaluate a Rust call once.
                    if !matches!(instruction, Instruction::BlockArgument(_)) {
                        let source = if let Instruction::Alias(input) = instruction {
                            format!("_static{input}")
                        } else {
                            expression(id, instruction, values, vector, true, &native_records, &workers)
                                .ok_or_else(|| unsupported(step))?
                        };
                        let binding = if outer[id] { "" } else { "let " };
                        writeln!(rust, "{indent}{binding}_static{id} = {source};").unwrap();
                    }
                    if str_views[id] { format!("_static{id}") } else { format!("_static{id}.to_owned()") }
                } else if matches!(item, super::flow::LoopItem::Element(element) if element == id)
                {
                    "element".into()
                } else if let super::flow::LoopItem::Chunk { item, full_width } = item
                    && let Instruction::Apply(Operator::Index, args) = instruction
                    && args[0] == item
                {
                    let at = args[1];
                    if project.unchecked_access
                        && let Some(width) = full_width
                        && let Instruction::Literal(Value::I64(index)) = steps[at].instruction
                        && usize::try_from(index).is_ok_and(|i| i < width)
                    {
                        let load = format!("_value{item}.get_unchecked({index})");
                        let read = if columns.fixed {
                            format!("({load}).get()")
                        } else {
                            format!("*{load}")
                        };
                        format!(
                            "{{ // SAFETY: chunks_exact({width}) yields full slices here and {index} < {width}.\n{indent}    unsafe {{ {read} }} }}"
                        )
                    } else {
                        let copy = if columns.fixed {
                            ".map(std::cell::Cell::get)"
                        } else {
                            ".copied()"
                        };
                        checked_index(
                            &steps[id],
                            "vector",
                            item,
                            at,
                            &format!("_value{item}.get(_value{at} as usize){copy}"),
                        )
                    }
                } else if views.local_type(id) == Some("()") {
                    "()".into()
                } else if let Some(elided) = views.fields.get(&id)
                    && let Instruction::Apply(_, args) = instruction
                {
                    tuple(
                        args.iter()
                            .enumerate()
                            .map(|(i, &arg)| {
                                if elided.contains(&i) {
                                    "()".into()
                                } else {
                                    aggregate_field(
                                        id,
                                        arg,
                                        values,
                                        vector,
                                    )
                                }
                            })
                            .collect(),
                    )
                } else if columns.length_only_masks.contains(&id)
                    && let Instruction::Apply(Operator::Index, args) = instruction
                {
                    let (v, mask) = (args[0], args[1]);
                    let loc = steps[id].runtime_error("ShapeError", "");
                    format!(
                        "airr_std::vector_storage::mask_len(_value{v}.len(), &_value{mask}.as_slice(), {loc:?})?"
                    )
                } else if let Instruction::Apply(Operator::Length, args) = instruction
                    && columns.length_only_masks.contains(&args[0])
                {
                    format!("_value{}", args[0])
                } else if overflow_tests[id]
                    && let Instruction::Apply(op, args) = instruction
                {
                    let method = match op {
                        Operator::AddOverflows => "overflowing_add",
                        Operator::SubOverflows => "overflowing_sub",
                        Operator::MulOverflows => "overflowing_mul",
                        _ => return Err(unsupported(&steps[id])),
                    };
                    writeln!(
                        rust,
                        "{indent}arithmetic{id} = _value{}.{method}(_value{});",
                        args[0], args[1]
                    )
                    .unwrap();
                    format!("arithmetic{id}.1")
                } else if let Some(test) = steps[id].overflow_guard
                    && overflow_tests[test]
                {
                    format!("arithmetic{test}.0")
                } else if !program.is_async
                    && let Instruction::Apply(Operator::Await, args) = instruction
                {
                    format!("runtime.block_on(_value{})?", args[0])
                } else if let Instruction::Apply(Operator::Thread(op), args) = instruction
                    && let Some(expr) = scoped::operation(program, id, op, args, &workers)
                {
                    expr
                } else if has_files
                    && let Instruction::Apply(Operator::Owners(action), args) = instruction
                {
                    files::owners(steps, action, args).ok_or_else(|| unsupported(&steps[id]))?
                } else if let Some(access) = rewrites.word_maps.get(&id)
                    && let Instruction::Apply(_, args) = instruction
                {
                    table_access(rust, indent, access, args, local_tables)
                } else if local_tables && let Some(table) = rewrites.map_lengths.get(&id) {
                    format!("table{table}.len() as i64")
                } else if let Instruction::Apply(Operator::Hash(op), args) = instruction {
                    maps::operation(
                        op,
                        args,
                        steps,
                        vector,
                        args.first().and_then(|&arg| values.take(id, arg)),
                        previous.take(),
                    )
                    .ok_or_else(|| unsupported(&steps[id]))?
                } else if let Instruction::Alias(input) = instruction {
                    if str_views[id] || receiver_views.types.contains_key(&id) {
                        format!("_value{input}")
                    } else {
                        values
                            .take(id, *input)
                            .unwrap_or_else(|| value(steps, *input))
                    }
                } else if let Some(source) = columns.index_source(id) {
                    value(steps, source)
                } else if let Some(items) = items {
                    match vector {
                        VectorStorage::Snapshot | VectorStorage::Owned => items.clone(),
                        VectorStorage::FixedView => {
                            writeln!(rust, "{indent}storage{id} = {items};").unwrap();
                            format!("airr_std::FixedVector::borrow(&mut storage{id})")
                        }
                        VectorStorage::SharedView => {
                            format!("airr_std::ScalarVector::from_vec({items})")
                        }
                    }
                } else if columns.owned
                    && scalar_vector(&steps[id].ty)
                    && let Instruction::Apply(op @ (Operator::Append | Operator::ReserveHint), args) =
                        instruction
                {
                    let input = args[0];
                    let item = args[1];
                    let owner = values.take(id, input).unwrap_or_else(|| value(steps, input));
                    let grow = grow_vec(op, "items", item);
                    format!("{{ let mut items = {owner}; {grow} items }}")
                } else if let Instruction::Apply(Operator::AsBytes, args) = instruction
                    && let Some(owner) = values.take(id, args[0])
                {
                    format!("airr_std::ByteView::from({owner})")
                } else if let Instruction::Apply(Operator::Slice, args) = instruction
                    && (steps[id].ty == Ty::ByteView
                        || vector == VectorStorage::SharedView
                        || !scalar_vector(&steps[id].ty))
                    && let Some(owner) = values.take(id, args[0])
                {
                    let (lo, hi) = (args[1], args[2]);
                    let loc = steps[id].runtime_error(
                        "IndexError",
                        "slice requires 0 <= start <= end <= vector length",
                    );
                    format!("{owner}.into_slice(_value{lo}, _value{hi}).ok_or({loc:?})?")
                } else if matches!(steps[id].ty, Ty::Vector(_))
                    && (vector == VectorStorage::SharedView || !scalar_vector(&steps[id].ty))
                    && let Instruction::Apply(
                        op @ (Operator::SetElement
                        | Operator::StoreElement
                        | Operator::Append
                        | Operator::ReserveHint
                        | Operator::ExtendPrefix),
                        args,
                    ) = instruction
                {
                    let owner = values
                        .take(id, args[0])
                        .unwrap_or_else(|| value(steps, args[0]));
                    let tail = value(steps, *args.last().unwrap());
                    match op {
                        Operator::Append => format!("{owner}.append({tail})"),
                        Operator::ReserveHint => format!("{owner}.reserve_hint({tail})"),
                        Operator::ExtendPrefix => format!("{owner}.extend_prefix({tail})"),
                        _ => {
                            let index = args[1];
                            let loc = steps[id].runtime_error("IndexError", "");
                            format!(
                                "{owner}.store_element(_value{index}, {tail}).map_err(|e| format!(\"{{}}{{e}}\", {loc:?}))?"
                            )
                        }
                    }
                } else {
                    expression(
                        id,
                        instruction,
                        values,
                        vector,
                        str_views[id] || receiver_views.types.contains_key(&id),
                        &native_records,
                        &workers,
                    )
                    .ok_or_else(|| unsupported(&steps[id]))?
                };
                if outer[id] {
                    writeln!(rust, "{indent}_value{id} = {expr};").unwrap();
                } else {
                    let mutable = if matches!(
                        steps[id].ty,
                        Ty::Hash(_)
                            | Ty::Vector(_)
                            | Ty::String
                            | Ty::ByteView
                            | Ty::BigInt
                            | Ty::Nat
                    ) || steps[id].ty.tensor_parts().is_some()
                        || steps[id].ty.is_cuda_graph()
                        || matches!(instruction, Instruction::Apply(Operator::Hash(HashOp::SetInsert | HashOp::SetRemove), _))
                        || matches!(&steps[id].instruction, Instruction::RustCall(f, _) if
                        f.signature.as_ref().is_ok_and(|sig| sig.has_writebacks()))
                    {
                        "mut "
                    } else {
                        ""
                    };
                    writeln!(rust, "{indent}let {mutable}_value{id}: {ty} = {expr};").unwrap();
                }
                if let Some(guards) = receiver_views.releases.get(&id) {
                    for guard in guards {
                        writeln!(rust, "{indent}drop(_guard{guard});").unwrap();
                    }
                }
            }
            Ok::<(), Diagnostic>(())
        },
    )?;
    if scoped_threads {
        rust.push_str("})\n");
    }
    if helper && rust[body_start..].contains("airr_std::") {
        rust.insert_str(body_start, "    use airr_host_std as airr_std;\n");
    }
    rust.push_str("}\n\n");
    Ok(())
}

fn grow_vec(op: &Operator, owner: &str, item: usize) -> String {
    if *op == Operator::Append {
        format!("{owner}.push(_value{item});")
    } else {
        format!(
            "if let Ok(n) = usize::try_from(_value{item}) {{ let _ = {owner}.try_reserve_exact(n); }}"
        )
    }
}

// A borrowed str can keep its native representation inside a basic block.
// Only &'static str arguments need a view that can cross arbitrary CFG edges.
// Follow their aliases and all incoming values, including loop back edges.
fn static_str_inputs(program: &Checked, rewrites: &Rewrites, live: &[bool]) -> Vec<bool> {
    let mut needed = vec![false; program.steps.len()];
    let mut work = Vec::new();
    let instruction = |i: usize| rewrites.instructions.get(&i).unwrap_or(&program.steps[i].instruction);
    for (i, &used) in live.iter().enumerate() {
        if used && let Instruction::RustCall(f, args) = instruction(i)
            && let Ok(sig) = &f.signature
        {
            for ((_, ty), &arg) in sig.inputs.iter().zip(args) {
                if matches!(ty, RustType::StaticStr) {
                    work.push(arg);
                }
            }
        }
    }
    while let Some(i) = work.pop() {
        if std::mem::replace(&mut needed[i], true) {
            continue;
        }
        match instruction(i) {
            Instruction::Alias(input) => work.push(*input),
            Instruction::BlockArgument(slot) => {
                for block in &program.blocks {
                    if let Some(Terminator::Jump { to, args }) = &block.end
                        && *to == program.steps[i].block
                    {
                        work.push(args[*slot]);
                    }
                }
            }
            _ => {}
        }
    }
    needed
}

// Propagate ownership requirements backwards through print/aliases. A value
// passed out of the block or to an owning consumer is materialized at its call.
fn local_str_views(
    program: &Checked,
    rewrites: &Rewrites,
    live: &[bool],
    outer: &[bool],
    returns_value: bool,
    native_records: &[bool],
    static_inputs: &[bool],
) -> Vec<bool> {
    let mut views = vec![false; program.steps.len()];
    let returns_view = |op: &Instruction| match op {
        Instruction::RustCall(f, ids) => f.signature.as_ref().is_ok_and(|s| {
            // A record passed by value carries the caller's string lifetime.
            // A reference to a temporary wrapper can only live inside the call.
            s.output.is_str_view() && s.inputs.iter().zip(ids).all(|((_, t), &arg)| {
                !matches!(t, RustType::Shared(inner) if inner.record().is_some()) || native_records[arg]
            })
        }),
        Instruction::Apply(Operator::Field(_), ids) => matches!(&program.steps[ids[0]].ty,
                Ty::Struct(s) if s.rust_path().is_some()),
        _ => false,
    };
    if !program
        .steps
        .iter()
        .any(|s| s.static_text || returns_view(&s.instruction))
    {
        return views;
    }
    let mut owned: Vec<_> = outer.iter().zip(static_inputs).map(|(&o, &s)| o && !s).collect();
    if returns_value {
        for &id in &program.outputs {
            owned[id] = true;
        }
    }
    for block in &program.blocks {
        if let Some(crate::check::Terminator::Jump { to, args }) = &block.end {
            for (&id, &dest) in args.iter().zip(&program.blocks[*to].arguments) {
                owned[id] |= !static_inputs[dest];
            }
        }
    }
    let instruction = |i: usize| {
        rewrites
            .instructions
            .get(&i)
            .unwrap_or(&program.steps[i].instruction)
    };
    for (i, step) in program.steps.iter().enumerate().rev() {
        if !live[i] || step.analysis_only {
            continue;
        }
        let op = instruction(i);
        for (index, &arg) in op.inputs().iter().enumerate() {
            let needs_owner = match op {
                Instruction::RustCall(f, _) => {
                    match &f.signature.as_ref().unwrap().inputs[index].1 {
                        RustType::StaticStr => false,
                        RustType::Str => {
                            f.retain_str_inputs
                                || (!native_records[i]
                                    && f.signature.as_ref().unwrap().output.record().is_some())
                        }
                        RustType::DynTrait(tr) => !tr.accepts(&Ty::String),
                        _ => true,
                    }
                }
                Instruction::Alias(_) if static_inputs[i] => false,
                Instruction::Apply(Operator::Print | Operator::BorrowStr, _)
                | Instruction::Alias(_) => owned[i],
                Instruction::Apply(
                    Operator::Nchar | Operator::StringLen
                    | Operator::Format(_)
                    | Operator::PrintFormatted(..)
                    | Operator::TypeOf
                    | Operator::TypeName
                    | Operator::AssertEq
                    | Operator::AssertNe
                    | Operator::Eq
                    | Operator::Ne,
                    _,
                ) => false,
                _ => true,
            };
            owned[arg] |= needs_owner;
        }
    }
    for (i, step) in program.steps.iter().enumerate() {
        if !owned[i] && live[i] && !step.analysis_only {
            let op = instruction(i);
            views[i] = static_inputs[i] || step.static_text && matches!(op, Instruction::Literal(_))
                || returns_view(op)
                || match op {
                    Instruction::Alias(arg) => views[*arg],
                    Instruction::Apply(Operator::Print | Operator::BorrowStr, args) => {
                        views[args[0]]
                    }
                    _ => false,
                };
        }
    }
    views
}

pub(super) fn scalar_constant(value: &Value) -> Option<String> {
    Some(match value {
        Value::Nat(n) if n.as_str() == "0" => "airr_host_std::Nat::default()".into(),
        Value::Nat(n) => format!("airr_host_std::Nat::decimal({:?})", n.as_str()),
        Value::Usize(n) => format!("{n}usize"),
        Value::Isize(n) => format!("{n}isize"),
        Value::I8(n) => format!("{n}i8"),
        Value::I16(n) => format!("{n}i16"),
        Value::I128(n) => format!("{}i128", n.signed()),
        Value::U16(n) => format!("{n}u16"),
        Value::U128(n) => format!("{}u128", n.bits()),
        Value::F32(bits) => format!("f32::from_bits({bits})"),
        Value::I64(n) => format!("{n}i64"),
        Value::I32(n) => format!("{n}i32"),
        Value::U64(n) => format!("{n}u64"),
        Value::U32(n) => format!("{n}u32"),
        Value::Type(ty) => format!("{:?}", format!("{ty:?}")),
        Value::F64(bits) => format!("f64::from_bits({bits})"),
        Value::Char(ch) => format!("{:?}", ch.0),
        Value::U8(n) => format!("{n}u8"),
        Value::Bool(b) => b.to_string(),
        Value::Null => "()".into(),
        Value::String(s) => owned_text(s.as_str()),
        _ => return None,
    })
}

fn constant_literal(value: &Value, vector: VectorStorage) -> Option<String> {
    Some(match value {
        Value::Hash(table, _, items) if items.0.is_empty() => {
            format!("std::collections::{}::new()", table.name())
        }
        Value::Hash(map, _, items) => {
            // Byte-vector keys use Vec<u8> in the emitted table.
            let storage = if matches!(map.key(), Ty::Vector(crate::value::Element::U8)) {
                VectorStorage::Owned
            } else {
                vector
            };
            let entries = items.0.chunks_exact(map.0.len())
                .map(|entry| {
                    let key = constant_literal(&entry[0], storage)?;
                    if let Some(item) = entry.get(1) {
                        Some(format!("({key}, {})", constant_literal(item, vector)?))
                    } else {
                        Some(key)
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            format!("std::collections::{}::from([{}])", map.name(), entries.join(", "))
        }
        Value::Vector(_, items) | Value::Struct(_, items) | Value::Variant(_, _, items) => {
            let slots = items
                .0
                .iter()
                .map(|item| constant_literal(item, vector))
                .collect::<Option<Vec<_>>>()?;
            match value {
                Value::Vector(..) => {
                    let items = format!("vec![{}]", slots.join(", "));
                    if scalar_vector(&value.ty()) {
                        match vector {
                            VectorStorage::SharedView => {
                                format!("airr_std::ScalarVector::from_vec({items})")
                            }
                            VectorStorage::Owned | VectorStorage::Snapshot => items,
                            VectorStorage::FixedView => return None,
                        }
                    } else {
                        format!("airr_std::SharedVector::from_vec({items})")
                    }
                }
                Value::Struct(s, _) if s.is_array() => format!("[{}]", slots.join(", ")),
                Value::Struct(s, _) => aggregates::construct(s, slots),
                Value::Variant(e, tag, _) => {
                    let name = aggregates::variant(&Ty::Enum(e.clone()), *tag)?;
                    if slots.is_empty() {
                        name
                    } else {
                        format!("{name}({})", slots.join(", "))
                    }
                }
                _ => tuple(slots),
            }
        }
        _ => return scalar_constant(value),
    })
}

fn expression(
    id: usize,
    instruction: &Instruction,
    values: super::flow::Values<'_>,
    vector: VectorStorage,
    str_view: bool,
    native_records: &[bool],
    workers: &[usize],
) -> Option<String> {
    let steps = values.0;
    Some(match instruction {
        Instruction::Literal(Value::String(s)) if str_view => format!("{s:?}"),
        Instruction::Literal(Value::Regex(r)) => {
            format!(
                "airr_std::pattern::Pattern::new({:?}).expect(\"checked regex literal\")",
                r.text.as_str()
            )
        }
        Instruction::Literal(Value::Nat(n)) if n.as_str() == "0" => "airr_std::Nat::default()".into(),
        Instruction::Literal(Value::Nat(n)) => format!("airr_std::Nat::decimal({:?})", n.as_str()),
        Instruction::Literal(Value::BigInt(n)) => {
            format!(
                "{:?}.parse::<airr_std::BigInt>().expect(\"checked BigInt literal\")",
                n.as_str()
            )
        }
        Instruction::Literal(Value::Closure(_, fields)) if fields.0.is_empty() => "()".into(),
        Instruction::Literal(Value::Vector(_, items)) if items.0.is_empty() => {
            "Default::default()".into()
        }
        Instruction::Alias(input) => value(steps, *input),
        Instruction::Literal(value) => constant_literal(value, vector)?,
        Instruction::Apply(Operator::Field(field), args) if native_records[args[0]] => {
            let text = format!("_value{}.r#{field}", args[0]);
            if str_view {
                text
            } else {
                format!("String::from({text})")
            }
        }
        Instruction::Apply(op, args) => {
            return operation(id, op, args, values, vector, str_view);
        }
        Instruction::RustCall(function, ids) => {
            return rust_calls::call(id, function, ids, values, vector, str_view, native_records, workers);
        }
        _ => return None,
    })
}

fn checked_index(step: &Step, kind: &str, view: usize, at: usize, get: &str) -> String {
    let prefix = step.runtime_error("IndexError", "");
    format!(
        r#"{get}
                    .ok_or_else(|| format!("{{}}index {{}} outside {kind} of length {{}}", {prefix:?}, _value{at}, _value{view}.len()))?"#
    )
}

pub(super) fn rust_api_type(ty: &RustType) -> Option<String> {
    Some(match ty {
        RustType::Scalar(ty) => return rust_type(ty),
        RustType::Slot(_) | RustType::IteratorItem => return None,
        RustType::Collection(kind, args) => format!(
            "{}<{}>",
            kind.path(),
            args.iter()
                .map(rust_api_type)
                .collect::<Option<Vec<_>>>()?
                .join(", ")
        ),
        RustType::Object(o) => o.path().into(),
        RustType::Opaque(s) => s.opaque_path()?.into(),
        RustType::Generic(k, t) => format!("::{}<{}>", k.path(), rust_api_type(t)?),
        RustType::ByteView => "&[u8]".into(),
        RustType::OsView(view) => format!("&{}", view.path()),
        RustType::Array(t, n) => format!("[{}; {}]", rust_api_type(t)?, n.fixed()?),
        RustType::StrRecord(record, _) => format!("{}<'_>", record.rust_path()?),
        RustType::OwnedStrView
        | RustType::Str
        | RustType::TextArgument(_)
        | RustType::BorrowedStr(_) => "&str".into(),
        RustType::StaticStr => "&'static str".into(),
        RustType::StringSlice => "&[std::string::String]".into(),
        RustType::Cloned(t) => format!("&{}", rust_api_type(t)?),
        RustType::Slice(t) | RustType::SliceSnapshot(t) => format!("&[{}]", rust_api_type(t)?),
        RustType::Mutable(t) => match &**t {
            RustType::Slice(item) => format!("&mut [{}]", rust_api_type(item)?),
            _ => format!("&mut {}", rust_api_type(t)?),
        },
        RustType::DynTrait(kind) => kind.rust_parameter().unwrap_or_else(|| "_".into()),
        RustType::MutDynTrait(_) => return None,
        RustType::String => "std::string::String".into(),
        RustType::Shared(item) => format!("&{}", rust_api_type(item)?),
        RustType::Option(item) => format!("Option<{}>", rust_api_type(item)?),
        RustType::Parameter | RustType::OrderedParameter => return None,
        RustType::Tuple(fields) => tuple(fields.iter().map(rust_api_type).collect::<Option<_>>()?),
        RustType::Result(ok, err) => {
            format!("Result<{}, {}>", rust_api_type(ok)?, rust_api_type(err)?)
        }
    })
}

fn rust_result(ty: &RustType, name: &str, vector: VectorStorage) -> String {
    match ty {
        RustType::OsView(_) => {
            format!("airr_std::native_value::NativeValue::new(airr_std::native_value::NativePath::new(({name}).to_owned()))")
        }
        RustType::Array(t, _) => rust_result(
            &RustType::Collection(crate::rust_crates::Container::Vec, vec![(**t).clone()]),
            &format!("Vec::from({name})"),
            vector,
        ),
        RustType::SliceSnapshot(t) => rust_result(
            &RustType::Collection(crate::rust_crates::Container::Vec, vec![(**t).clone()]),
            &format!("({name}).to_vec()"),
            vector,
        ),
        RustType::Generic(crate::value::NativeGeneric::SendError, t) => {
            tuple(vec![rust_result(t, &format!("{name}.0"), vector)])
        }
        RustType::Generic(crate::value::NativeGeneric::Mutex, _) => format!("airr_std::native_value::NativeValue::new(::std::sync::Arc::new({name}))"),
        RustType::Generic(crate::value::NativeGeneric::PhantomData, _) => name.into(),
        RustType::Generic(_, _) => format!("airr_std::native_value::NativeValue::new({name})"),
        RustType::Cloned(t) => rust_result(t, &format!("(*({name})).clone()"), vector),
        RustType::String => name.into(),
        RustType::Collection(crate::rust_crates::Container::Vec, args) => {
            if matches!(vector, VectorStorage::SharedView | VectorStorage::FixedView)
                || !matches!(
                    args.as_slice(),
                    [RustType::Scalar(
                        Ty::I64 | Ty::Usize | Ty::F64 | Ty::U8 | Ty::Char | Ty::Bool
                    )]
                )
            {
                // Nested vectors (e.g. directory rows) need their own AirR
                // storage before the outer collection can be wrapped.
                let item = rust_result(&args[0], "element", vector);
                if item != "element" {
                    format!("airr_std::SharedVector::from_native_vec({name}.into_iter().map(|element| {item}).collect())")
                } else {
                    format!("airr_std::SharedVector::from_native_vec({name})")
                }
            } else {
                name.to_string()
            }
        }
        RustType::Object(crate::value::RustObject::PathBuf | crate::value::RustObject::OsString) =>
            format!("airr_std::native_value::NativeValue::new(airr_std::native_value::NativePath::new({name}))"),
        RustType::Object(crate::value::RustObject::Chars) => format!(
            "airr_std::native_value::NativeValue::new(airr_std::native_value::OwnedChars::new({name}))"
        ),
        RustType::Object(_) | RustType::Opaque(_) => format!("airr_std::native_value::NativeValue::new({name})"),
        RustType::ByteView => format!("airr_std::ByteView::from({name})"),
        RustType::OwnedStrView | RustType::StaticStr | RustType::BorrowedStr(_) => {
            format!("String::from({name})")
        }
        RustType::Option(t) => {
            let result = rust_result(t, "v", vector);
            if result == "v" {
                name.into()
            } else {
                format!("{name}.map(|v| {result})")
            }
        }
        RustType::Result(ok, err) => {
            let (ok, err) = (rust_result(ok, "v", vector), rust_result(err, "v", vector));
            let mut value = name.to_owned();
            if ok != "v" {
                write!(value, ".map(|v| {ok})").unwrap();
            }
            if err != "v" {
                write!(value, ".map_err(|v| {err})").unwrap();
            }
            value
        }
        RustType::Tuple(fields) => {
            let mut changed = false;
            let fields = fields.iter().enumerate().map(|(i, ty)| {
                let field = format!("{name}.{i}");
                let result = rust_result(ty, &field, vector);
                changed |= result != field;
                result
            }).collect();
            if changed { tuple(fields) } else { name.into() }
        }
        _ => name.into(),
    }
}

pub(super) fn cursor_field(ty: &Ty, index: usize) -> String {
    match ty {
        Ty::Struct(record) => aggregates::field(record, index),
        _ => index.to_string(),
    }
}

fn aggregate_field(
    site: usize,
    id: usize,
    values: super::flow::Values<'_>,
    vector: VectorStorage,
) -> String {
    let steps = values.0;
    if vector == VectorStorage::Owned && scalar_vector(&steps[id].ty) {
        "Default::default()".into()
    } else if matches!(steps[id].ty, Ty::Vector(_))
        && (!scalar_vector(&steps[id].ty) || vector == VectorStorage::SharedView)
        && matches!(&steps[site].instruction, Instruction::Apply(Operator::Construct(record), _)
            if record.is_slice_iter())
        && !values.3.contains_key(&id)
    {
        // A cursor and its source share storage even in the CFG backend.
        // Subsequent cursor copies only need their own index.
        format!("_value{id}.freeze().into_local()")
    } else {
        values.take(site, id).unwrap_or_else(|| value(steps, id))
    }
}

fn result_message(diagnostic: ResultDiagnostic, ty: &Ty, vector: VectorStorage) -> Option<String> {
    let (_, err) = result_items(ty)?;
    if diagnostic != ResultDiagnostic::Generic {
        let kind = diagnostic.kind();
        let message = match err {
            Ty::Struct(s) => aggregates::field(s, 0),
            _ => "0".into(),
        };
        Some(format!("airr_std::propagated_error({kind:?}, &e.{message})"))
    } else if *err == Ty::String {
        Some("e".to_owned())
    } else {
        aggregates::display(err, "e", vector)
    }
}

fn operation(
    site: usize,
    op: &Operator,
    args: &[usize],
    values: super::flow::Values<'_>,
    vector: VectorStorage,
    str_view: bool,
) -> Option<String> {
    let steps = values.0;
    let step = &steps[site];
    let error = |kind, message| step.runtime_error(kind, message);
    if let Some(expr) = super::numeric::expression(
        op,
        step,
        |i| &steps[args[i]].ty,
        |i| format!("_value{}", args[i]),
        |kind, msg| format!("{:?}.to_owned()", error(kind, msg)),
    ) {
        return Some(expr);
    }
    if let Some(code) = vectors::operation(step, op, args, steps, vector) {
        return Some(code);
    }
    let display = |ty: &Ty, id: usize| aggregates::display(ty, &format!("&_value{id}"), vector);
    // Rust storage equality on CUDA only denotes a shared allocation. AirR
    // compares numerical values and requires an explicit transfer for that.
    let comparison = |a: usize, sign: &str, b: usize| {
        // type_of displays the short name. Two modules can both define
        // Price, so compare the checked types while they are available.
        if steps[a].ty == Ty::Type {
            let reflected = |mut id: usize| loop {
                match &steps[id].instruction {
                    Instruction::Alias(input) => id = *input,
                    Instruction::Apply(Operator::TypeOf, args) => break Some(&steps[args[0]].ty),
                    Instruction::Literal(Value::Type(ty)) => break Some(ty),
                    _ => break None,
                }
            };
            if let (Some(left), Some(right)) = (reflected(a), reflected(b)) {
                return (if sign == "==" { left == right } else { left != right }).to_string();
            }
        }
        let expr = format!("_value{a} {sign} _value{b}");
        if matches!(steps[a].ty.tensor_parts(), Some((crate::value::TensorKind::Value, _))) {
            let message = error("BackendError", "tensor comparison requires to_cpu for device values");
            format!("{{ if _value{a}.host_slice().is_err() || _value{b}.host_slice().is_err() {{ return Err({message:?}.into()); }} {expr} }}")
        } else {
            expr
        }
    };
    let field = |id| aggregate_field(site, id, values, vector);
    match (op, args) {
        (Operator::Tensor(op), _) => tensor::operation(site, op, args, steps, vector),
        (Operator::Regex(op), _) => scalars::regex(step, *op, args),
        (Operator::Nat(op), [a, rest @ ..]) => {
            let b = rest.first().map(|b| format!("_value{b}"));
            natural(*op, &format!("_value{a}"), b.as_deref())
        }
        (Operator::Big(op), _) => scalars::bigint(step, *op, args, |id| values.take(site, id), steps),
        (Operator::TypeName, [id]) => Some(format!(
            "String::from({:?})",
            steps[*id].ty.r_name()
        )),
        (Operator::TypeOf, [id]) => Some(format!("{:?}", format!("{:?}", steps[*id].ty))),
        (Operator::MutexLock(_), [id]) => Some(format!("airr_std::native_value::HeldLock::lock(::std::sync::Arc::clone(&*_value{id}.get())).map(airr_std::native_value::NativeValue::new).map_err(|guard| (airr_std::native_value::NativeValue::new(guard),))")),
        (Operator::GuardRead, [id]) => Some(format!("*_value{id}.get().value()")),
        (Operator::GuardWrite, [id, val]) => Some(format!("{{ *_value{id}.get_mut().value_mut() = _value{val}; _value{id}.clone() }}")),
        (Operator::BoxNew(_), [id]) => Some(format!("Box::new({})", value(steps, *id))),
        (Operator::BoxErase(_), [id]) => Some(value(steps, *id)),
        (Operator::BoxRead(_) | Operator::BoxTake(..), [id]) => {
            Some(format!("(*_value{id}).clone()"))
        }
        (Operator::Owners(_), _) => Some("()".into()),
        (Operator::Eq | Operator::Ne, [a, b])
            if steps[*a].ty == steps[*b].ty
                && step.ty == Ty::Bool
                && matches!(
                    steps[*a].ty,
                    Ty::Struct(_) | Ty::Enum(_) | Ty::Hash(_) | Ty::ByteView | Ty::Regex | Ty::Type | Ty::Null
                ) =>
        {
            let sign = if *op == Operator::Eq { "==" } else { "!=" };
            Some(comparison(*a, sign, *b))
        }
        (Operator::StringCmp, [a, b]) => Some(format!("(_value{a}.cmp(&_value{b}) as i64)")),
        (Operator::StringRange(_), [text, start, end]) => Some(format!("_value{text}.get(_value{start}.._value{end}).map(::std::string::String::from)")),
        (Operator::StartsWith, [text, prefix]) => {
            Some(format!("_value{text}.starts_with(&*_value{prefix})"))
        }
        (Operator::ParseInt | Operator::ParseFloat, [v]) => {
            let t = if *op == Operator::ParseInt {
                "i64"
            } else {
                "f64"
            };
            let loc = error("ParseError", "");
            Some(format!(
                "_value{v}.parse::<{t}>().map_err(|e| format!(\"{{}}invalid {t} {{:?}}: {{e}}\", {loc:?}, _value{v}))?"
            ))
        }
        (Operator::Variant(_, 0), [item]) if option_item(&step.ty).is_some() => {
            Some(format!("Some({})", field(*item)))
        }
        (Operator::Variant(_, 1), []) if option_item(&step.ty).is_some() => Some("None".into()),
        (Operator::Discriminant, [item]) if option_item(&steps[*item].ty).is_some() => {
            Some(format!("i64::from(_value{item}.is_none())"))
        }
        (Operator::Variant(_, tag @ (0 | 1)), [item]) if result_items(&step.ty).is_some() => {
            let name = if *tag == 0 { "Ok" } else { "Err" };
            Some(format!("{name}({})", field(*item)))
        }
        (Operator::Discriminant, [item]) if result_items(&steps[*item].ty).is_some() => {
            Some(format!("i64::from(_value{item}.is_err())"))
        }
        (Operator::Payload(tag @ (0 | 1), 0), [item])
            if result_items(&steps[*item].ty).is_some() =>
        {
            let name = if *tag == 0 { "Ok" } else { "Err" };
            Some(format!(
                "match &_value{item} {{ {name}(item) => item.clone(), _ => unreachable!() }}"
            ))
        }
        (Operator::CheckResult { diagnostic }, [item]) => {
            let message = result_message(*diagnostic, &steps[*item].ty, vector)?;
            let prefix = error(diagnostic.kind(), "");
            Some(format!(
                "if let Err(e) = &_value{item} {{ return Err(format!(\"{{}}{{}}\", {prefix:?}, {message})); }}"
            ))
        }
        (Operator::Unwrap, [item]) if result_items(&steps[*item].ty).is_some() => {
            let message = error("Panic", "called Result::unwrap on Err");
            Some(format!(
                "_value{item}.as_ref().map_err(|_| {message:?}.to_owned())?.clone()"
            ))
        }
        (Operator::Unwrap, [item]) => {
            let message = error("Panic", "called Option::unwrap on None");
            if values.3.contains_key(item) {
                return Some(format!("_value{item}.ok_or_else(|| {message:?}.to_owned())?"));
            }
            Some(format!(
                "_value{item}.as_ref().ok_or_else(|| {message:?}.to_owned())?.clone()"
            ))
        }
        (Operator::Payload(0, 0), [item]) if values.3.contains_key(item) =>
            Some(format!("_value{item}.expect(\"matched Some\")")),
        (Operator::Payload(0, 0), [item]) if option_item(&steps[*item].ty).is_some() => Some(
            format!("_value{item}.as_ref().expect(\"matched Some\").clone()"),
        ),
        (Operator::Variant(_, tag), fields) => {
            let name = aggregates::variant(&step.ty, *tag)?;
            let args = fields.iter().copied().map(field).collect::<Vec<_>>();
            Some(if args.is_empty() {
                name
            } else {
                format!("{name}({})", args.join(", "))
            })
        }
        (Operator::Discriminant | Operator::Payload(..), _) => aggregates::enum_op(op, args, steps),
        (Operator::Capture(i), [closure]) => Some(format!("_value{closure}.{i}.clone()")),
        (Operator::Construct(record), fields) if record.is_array() => {
            Some(format!("[{}]", fields.iter().copied().map(field).collect::<Vec<_>>().join(", ")))
        }
        (Operator::Construct(s), fields) => Some(aggregates::construct(s, fields.iter().copied().map(field).collect())),
        (Operator::Closure(_), fields) => {
            Some(tuple(fields.iter().copied().map(field).collect()))
        }
        (Operator::BorrowStr, [borrow]) if str_view => Some(format!("_value{borrow}")),
        (Operator::BorrowStr | Operator::CopyBorrowed, [borrow]) => Some(value(steps, *borrow)),
        (Operator::Field(field), [record]) => {
            let Ty::Struct(layout) = &steps[*record].ty else {
                return None;
            };
            let index = layout.0.fields.iter().position(|f| &f.name == field)?;
            if layout.is_array() {
                return Some(format!("_value{record}[{index}].clone()"));
            }
            if layout.rust_path().is_some() {
                return Some(if str_view { format!("_value{record}.0") } else { format!("_value{record}.0.to_owned()") });
            }
            if layout.is_borrow() || layout.is_entry() {
                return (index == 0).then(|| value(steps, *record));
            }
            if matches!(steps[*record].instruction,
                Instruction::Apply(Operator::Hash(HashOp::SetInsert | HashOp::SetRemove), _))
            {
                return Some(if index == 0 {
                    format!("_value{record}.0")
                } else if values.1.step(site, *record) {
                    format!("std::mem::take(&mut _value{record}.1)")
                } else {
                    format!("_value{record}.1.clone()")
                });
            }
            // rust_writebacks extracts each changed argument exactly once.
            if index > 0 && matches!(layout.0.fields[index].ty, Ty::String | Ty::Vector(_) | Ty::Hash(_))
                && matches!(&steps[*record].instruction, Instruction::RustCall(f,_) if f.signature.as_ref().is_ok_and(|s|s.has_writebacks())) {
                return Some(format!("std::mem::take(&mut _value{record}.{index})"));
            }
            Some(format!("_value{record}.{}.clone()", aggregates::field(layout, index)))
        }
        (Operator::Await, [id]) => Some(format!("_value{id}.await?")),
        (Operator::Call(function), args) => {
            let mut params = vec!["_exit_code".to_owned()];
            params.extend(args.iter().map(|&id| value(steps, id)));
            let call = format!("airr_fn_{}({})", function.index, params.join(", "));
            Some(if matches!(function.output, Ty::Future(_)) {
                call
            } else {
                format!("{call}?")
            })
        }
        (
            Operator::Eq | Operator::Ne | Operator::Lt | Operator::Le | Operator::Gt | Operator::Ge,
            [left, right],
        ) if steps[*left].ty == steps[*right].ty
            && matches!(
                steps[*left].ty,
                Ty::I64 | Ty::Usize | Ty::RustNumber(_) | Ty::U8 | Ty::Bool | Ty::String | Ty::Char | Ty::F64
            ) =>
        {
            let symbol = match op {
                Operator::Eq => "==",
                Operator::Ne => "!=",
                Operator::Lt => "<",
                Operator::Le => "<=",
                Operator::Gt => ">",
                Operator::Ge => ">=",
                _ => unreachable!(),
            };
            Some(format!("_value{left} {symbol} _value{right}"))
        }
        (Operator::AsBytes, [text]) => {
            Some(format!("airr_std::ByteView::from(_value{text}.clone())"))
        }
        (Operator::Char(CharOp::Next), [text, byte]) => {
            Some(format!("airr_std::next_char(&_value{text}, _value{byte})"))
        }
        (Operator::Char(op), [ch]) => Some(match op {
            CharOp::IsAlphabetic => format!("_value{ch}.is_alphabetic()"),
            CharOp::IsAlphanumeric => format!("_value{ch}.is_alphanumeric()"),
            CharOp::IsAsciiAlphabetic => format!("_value{ch}.is_ascii_alphabetic()"),
            CharOp::IsAsciiAlphanumeric => format!("_value{ch}.is_ascii_alphanumeric()"),
            CharOp::LenUtf8 => format!("_value{ch}.len_utf8() as i64"),
            CharOp::ToString => format!("_value{ch}.to_string()"),
            CharOp::Next => return None,
        }),
        (Operator::Nchar, [text]) => Some(format!("_value{text}.chars().count() as i64")),
        (Operator::StringLen, [text]) => Some(format!("_value{text}.len()")),
        (Operator::Nchar, [text, mode]) => {
            if let Instruction::Literal(Value::String(unit)) = &steps[*mode].instruction {
                match unit.as_str() {
                    "bytes" => return Some(format!("_value{text}.len() as i64")),
                    "chars" => return Some(format!("_value{text}.chars().count() as i64")),
                    _ => {}
                }
            }
            let prefix = error("ArgumentError", "");
            Some(format!(
                r#"airr_std::nchar(&_value{text}, &_value{mode}).map_err(|e| format!("{{}}{{e}}", {prefix:?}))?"#
            ))
        }
        (Operator::EmptyPrefix, [v]) if scalar_vector(&step.ty) => {
            Some(format!("_value{v}.empty_prefix()"))
        }
        (op @ (Operator::Append | Operator::ExtendPrefix | Operator::ReserveHint), [v, item])
            if scalar_vector(&step.ty) =>
        {
            let method = match op {
                Operator::Append => "append",
                Operator::ExtendPrefix => "extend_prefix",
                _ => "reserve_hint",
            };
            Some(format!("_value{v}.{method}(_value{item})"))
        }
        (op @ (Operator::StoreElement | Operator::SetElement), [v, i, item])
            if scalar_vector(&step.ty) =>
        {
            let prefix = error("IndexError", "");
            let method = if *op == Operator::StoreElement {
                "store_element"
            } else {
                "set_element"
            };
            Some(format!(
                r#"_value{v}.{method}(_value{i}, _value{item}).map_err(|e| format!("{{}}{{e}}", {prefix:?}))?"#
            ))
        }
        (Operator::Slice, [v, lo, hi]) if scalar_vector(&step.ty) => {
            let message = error(
                "IndexError",
                "slice requires 0 <= start <= end <= vector length",
            );
            Some(format!(
                "_value{v}.slice(_value{lo}, _value{hi}).ok_or({message:?})?"
            ))
        }
        (Operator::Length, [input]) if matches!(steps[*input].ty, Ty::ByteView | Ty::Vector(_)) => {
            Some(format!("_value{input}.len() as i64"))
        }
        (Operator::Length, [input])
            if matches!(steps[*input].ty, Ty::String | Ty::U8 | Ty::Char | Ty::I64 | Ty::Bool | Ty::F64) =>
        {
            Some("1_i64".into())
        }
        (Operator::Length | Operator::Hash(HashOp::Len), [input])
            if matches!(steps[*input].ty, Ty::Hash(_)) =>
        {
            Some(format!("_value{input}.len() as i64"))
        }
        (Operator::Index, [view, at])
            if matches!(steps[*view].ty, Ty::ByteView | Ty::Vector(_))
                && steps[*at].ty == Ty::I64 =>
        {
            if step.proven_safe && matches!(steps[*view].ty, Ty::Vector(_)) {
                let i = format!("_value{at} as usize");
                return Some(if !scalar_vector(&steps[*view].ty) {
                    format!("_value{view}.as_slice()[{i}].clone()")
                } else {
                    match vector {
                        VectorStorage::FixedView => format!("_value{view}.as_cells()[{i}].get()"),
                        VectorStorage::SharedView => format!("_value{view}.as_slice()[{i}]"),
                        VectorStorage::Owned | VectorStorage::Snapshot => format!("_value{view}[{i}]"),
                    }
                });
            }
            let get = if scalar_vector(&steps[*view].ty) {
                let copy = if matches!(vector, VectorStorage::Owned | VectorStorage::Snapshot) {
                    ".copied()"
                } else {
                    ""
                };
                format!("_value{view}.get(_value{at} as usize){copy}")
            } else {
                let slice = if steps[*view].ty == Ty::ByteView {
                    "as_bytes()"
                } else {
                    "as_slice()"
                };
                format!("_value{view}.{slice}.get(_value{at} as usize).cloned()")
            };
            Some(checked_index(step, "vector", *view, *at, &get))
        }
        (Operator::Format(plan) | Operator::PrintFormatted(_, plan), ids) => {
            let mut args = String::new();
            for (spec, &id) in plan.specs().zip(ids) {
                if spec.diagnostic_value(&steps[id].ty) {
                    write!(args, ", {}", display(&steps[id].ty, id)?).unwrap();
                } else {
                    write!(args, ", _value{id}").unwrap();
                }
            }
            let template = plan.template();
            Some(if let Operator::PrintFormatted(output, _) = op {
                format!("::std::{}!({template:?}{args})", output.name())
            } else {
                format!("format!({template:?}{args})")
            })
        }
        (Operator::JoinText, [parts, sep]) => Some(format!(
            "_value{parts}.as_slice().join(&*_value{sep})"
        )),
        (Operator::Paste0, parts) if parts.iter().all(|&id| steps[id].ty == Ty::String) => {
            if let Some((&first, rest)) = parts.split_first()
                && let Some(owner) = values.take(site, first)
            {
                let mut code = format!("{{ let mut text = {owner}; ");
                for part in rest {
                    write!(code, "text.push_str(&_value{part}); ").unwrap();
                }
                code.push_str("text }");
                return Some(code);
            }
            let parts = parts
                .iter()
                .map(|id| format!("&*_value{id}"))
                .collect::<Vec<_>>()
                .join(", ");
            if parts.is_empty() {
                Some("String::from(\"\")".into())
            } else {
                Some(format!("[{parts}].concat()"))
            }
        }
        (Operator::Paste0, parts) => {
            let args = parts
                .iter()
                .map(|&id| match steps[id].ty {
                    Ty::String | Ty::Char => Some(format!("_value{id}")),
                    _ => display(&steps[id].ty, id),
                })
                .collect::<Option<Vec<_>>>()?
                .join(", ");
            let format = "{}".repeat(parts.len());
            Some(format!(
                "format!({format:?}, {args})"
            ))
        }
        (Operator::Io(op @ (IoOp::Open | IoOp::Create), scope), [path]) => {
            let prefix = error("IoError","");
            Some(format!("files.open(&_value{path}, {}, {scope}).map_err(|e| format!(\"{{}}{{e}}\", {prefix:?}))?",*op==IoOp::Create))
        }
        (Operator::Io(IoOp::Close, _),[file]) => Some(format!("files.release(&_value{file})")),
        (Operator::Io(IoOp::ReadChunk,_),[file,size]) if steps[*file].ty==Ty::Stream(Stream::File) => {
            let prefix=error("IoError","");
            let negative=error("IoError","read size must be non-negative");
            Some(format!("airr_std::ScalarVector::from_vec(_value{file}.read_chunk(usize::try_from(_value{size}).map_err(|_| {negative:?})?).map_err(|e|format!(\"{{}}{{e}}\",{prefix:?}))?)"))
        }
        (Operator::Io(IoOp::ReadLine, _),[file]) if steps[*file].ty == Ty::Stream(Stream::File) => {
            let prefix = error("IoError","");
            Some(format!("_value{file}.read_line().map_err(|e| format!(\"{{}}{{e}}\", {prefix:?}))?"))
        }
        (Operator::Io(op @ (IoOp::Write | IoOp::WriteAll | IoOp::Flush), _), [file, rest @ ..]) if steps[*file].ty == Ty::Stream(Stream::File) => {
            let prefix = error("IoError","");
            let call = match (*op,rest) {
                (IoOp::Flush,[]) => "flush()".into(),
                (IoOp::Write | IoOp::WriteAll,[bytes]) => {
                    let method=if *op==IoOp::Write {"write"} else {"write_all"};
                    let slice=if steps[*bytes].ty==Ty::ByteView {"as_bytes"} else {"as_slice"};
                    format!("{method}(&_value{bytes}.{slice}())")
                }
                _ => return None,
            };
            let cast=if *op==IoOp::Write {" as i64"} else {""};
            Some(format!("_value{file}.{call}.map_err(|e| format!(\"{{}}{{e}}\", {prefix:?}))?{cast}"))
        }
        (Operator::Io(IoOp::ReadToString, _), [path]) => {
            let prefix = error("IoError", "");
            Some(format!(
                r#"airr_std::read_to_string(&_value{path}).map_err(|e| format!("{{}}{{e}}", {prefix:?}))?"#
            ))
        }
        (Operator::Io(IoOp::ReadLines, _), [path, rest @ ..]) => {
            let prefix = error("IoError", "");
            let warn = rest
                .first()
                .map_or_else(|| "true".into(), |id| format!("_value{id}"));
            Some(format!(
                r#"airr_std::SharedVector::from_vec(airr_std::read_lines(&_value{path}, {warn}, &mut std::io::stderr())
                .map_err(|e| format!("{{}}{{e}}", {prefix:?}))?)"#
            ))
        }
        (Operator::Thread(crate::value::ThreadOp::Id), []) => Some("airr_std::thread_id()".into()),
        (Operator::Thread(crate::value::ThreadOp::Name), []) => Some(
            "{ let thread = std::thread::current(); let name = thread.name(); (name.is_some(), String::from(name.unwrap_or_default())) }".into()
        ),
        (Operator::Io(IoOp::Status, _), [program, args]) => Some(format!(
            "{{ let (started, success, text) = airr_std::command_status(&_value{program}, &_value{args}.as_slice()); (started, success, text) }}"
        )),
        (op @ (Operator::ParseIntParts | Operator::ParseUsizeParts), [text]) => {
            let ty = if *op == Operator::ParseIntParts { "i64" } else { "usize" };
            Some(format!("airr_std::parse_integer_parts::<{ty}>(&_value{text})"))
        }
        (Operator::Io(IoOp::ArgsOs, _), []) => Some(
            "airr_std::SharedVector::from_vec(airr_std::entry_args::args_os().map(|arg| (airr_std::ScalarVector::from_vec(arg.into_encoded_bytes()),)).collect())".into()
        ),
        (Operator::Io(IoOp::OsStringText, _), [bytes]) => Some(format!(
            "{{ let bytes = _value{bytes}.as_slice(); let text = std::str::from_utf8(&bytes).ok(); (text.is_some(), String::from(text.unwrap_or_default())) }}"
        )),
        (Operator::Io(IoOp::Args, _), []) => {
            let prefix = error("Utf8Error", "");
            Some(format!(
                r#"airr_std::SharedVector::from_vec(airr_std::entry_args::args_os().enumerate().map(|(i, arg)|
                arg.to_str().map(String::from).ok_or_else(|| format!("{{}}argument {{i}} is not valid UTF-8", {prefix:?}))
            ).collect::<Result<Vec<_>, _>>()?)"#
            ))
        }
        (Operator::Io(IoOp::Stdin | IoOp::Stdout | IoOp::Stderr, _), []) => Some("()".into()),
        (Operator::Io(IoOp::ReadLine, _), [input])
            if steps[*input].ty == Ty::Stream(Stream::Stdin) =>
        {
            let prefix = error("IoError", "");
            Some(format!(
                r#"{{ let mut line = String::new(); std::io::stdin().read_line(&mut line)
                .map_err(|e| format!("{{}}{{e}}", {prefix:?}))?; line }}"#
            ))
        }
        (Operator::Io(IoOp::ReadChunk, _), [input, size])
            if steps[*input].ty == Ty::Stream(Stream::Stdin) =>
        {
            let prefix = error("IoError", "");
            let negative = error("IoError", "read size must be non-negative");
            Some(format!(
                r#"airr_std::ScalarVector::from_vec(airr_std::read_chunk(&mut std::io::stdin().lock(),
                usize::try_from(_value{size}).map_err(|_| {negative:?})?).map_err(|e| format!("{{}}{{e}}", {prefix:?}))?)"#
            ))
        }
        (
            Operator::Io(op @ (IoOp::Write | IoOp::WriteAll | IoOp::Flush), _),
            [output, rest @ ..],
        ) => {
            let writer = match steps[*output].ty {
                Ty::Stream(Stream::Stdout) => "&mut std::io::stdout().lock()",
                Ty::Stream(Stream::Stderr) => "&mut std::io::stderr().lock()",
                _ => return None,
            };
            let call = match (*op, rest) {
                (IoOp::Flush, []) => format!("std::io::Write::flush({writer})"),
                (IoOp::Write | IoOp::WriteAll, [bytes]) => {
                    let method = if *op == IoOp::Write {
                        "write"
                    } else {
                        "write_all"
                    };
                    let slice = if steps[*bytes].ty == Ty::ByteView {
                        "as_bytes()"
                    } else {
                        "as_slice()"
                    };
                    format!("std::io::Write::{method}({writer}, &_value{bytes}.{slice})")
                }
                _ => return None,
            };
            let prefix = error("IoError", "");
            let cast = if *op == IoOp::Write { " as i64" } else { "" };
            Some(format!(
                r#"{call}.map_err(|e| format!("{{}}{{e}}", {prefix:?}))?{cast}"#
            ))
        }
        (Operator::Io(IoOp::WriteText, _), [path, text]) => {
            let prefix = error("IoError", "");
            Some(format!(
                r#"airr_std::write_text(&_value{path}, &_value{text}).map_err(|e| format!("{{}}{{e}}", {prefix:?}))?"#
            ))
        }
        (Operator::Io(IoOp::PathJoin, _), [left, right]) => Some(format!(
            "airr_std::join(&_value{left}, &_value{right})"
        )),
        (Operator::Io(IoOp::PathWithFileName, _), [path, name]) => Some(format!(
            "airr_std::with_file_name(&_value{path}, &_value{name})"
        )),
        (Operator::Io(IoOp::PathParent, _), [path]) => Some(format!(
            "{{ let parent = airr_std::parent(&_value{path}); (parent.is_some(), String::from(parent.unwrap_or_default())) }}"
        )),
        (Operator::Io(IoOp::SetExitCode, _), [value]) => {
            let message = error("ArgumentError", "exit code must be in 0..=255");
            Some(format!(
                "{{ _exit_code.set(u8::try_from(_value{value}).map_err(|_| {message:?})?); }}"
            ))
        }
        (Operator::Assert, [condition]) => {
            let message = error("AssertionError", "expected true, actual false");
            Some(format!(
                "if !_value{condition} {{ return Err({message:?}.into()); }}"
            ))
        }
        (Operator::AssertAbsDiffEq | Operator::AssertRelativeEq | Operator::AssertUlpsEq, _) => {
            let values = args.iter().map(|id| format!("_value{id}")).collect::<Vec<_>>();
            super::numeric::tolerance(op, &values, "airr_std", &step.artifact_location())
        }
        (op @ (Operator::AssertEq | Operator::AssertNe), [actual, expected])
            if steps[*actual].ty == steps[*expected].ty =>
        {
            let a = display(&steps[*actual].ty, *actual)?;
            let b = display(&steps[*expected].ty, *expected)?;
            let (mismatch, expected_value) = if *op == Operator::AssertEq {
                ("!=", "expected ")
            } else {
                ("==", "expected a value different from ")
            };
            let prefix = error("AssertionError", expected_value);
            let condition = comparison(*actual, mismatch, *expected);
            Some(format!(
                r#"if {condition} {{
                return Err(format!("{{}}{{}}, actual {{}}", {prefix:?}, {b}, {a})); }}"#
            ))
        }
        (Operator::Print, [id]) => {
            let display = display(&steps[*id].ty, *id)?;
            let prefix = error("IoError", "");
            let returned = if str_view {
                format!("_value{id}")
            } else {
                value(steps, *id)
            };
            Some(format!(
                r#"{{
        use std::io::Write;
        writeln!(std::io::stdout().lock(), "{{}}", {display})
            .map_err(|error| format!("{{}}{{error}}", {prefix:?}))?;
        {returned}
    }}"#
            ))
        }
        _ => None,
    }
}
