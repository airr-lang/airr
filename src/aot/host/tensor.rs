use super::{Step, Ty, VectorStorage, rust_type};
use crate::value::{TensorBackend, TensorKind, TensorOp, TileBins};

// Rebuild the original record only after validating the whole checkpoint.
fn checkpoint(ty: &Ty, state: &str, path: usize, load: bool) -> String {
    fn walk(
        ty: &Ty,
        expr: &str,
        key: &str,
        schema: &mut Vec<String>,
        fields: &mut Vec<String>,
    ) -> String {
        if let Ty::Struct(record) = ty
            && ty.tensor_parts().is_none()
        {
            let name = if record.0.module == "std/src/rng.airr" && record.0.name == "Replay" {
                "std.rng.Replay"
            } else {
                &record.0.name
            };
            schema.push(format!("{key}={name}"));
            let items = record
                .0
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    let name = if key.is_empty() {
                        f.name.clone()
                    } else {
                        format!("{key}.{}", f.name)
                    };
                    let field = super::aggregates::field(record, i);
                    walk(&f.ty, &format!("{expr}.{field}"), &name, schema, fields)
                })
                .collect();
            return super::aggregates::construct(record, items);
        }
        fields.push(format!("({key:?}, &{expr})"));
        format!("_snapshot.field({key:?}, &{expr})?")
    }

    let mut schema = Vec::new();
    let mut fields = Vec::new();
    let result = walk(ty, state, "", &mut schema, &mut fields);
    let args = format!(
        "&_value{path}, {:?}, &[{}]",
        schema.join("|"),
        fields.join(", ")
    );
    if load {
        format!("airr_std::tensor::checkpoint::load({args}).and_then(|_snapshot| Ok({result}))")
    } else {
        format!("airr_std::tensor::checkpoint::save({args})")
    }
}

fn tile_steps(graph: &crate::value::TileProgram) -> String {
    graph.nodes.iter().map(|node| format!(
                "airr_std::tensor::TileStep {{ op: airr_std::tensor::TileMath::{:?}, inputs: &{:?} }}",
                node.op.lower(), node.inputs
            )).collect::<Vec<_>>().join(",\n")
}

fn matrix(signature: &crate::value::TileSignature) -> String {
    let p = signature.plan();
    format!(
        "airr_std::tensor::TileMatrix {{ shape: {:?}, block: {:?}, input_stride: {}, output_stride: {}, input_offset: {}, output_offset: {}, input: airr_std::tensor::TileMapping::{:?} }}",
        p.shape,
        p.block,
        p.input_stride,
        p.output_stride,
        p.input_offset,
        p.output_offset,
        p.input
    )
}

pub(super) fn operation(
    site: usize,
    op: &TensorOp,
    args: &[usize],
    steps: &[Step],
    vector: VectorStorage,
) -> Option<String> {
    let step = &steps[site];
    let location = step.artifact_location();
    let checked = |expr: String| {
        let expr = if matches!(
            op,
            TensorOp::Simt(..)
                | TensorOp::LaunchCute(..)
                | TensorOp::ViewCopy
                | TensorOp::ViewPack
                | TensorOp::Launch(..)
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
                | TensorOp::LaunchCountedProduct(..)
                | TensorOp::CudaReplay
                | TensorOp::CudaRebind
                | TensorOp::CudaCapture(..)
                | TensorOp::Execute
                | TensorOp::ToDevice(_)
                | TensorOp::ToCpu
                | TensorOp::CudaStream(_)
                | TensorOp::CudaMemoryInfo
                | TensorOp::SaveCheckpoint
                | TensorOp::JitPartition(_)
                | TensorOp::Jit(TensorBackend::TensorIr(_) | TensorBackend::CudaWithCpuFallback(_))
        ) {
            let mut source = location.clone();
            if let TensorOp::Simt(_, _, sig) = op {
                source.push_str(&format!(" function={}", sig.definition));
            }
            let mut caller = step.caller.as_deref();
            while let Some(frame) = caller {
                source.push_str(&format!(
                    " <- {}:{}:{}",
                    frame.artifact_file, frame.pos.line, frame.pos.column
                ));
                caller = frame.parent.as_deref();
            }
            format!("airr_std::tensor::with_cuda_site({source:?}, {site}, || {expr})")
        } else {
            expr
        };
        format!(r#"{expr}.map_err(|e| format!("{{}}  {{}}  {{e}}", e.kind(), {location:?}))?"#)
    };
    let shape = |id: usize| {
        let slice = format!("_value{id}.as_slice()");
        if steps[id].ty.tensor_input().0 == Ty::Usize {
            format!(
                "&{}",
                checked(format!("airr_std::tensor::dimensions({slice})"))
            )
        } else {
            slice
        }
    };
    let wrap = |slice: String| match vector {
        VectorStorage::Owned | VectorStorage::Snapshot => Some(format!("{slice}.to_vec()")),
        VectorStorage::SharedView => Some(format!(
            "airr_std::ScalarVector::from_vec({slice}.to_vec())"
        )),
        VectorStorage::FixedView => None,
    };
    if let TensorOp::SimtLiteral(bits) = op {
        return Some(format!("f32::from_bits({bits})"));
    }
    if let TensorOp::CudaStream(ordinal) = op {
        return Some(checked(format!(
            "airr_std::tensor::CudaStream::new({ordinal})"
        )));
    }
    if let (TensorOp::CudaMemoryInfo, [s]) = (op, args) {
        return Some(format!(
            "{}.to_string()",
            checked(format!("_value{s}.memory_info()"))
        ));
    }
    let (args, stream) = match args {
        _ if matches!(op, TensorOp::CudaCapture(..)) => (args, None),
        [args @ .., id] if steps[*id].ty.is_cuda_stream() => (args, Some(format!("&_value{id}"))),
        _ => (args, None),
    };
    let &first = args.first()?;
    let input = format!("_value{first}");
    let kind = steps[first].ty.tensor_parts().map(|(k, _)| k);
    let operator_name = |op: &TensorOp| {
        if *op == TensorOp::MatmulF32 {
            return Some("MATMUL".to_string());
        }
        Some(match op.definition()?.numeric {
            airr_native::host_std::tensor::NumericRule::Add => "ADD".to_string(),
            airr_native::host_std::tensor::NumericRule::Multiply => "MULTIPLY".to_string(),
            airr_native::host_std::tensor::NumericRule::SubtractScalar(n) => {
                format!("subtract_scalar({n})")
            }
            airr_native::host_std::tensor::NumericRule::Relu => "RELU".to_string(),
            airr_native::host_std::tensor::NumericRule::Matmul => "MATMUL".to_string(),
            _ => return None, // Derivative nodes are constructed in the checked graph at run time.
        })
    };
    let refs = |ids: &[usize]| {
        ids.iter()
            .map(|i| format!("&_value{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let symbolic_spec = |id: usize| format!("airr_std::tensor::SymbolicSpec::from(&_value{id})");
    let axes = |id: usize| {
        if let Some(fields) = steps[id].ty.tuple_fields() {
            let parts = (0..fields.len())
                .map(|i| format!("_value{id}.{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("&[{parts}]")
        } else if steps[id].ty == Ty::I64 {
            format!("&[_value{id}]")
        } else {
            shape(id)
        }
    };
    let layout = if kind == Some(TensorKind::View) {
        format!("{input}.layout()")
    } else {
        input.clone()
    };
    Some(match op {
        TensorOp::LayoutMake => {
            let offset = args
                .get(2)
                .map_or_else(|| "0".into(), |id| format!("_value{id}"));
            checked(format!(
                "airr_std::tensor::Layout::make({}, {}, {offset})",
                axes(first),
                axes(args[1])
            ))
        }
        TensorOp::LayoutMakeTv => checked(format!(
            "airr_std::tensor::ThreadLayout::new(&{input}, &_value{})", args[1]
        )),
        TensorOp::LayoutSize => format!("{layout}.numel() as i64"),
        TensorOp::LayoutCosize => checked(format!("{layout}.cosize()")),
        TensorOp::LayoutByteOffset => format!("{layout}.byte_offset() as i64"),
        TensorOp::LayoutOffset => checked(format!("{input}.offset({})", axes(args[1]))),
        TensorOp::View => {
            let map = args.get(1).map_or_else(
                || format!("{input}.spec().layout()"),
                |id| format!("&_value{id}"),
            );
            checked(format!("airr_std::tensor::TileView::new(&{input},{map})"))
        }
        TensorOp::ViewMapping => format!("{layout}.clone()"),
        TensorOp::ViewGet => checked(format!("{input}.get({})", axes(args[1]))),
        TensorOp::ViewTranspose => checked(format!("{input}.transpose()")),
        TensorOp::ViewReshape => checked(format!("{input}.reshape({})", axes(args[1]))),
        TensorOp::ViewTile => checked(format!(
            "{input}.local_tile({}, {})",
            axes(args[1]),
            axes(args[2])
        )),
        TensorOp::ViewSlice => {
            let steps = args
                .get(3)
                .map_or_else(|| "None".into(), |&id| format!("Some({})", axes(id)));
            checked(format!(
                "{input}.slice({}, {}, {steps})",
                axes(args[1]),
                axes(args[2])
            ))
        }
        TensorOp::ViewPack => checked(format!("{input}.contiguous(airr_std::tensor::llvm_bin())")),
        TensorOp::ViewCopy => checked(format!(
            "{input}.copy_into(&_value{}, &_value{}, airr_std::tensor::llvm_bin())",
            args[1], args[2]
        )),
        TensorOp::CudaStream(_) | TensorOp::CudaMemoryInfo => unreachable!(),
        TensorOp::Register => checked(format!("_value{}.register(&{input})", args[1])),
        TensorOp::SaveCheckpoint | TensorOp::LoadCheckpoint => checked(checkpoint(
            &steps[first].ty,
            &input,
            args[1],
            matches!(op, TensorOp::LoadCheckpoint),
        )),
        TensorOp::ShardRows => checked(format!("{input}.shard_rows(_value{})", args[1])),
        TensorOp::ShardK => checked(format!(
            "{input}.shard_k(_value{}, _value{})",
            args[1], args[2]
        )),
        TensorOp::WithRowShard => checked(format!(
            "{input}.with_row_shard(_value{}, &_value{})",
            args[1], args[2]
        )),
        TensorOp::Vjp(_) | TensorOp::Jvp | TensorOp::WithVjp(_) | TensorOp::WithJvp => {
            let mode = match op {
                TensorOp::Vjp(true) | TensorOp::WithVjp(true) => "SavedVjp",
                TensorOp::Vjp(false) | TensorOp::WithVjp(false) => "Vjp",
                _ => "Jvp",
            };
            let parameters = format!("airr_std::tensor::Derivative::{mode}, _value{}", args[1]);
            if matches!(op, TensorOp::WithVjp(_) | TensorOp::WithJvp) {
                checked(format!(
                    "{input}.with_derivative({parameters}, &_value{})",
                    args[2]
                ))
            } else {
                checked(format!("{input}.derivative({parameters})"))
            }
        }
        TensorOp::Implementation => checked(format!(
            "{input}.with_implementation(&_value{}, &_value{})",
            args[1], args[2]
        )),
        TensorOp::RandomKey | TensorOp::RandomBits => {
            let function = if *op == TensorOp::RandomKey {
                "key"
            } else {
                "bits"
            };
            let values = args
                .iter()
                .map(|id| format!("_value{id}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("airr_std::tensor::rng::{function}({values})")
        }
        TensorOp::CudaPoolLimit => checked(format!(
            "usize::try_from(_value{}).map_err(|_| airr_std::tensor::Error::Shape(\"CUDA pool limit must be nonnegative\".into())).and_then(|bytes| {input}.set_pool_limit(bytes))",
            args[1]
        )),
        TensorOp::ToDevice(ordinal) => checked(format!("{input}.to_device({ordinal})")),
        TensorOp::ToCpu => checked(format!("{input}.to_cpu()")),
        TensorOp::ToCpuAsync | TensorOp::ItemAsync => {
            let observer = if matches!(op, TensorOp::ItemAsync) {
                "item_async"
            } else {
                "to_cpu_async"
            };
            format!("airr_std::tensor::{observer}({input}.clone(), {location:?})")
        }
        TensorOp::MatmulF32 => checked(format!("{input}.matmul_f32(&_value{})", args[1])),
        TensorOp::New(dtype) if kind.is_some() => {
            if dtype.float16().is_some() {
                checked(format!("{input}.round_to::<{}>()", rust_type(dtype)?))
            } else {
                checked(format!("{input}.widen()"))
            }
        }
        TensorOp::New(dtype) => {
            let item = rust_type(dtype)?;
            let (_, dims) = steps[first].ty.tensor_input();
            let is_vec = matches!(steps[first].ty, Ty::Vector(_));
            let size = if let Some(&size) = args.get(1) {
                shape(size)
            } else if is_vec {
                format!("&[{input}.len() as i64]")
            } else {
                format!("&{dims:?}")
            };
            let data = if is_vec || !dims.is_empty() {
                format!(
                    "{input}.as_slice(){}",
                    ".as_flattened()".repeat(dims.len().saturating_sub(1))
                )
            } else {
                format!("std::slice::from_ref(&{input})")
            };
            let convert = if steps[first].ty.tensor_input().0 == *dtype {
                "Ok".to_string()
            } else if dtype.float16().is_some() {
                format!("|v| Ok(<{item} as airr_std::tensor::Float16>::from_f32_rne(v as f32))")
            } else if matches!(item.as_str(), "f32" | "f64") {
                format!("|v| Ok(v as {item})")
            } else {
                format!(
                    r#"|v| {item}::try_from(v).map_err(|_| airr_std::tensor::Error::Overflow("tensor element conversion"))"#
                )
            };
            checked(format!(
                "airr_std::tensor::Tensor::<{item}>::from_slice({data}, {size}, {convert})"
            ))
        }
        TensorOp::DataDim => checked(format!("airr_std::tensor::Dimension::data({input})")),
        TensorOp::ShapeAxis => checked(format!("{input}.axis(_value{})", args[1])),
        TensorOp::Spec(t) if steps[first].ty.is_symbolic_shape() => {
            checked(format!("{input}.spec::<{}>()", rust_type(t)?))
        }
        TensorOp::SymbolicSpec(t) => {
            let ty = rust_type(t)?;
            let dims = args
                .iter()
                .map(|&id| {
                    if steps[id].ty.is_dimension() {
                        return format!("_value{id}.clone()");
                    }
                    let dim = match steps[id].ty {
                        Ty::String => format!("Named(_value{id}.clone())"),
                        Ty::Usize => format!(
                            "Fixed({}[0])",
                            checked(format!("airr_std::tensor::dimensions(&[_value{id}])"))
                        ),
                        _ => format!("Fixed(_value{id})"),
                    };
                    format!("airr_std::tensor::Dimension::{dim}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            checked(format!(
                "airr_std::tensor::SymbolicSpec::<{ty}>::new(vec![{dims}])"
            ))
        }
        TensorOp::Spec(t) | TensorOp::Fill(t, _) => {
            let ty = rust_type(t)?;
            let spec = checked(format!(
                "airr_std::tensor::TensorSpec::<{ty}>::new({})",
                shape(first)
            ));
            if let TensorOp::Fill(_, one) = op {
                let value = u8::from(*one);
                let init = if t.float16().is_some() {
                    format!("<{ty} as airr_std::tensor::Float16>::from_f32_rne({value}.0)")
                } else {
                    format!("{value} as {ty}")
                };
                checked(format!("{spec}.filled({init})"))
            } else {
                spec
            }
        }
        TensorOp::TileLoad
        | TensorOp::TileLoadFill(..)
        | TensorOp::TileGather(_)
        | TensorOp::TileTake(_)
        | TensorOp::TileScatterSum(_)
        | TensorOp::TileIndices
        | TensorOp::TileHistogram
        | TensorOp::TileLastIndex
        | TensorOp::TileBroadcast(_)
        | TensorOp::TileBlockScale(_)
        | TensorOp::TileDropout(_)
        | TensorOp::TileScatter(_)
        | TensorOp::TileMath(..)
        | TensorOp::TileLoadMatrix(..)
        | TensorOp::TilePermute
        | TensorOp::TileReduce(..)
        | TensorOp::TileProduct(..)
        | TensorOp::TileStore
        | TensorOp::TileId
        | TensorOp::Shared(..)
        | TensorOp::Barrier
        | TensorOp::CopyAsync
        | TensorOp::CommitGroup
        | TensorOp::WaitGroup(_)
        | TensorOp::MBarrier(_)
        | TensorOp::MArrive
        | TensorOp::MTest
        | TensorOp::MWait
        | TensorOp::WarpSize
        | TensorOp::WarpId
        | TensorOp::LaneId
        | TensorOp::WarpSum
        | TensorOp::WarpPrefix(_)
        | TensorOp::BlockPrefix(_)
        | TensorOp::BlockBroadcast(_)
        | TensorOp::WarpBroadcast(..)
        | TensorOp::ShuffleUp(..)
        | TensorOp::BlockSum
        | TensorOp::ShuffleDown(..)
        | TensorOp::ShuffleXor(..)
        | TensorOp::SyncWarp(_)
        | TensorOp::SimtLiteral(_)
        | TensorOp::SimtWiden
        | TensorOp::SimtRound(_)
        | TensorOp::SimtMin
        | TensorOp::IndexAdd
        | TensorOp::IndexSub
        | TensorOp::IndexMul
        | TensorOp::SimtLoad
        | TensorOp::SimtStore
        | TensorOp::BlockIdx(_)
        | TensorOp::ThreadIdx(_)
        | TensorOp::ViewWrite
        | TensorOp::TileWrite
        | TensorOp::TiledCopy
        | TensorOp::CopyLane
        | TensorOp::PartitionSrc
        | TensorOp::PartitionDst
        | TensorOp::FragmentCopy
        | TensorOp::MmaAtom
        | TensorOp::TiledMma
        | TensorOp::MmaLane
        | TensorOp::PartitionA
        | TensorOp::PartitionB
        | TensorOp::PartitionC
        | TensorOp::FragmentMma
        | TensorOp::BlockDim(_)
        | TensorOp::ParallelIndex
        | TensorOp::GlobalIdx(_) => return None,
        TensorOp::CudaCapture(plan, ordinal) => {
            let nodes = plan.nodes.iter().map(|node| {
                let mut source = node.location.clone();
                let kernel = match (&node.op, node.args.as_slice()) {
                    (TensorOp::Simt(mlir, _, sig), [n, grid, block]) => {
                        source.push_str(&format!(" function={}", sig.definition));
                        format!("Simt(airr_std::tensor::GraphKernel {{ mlir: {mlir:?}, location: {source:?}, n: _value{}, grid: _value{}, block: _value{}, width: {} }})",
                            args[*n], args[*grid], args[*block], sig.block_width)
                    }
                    (TensorOp::LaunchMatrix(sig, _), []) => format!("Tile({}, {source:?})", matrix(sig)),
                    (TensorOp::Execute, [f]) => format!("TensorIr(_value{}.clone(), {source:?})", args[*f]),
                    _ => return None,
                };
                Some(format!("airr_std::tensor::GraphNode {{ op: airr_std::tensor::GraphOp::{kernel}, reads: &{:?}, stream: {} }}", node.reads, node.stream))
            }).collect::<Option<Vec<_>>>()?.join(", ");
            let streams = refs(&args[args.partition_point(|&id| !steps[id].ty.is_cuda_stream())..]);
            checked(format!(
                "{{\n// SAFETY: Each SIMT ABI, input count and dense element access was checked at this capture site.\nunsafe {{ airr_std::tensor::CudaGraph::capture_plan(&{input}, {ordinal}, vec![{nodes}], airr_std::tensor::llvm_bin(), &[{streams}]) }} }}"
            ))
        }
        TensorOp::CudaRebind => {
            let [_, from, to] = args else { return None };
            let update = checked(format!("{input}.rebind(&_value{from}, &mut _value{to})"));
            format!("{{ {update}; std::mem::take(&mut {input}) }}")
        }
        TensorOp::CudaReplay => {
            let id = args[1];
            let launch = checked(format!("{input}.replay(&mut _value{id})"));
            format!("{{ {launch}; std::mem::take(&mut _value{id}) }}")
        }
        TensorOp::LaunchCute(sig, ordinal) => {
            let (&dst, src) = args.split_last()?;
            let inputs = src.iter().map(|id| format!("&_value{id}")).collect::<Vec<_>>().join(", ");
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            if !sig.cubin.len().is_multiple_of(2) || !sig.cubin.bytes().all(|b| b.is_ascii_hexdigit()) {
                return None;
            }
            let bytes: String = sig.cubin.as_bytes().chunks_exact(2)
                .map(|pair| format!("\\x{}{}", pair[0] as char, pair[1] as char)).collect();
            checked(format!(
                "/* SAFETY: the compiler validated the typed CuTe entry, spans and launch dimensions together. */ unsafe {{ airr_std::tensor::launch_cute(&[{inputs}], &_value{dst}, &{:?}, [{}, {}], {}, {ordinal}, {selected}, b\"{bytes}\") }}",
                sig.spans, sig.grid_x, sig.grid_y, sig.width
            ))
        }
        TensorOp::ParallelGrid(width) => {
            let [dim] = args else { return None };
            format!("(_value{dim}.max(0) as u64).div_ceil({width}) as i64")
        }
        TensorOp::Parallel(plan) => {
            use crate::value::ParallelStep::*;
            let (dim, params) = args.split_last()?;
            let output = params[plan.output];
            let mut inputs = Vec::new();
            let mut sources = Vec::new();
            for (p, id) in params.iter().enumerate() {
                if p != plan.output && steps[*id].ty.tensor_parts().is_some() {
                    sources.push(format!("buffers[{}][index]", inputs.len()));
                    inputs.push(format!("&_value{id}"));
                } else {
                    sources.push(format!("_value{id}"));
                }
            }
            let mut body = String::new();
            for (i, node) in plan.steps.iter().enumerate() {
                let expr = match *node {
                    Input(p) => sources[p].clone(),
                    Bits(b) => format!("f32::from_bits({b})"),
                    Add(a,b) => format!("p{a} + p{b}"),
                    Sub(a,b) => format!("p{a} - p{b}"),
                    Mul(a,b) => format!("p{a} * p{b}"),
                };
                body.push_str(&format!("let p{i} = {expr};\n"));
            }
            checked(format!(
                "airr_std::tensor::parallel_f32(&[{}], &_value{output}, _value{dim}, |buffers, index| {{ {body}p{} }})",
                inputs.join(", "), plan.result
            ))
        }
        TensorOp::Simt(mlir, ordinal, sig) => {
            let (args, shared) = if sig.shared_max != 0 {
                let (&n, rest) = args.split_last()?;
                (
                    rest,
                    format!("Some((_value{n}, {}, {}))", sig.shared_min, sig.shared_max),
                )
            } else {
                (args, "None".to_owned())
            };
            let [params @ .., grid, block] = args else {
                return None;
            };
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            let mut types = params.iter().filter_map(|&id| steps[id].ty.tensor_parts());
            let first = types.next();
            let mixed = types.any(|ty| Some(ty) != first);
            let slots = params
                .iter()
                .enumerate()
                .map(|(i, id)| {
                    if let Some(index) = sig.outputs.iter().position(|&out| out == i) {
                        let domain = sig.domains[index];
                        return format!("airr_std::tensor::SimtArg::Write(&_value{id}, airr_std::tensor::SimtDomain::{domain:?})");
                    }
                    let (kind, borrow) = if sig.views.contains(&i) {
                        ("View","&")
                    } else if steps[*id].ty.tensor_parts().is_some() {
                        ("Read", "&")
                    } else if steps[*id].ty == Ty::I64 {
                        ("I64", "")
                    } else {
                        ("F32", "")
                    };
                    let generic = if mixed && borrow.is_empty() { "::<i64>" } else { "" };
                    format!("airr_std::tensor::SimtArg{generic}::{kind}({borrow}_value{id})")
                })
                .map(|arg| if mixed { format!("{arg}.into()") } else { arg })
                .collect::<Vec<_>>()
                .join(", ");
            let dims = |id: usize| {
                if steps[id].ty == Ty::I64 {
                    format!("&[_value{id}]")
                } else {
                    format!("&_value{id}")
                }
            };
            let extent = sig
                .extents
                .iter()
                .map(|&i| format!("_value{}", params[i]))
                .collect::<Vec<_>>()
                .join(", ");
            let config = format!(
                "airr_std::tensor::SimtLaunch {{ extents: &[{extent}], grid_dim: {}, block_dim: {}, block_width: {}, check_overflow: {}, shared: {shared}, ordinal: {ordinal}, stream: {selected} }}",
                dims(*grid),
                dims(*block),
                sig.block_width,
                sig.check_overflow,
            );
            // No tensor argument exists to infer T for a scalar-only kernel.
            let generic = if mixed {
                "_mixed"
            } else if first.is_none() {
                "::<i64, 0>"
            } else {
                ""
            };
            let launch = checked(format!(
                "{{\n// SAFETY: the compiler proved the ABI, lane coverage and shared-memory handoff. The runtime validates extents before launch.\nunsafe {{ airr_std::tensor::launch_simt{generic}(&[{slots}], {config}, {mlir:?}, airr_std::tensor::llvm_bin()) }} }}",
            ));
            let locals = (0..sig.outputs.len())
                .map(|i| format!("out{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            let results = if mixed {
                sig.outputs
                    .iter()
                    .enumerate()
                    .map(|(i, &out)| checked(format!("out{i}.publish(&_value{})", params[out])))
                    .collect::<Vec<_>>()
                    .join(", ")
            } else {
                locals.clone()
            };
            let values = if sig.outputs.len() == 1 {
                results
            } else {
                format!("({results})")
            };
            format!("{{ let [{locals}] = {launch}; {values} }}")
        }
        TensorOp::LaunchProduct(signature, ordinal)
        | TensorOp::LaunchGroupedProduct(signature, ordinal)
        | TensorOp::LaunchCountedProduct(signature, ordinal) => {
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            let post = signature.post.steps();
            let p = signature.plan(&post);
            let nodes = tile_steps(&signature.post);
            let out = rust_type(&signature.output)?;
            let [a, b, bias, tail @ ..] = args else {
                return None;
            };
            let (launch, table) = match (op, tail) {
                (TensorOp::LaunchCountedProduct(..), [id]) => {
                    ("launch_tile_counted", format!("&_value{id}, "))
                }
                (TensorOp::LaunchGroupedProduct(..), [id]) => {
                    ("launch_tile_grouped", format!("&_value{id}, "))
                }
                (TensorOp::LaunchProduct(..), []) => ("launch_tile_product", String::new()),
                _ => return None,
            };
            let bind = if signature.bound_k {
                format!(".bind_k(_value{a}.shape(),_value{b}.shape(),_value{bias}.shape())?")
            } else {
                String::new()
            };
            checked(format!(
                "airr_std::tensor::{launch}::<_,{out}>(&_value{a}, &_value{b}, &_value{bias}, {table}airr_std::tensor::TileProduct {{ post:airr_std::tensor::TileExpr {{ nodes:&[{nodes}],result:{},indices:&[] }}, groups:&{:?}, batch:&{:?}, m:{}, n:{}, k:{}, block:{:?}, mma:{} }}{bind}, {ordinal}, {selected})",
                signature.post.output, p.groups, p.batch, p.m, p.n, p.k, p.block, p.mma
            ))
        }
        TensorOp::LaunchBoundReduction(kind, axis, width, chunk, single, ordinal) => {
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            let count = args[1];
            let constraint = match &args[2..] {
                [m, n] => format!("Some([_value{m} as i64, _value{n} as i64])"),
                [] => "None".to_owned(),
                _ => return None,
            };
            checked(format!(
                "airr_std::tensor::launch_tile_reduction(&{input}, airr_std::tensor::TileReduction::bind({input}.shape(), _value{count} as i64, {constraint}, airr_std::tensor::TileFold::{kind:?}, {axis}, [{width},{chunk}], {single})?, {ordinal}, {selected})"
            ))
        }
        TensorOp::LaunchIndices(width, ordinal) => {
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            checked(format!(
                "airr_std::tensor::launch_tile_vector::<_,i64>(&{input}, airr_std::tensor::TileVector::Indices {{width:{width}}}, {ordinal}, {selected})"
            ))
        }
        TensorOp::LaunchLastIndex(bins, width, ordinal)
        | TensorOp::LaunchHistogram(bins, width, ordinal) => {
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            let bins = match (bins, args) {
                (TileBins::Fixed(n), [_]) => n.to_string(),
                (TileBins::Runtime, [_, n]) => format!("_value{n}"),
                _ => return None,
            };
            let (kind, out) = if matches!(op, TensorOp::LaunchLastIndex(..)) {
                ("LastIndex", "i64")
            } else {
                ("Histogram", "f32")
            };
            checked(format!(
                "airr_std::tensor::launch_tile_vector::<_,{out}>(&{input}, airr_std::tensor::TileVector::{kind} {{bins:{bins},width:{width}}}, {ordinal}, {selected})"
            ))
        }
        TensorOp::LaunchScan(axis, reverse, h, w, ordinal) => {
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            checked(format!(
                "airr_std::tensor::launch_tile_scan(&{input}, airr_std::tensor::TileScan {{axis:{axis},reverse:{reverse},block:[{h},{w}]}}, {ordinal}, {selected})"
            ))
        }
        TensorOp::LaunchReduction(signature, ordinal) => {
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            let p = signature.plan();
            checked(format!(
                "airr_std::tensor::launch_tile_reduction(&{input}, airr_std::tensor::TileReduction {{shape:{:?},axis:{},width:{},chunk:{},op:airr_std::tensor::TileFold::{:?}}}, {ordinal}, {selected})",
                p.shape, p.axis, p.width, p.chunk, p.op
            ))
        }
        TensorOp::LaunchMatrix(signature, ordinal) => {
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            let initial = args
                .get(1)
                .map_or_else(|| "None".to_owned(), |id| format!("Some(&_value{id})"));
            let plan = matrix(signature);
            checked(format!(
                "airr_std::tensor::launch_tile_matrix(&{input}, {initial}, {plan}, {ordinal}, {selected})"
            ))
        }
        TensorOp::LaunchTiles(graph, _, ordinal)
        | TensorOp::LaunchDenseTiles(graph, _, _, _, ordinal) => {
            let nodes = tile_steps(graph);
            let selected = stream.map_or_else(|| "None".to_owned(), |s| format!("Some({s})"));
            let tail = args;
            let (limit, tail) = if graph.needs_limit() {
                let (limit, rest) = tail.split_last()?;
                (format!("Some(_value{limit})"), rest)
            } else {
                ("None".to_owned(), tail)
            };
            let (key, tail) = if graph.needs_key() {
                let (key, rest) = tail.split_last()?;
                (format!("Some(_value{key})"), rest)
            } else {
                ("None".to_owned(), tail)
            };
            let scalars =
                format!("airr_std::tensor::TileScalars {{ rng_key: {key}, limit: {limit} }}");
            if let TensorOp::LaunchDenseTiles(_, _, h, w, _) = op {
                return Some(checked(format!(
                    "airr_std::tensor::launch_tile_dense(&[{}], [{h},{w}], airr_std::tensor::TileExpr {{nodes:&[{nodes}],result:{},indices:&[]}}, {scalars}, {ordinal}, {selected})",
                    refs(tail),
                    graph.output
                )));
            }
            let TensorOp::LaunchTiles(_, views, _) = op else {
                unreachable!()
            };
            let (inputs, tail) = tail.split_at(views.inputs.len());
            let (tail, dynamic) = tail.split_at(tail.len().checked_sub(views.index_buffers())?);
            let initial = tail
                .first()
                .map_or_else(|| "None".to_owned(), |id| format!("Some(&_value{id})"));
            let layout = views
                .inputs
                .iter()
                .map(matrix)
                .collect::<Vec<_>>()
                .join(", ");
            let indices = views
                .indices
                .iter()
                .map(|t| format!("[&{:?}, &{:?}]", t.rows, t.cols))
                .collect::<Vec<_>>()
                .join(", ");
            checked(format!(
                "airr_std::tensor::launch_tile_pointwise(airr_std::tensor::TileBuffers {{ inputs: &[{}], indices: &[{}], initial: {initial} }}, &[{layout}], airr_std::tensor::TileExpr {{ nodes: &[{nodes}], result: {}, indices:&[{indices}] }}, {scalars}, {ordinal}, {selected})",
                refs(inputs),
                refs(dynamic),
                graph.output
            ))
        }
        TensorOp::Trace(graph) | TensorOp::Launch(graph, ..) => {
            let nodes = graph.nodes.iter().map(|node| Some(format!(
                "airr_std::tensor::Node {{ op: &const {{ airr_std::tensor::{} }}, inputs: &{:?}, location: {:?} }}",
                operator_name(&node.op)?, node.inputs, node.location
            ))).collect::<Option<Vec<_>>>()?.join(",\n");
            if let TensorOp::Launch(_, width, ordinal) = op {
                let (method, selected) = match stream {
                    Some(s) => ("launch_tile_on", format!(", Some({s})")),
                    None => ("launch_tile", String::new()),
                };
                checked(format!(
                    "airr_std::tensor::{method}(&[{}], &[{nodes}], {}, {width}, {ordinal}{selected})",
                    refs(args),
                    graph.output
                ))
            } else if step.ty.is_fp16_graph() {
                let [a,b,rest @ ..] = args else { return None };
                checked(format!(
                    "airr_std::tensor::Fp16Graph::new(&_value{a}, &_value{b}, &[{}], &[{nodes}], {})",
                    refs(rest), graph.output
                ))
            } else if step.ty.is_symbolic_graph() {
                let inputs = args
                    .iter()
                    .zip(&graph.input_names)
                    .map(|(&id, name)| format!("({name:?}, {})", symbolic_spec(id)))
                    .collect::<Vec<_>>()
                    .join(", ");
                checked(format!(
                    "airr_std::tensor::SymbolicGraph::new(vec![{inputs}], &[{nodes}], {})",
                    graph.output
                ))
            } else {
                checked(format!(
                    "airr_std::tensor::Graph::new(&[{}], &[{nodes}], {})",
                    refs(args),
                    graph.output
                ))
            }
        }
        TensorOp::Output => format!("{input}.output().clone()"),
        TensorOp::StableHlo => format!("{input}.stablehlo()"),
        TensorOp::Explain => format!("{input}.explain()"),
        TensorOp::Jit(target) if step.ty.is_symbolic_graph() => checked(format!(
            "{input}.jit(airr_std::tensor::SymbolicBackend::{target:?})"
        )),
        TensorOp::Jit(TensorBackend::Input) => format!("{input}.on_input()"),
        TensorOp::Jit(TensorBackend::Latency) => format!("{input}.latency()"),
        TensorOp::Jit(TensorBackend::Native) => format!("{input}.native()"),
        TensorOp::Jit(TensorBackend::Xla) => checked(format!("{input}.xla()")),
        TensorOp::Jit(TensorBackend::XlaCuda(n)) => checked(format!("{input}.xla_cuda({n})")),
        TensorOp::Jit(TensorBackend::XlaTpu(n)) => checked(format!("{input}.xla_tpu({n})")),
        TensorOp::Jit(TensorBackend::TensorIr(ordinal)) => {
            checked(format!("{input}.tensor_ir({ordinal})"))
        }
        TensorOp::Jit(TensorBackend::CudaWithCpuFallback(ordinal)) => {
            checked(format!("{input}.cuda_with_cpu_fallback({ordinal})"))
        }
        TensorOp::JitPartition(plan) => checked(format!(
            "{input}.cuda_partition({}, &{:?})", plan.ordinal, plan.gpu
        )),
        TensorOp::Execute if steps[first].ty.is_fp16_graph() => {
            let [_,a,b,rest @ ..] = args else { return None };
            let (method, selected) = match stream {
                Some(s) => ("run_on", format!(", {s}")),
                None => ("run", String::new()),
            };
            checked(format!("{input}.{method}(&_value{a}, &_value{b}, &[{}]{selected})", refs(rest)))
        }
        TensorOp::Execute => match stream {
            Some(s) => checked(format!("{input}.run_on(&[{}], {s})", refs(&args[1..]))),
            None => checked(format!("{input}.run(&[{}])", refs(&args[1..]))),
        },
        TensorOp::Add
        | TensorOp::Multiply
        | TensorOp::SubtractScalar(_)
        | TensorOp::Relu
        | TensorOp::Matmul => {
            if step.ty.is_symbolic_spec() {
                let constant = operator_name(op)?;
                let refs = args
                    .iter()
                    .map(|&id| format!("&{}", symbolic_spec(id)))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Some(checked(format!(
                    "airr_std::tensor::{constant}.infer_symbolic(&[{refs}])"
                )));
            }
            let method = match kind? {
                TensorKind::Symbolic | TensorKind::View => return None,
                TensorKind::Spec => "infer",
                TensorKind::Value => "execute",
            };
            let constant = operator_name(op)?;
            let refs = refs(args);
            checked(format!("airr_std::tensor::{constant}.{method}(&[{refs}])"))
        }
        TensorOp::AsVector => wrap(checked(format!("{input}.host_slice()")))?,
        TensorOp::Clone => format!("{input}.clone()"),
        TensorOp::Signature => format!("{input}.spec().clone()"),
        TensorOp::Shape if kind == Some(TensorKind::Symbolic) => format!("{input}.shape()"),
        TensorOp::Shape => wrap(format!("{input}.shape()"))?,
        TensorOp::Strides => wrap(format!("{input}.strides()"))?,
        TensorOp::Dtype => format!("{input}.dtype()"),
        TensorOp::Ndim => format!("{input}.ndim() as i64"),
        TensorOp::Numel => format!("{input}.numel() as i64"),
        TensorOp::Device => format!("{input}.device().to_string()"),
    })
}
