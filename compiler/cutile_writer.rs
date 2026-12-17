//! Optional cutile-ir writer for the structured subset emitted by AirR.
//! Input is verified generic MLIR printed by cuda-tile-opt, one block per region.
//! The caller verifies the decoded module against this input before loading.
use cutile_ir::{
    builder::{OpBuilder, append_op, build_single_block_region},
    bytecode::{BytecodeVersion, Opcode, write_bytecode_version},
    ir::*,
};
use std::{
    collections::HashMap,
    io::{self, Write},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn parse_type(text: &str) -> Result<Type> {
    Type::parse(text).ok_or_else(|| format!("unsupported Tile type {text}").into())
}

fn operation(name: &str, body: &str, results: &[Type]) -> Result<OpBuilder> {
    use Opcode::*;
    let opcode = match name {
        "get_tile_block_id" => GetTileBlockId,
        "constant" => Constant,
        "iota" => Iota,
        "shri" => ShRI,
        "addi" => AddI,
        "muli" => MulI,
        "andi" => AndI,
        "exti" => ExtI,
        "itof" => IToF,
        "ftoi" => FToI,
        "ftof" => FToF,
        "mulf" => MulF,
        "subf" => SubF,
        "absf" => AbsF,
        "ceil" => Ceil,
        "floor" => Floor,
        "negf" => NegF,
        "minf" => MinF,
        "exp" => Exp,
        "exp2" => Exp2,
        "log" => Log,
        "log2" => Log2,
        "rsqrt" => Rsqrt,
        "sqrt" => Sqrt,
        "cos" => Cos,
        "sin" => Sin,
        "tanh" => TanH,
        "ori" => OrI,
        "xori" => XOrI,
        "cmpf" => CmpF,
        "bitcast" => Bitcast,
        "mmaf" => MmaF,
        "extract" => Extract,
        "cat" => Cat,
        "divf" => DivF,
        "maxf" => MaxF,
        "permute" => Permute,
        "reshape" => Reshape,
        "broadcast" => Broadcast,
        "cmpi" => CmpI,
        "select" => Select,
        "make_token" => MakeToken,
        "offset" => Offset,
        "make_tensor_view" => MakeTensorView,
        "make_partition_view" => MakePartitionView,
        "load_view_tko" => LoadViewTko,
        "store_view_tko" => StoreViewTko,
        "load_ptr_tko" => LoadPtrTko,
        "store_ptr_tko" => StorePtrTko,
        "atomic_rmw_tko" => AtomicRMW,
        "addf" => AddF,
        "scan" => Scan,
        "if" => If,
        "yield" => Yield,
        "for" => For,
        "continue" => Continue,
        "return" => Return,
        _ => return Err(format!("unsupported CUDA Tile operation {name}").into()),
    };
    let op = OpBuilder::new(opcode, Location::Unknown);
    let require = |pattern: &str| {
        if body.contains(pattern) {
            Ok(())
        } else {
            Err(format!("{name} requires {pattern}"))
        }
    };
    Ok(match opcode {
        Constant => {
            let [ty @ Type::Tile(tile)] = results else {
                return Err("expected a tile constant".into());
            };
            let (_, rest) = body.split_once("dense<").ok_or("expected dense splat")?;
            let (literal, _) = rest.split_once('>').ok_or("missing splat value")?;
            let bits = match tile.element_type {
                TileElementType::Scalar(ScalarType::I1) => {
                    vec![if literal.parse::<bool>()? { 0xff } else { 0 }]
                }
                TileElementType::Scalar(ScalarType::I16) => {
                    literal.parse::<i16>()?.to_le_bytes().to_vec()
                }
                TileElementType::Scalar(ScalarType::F16 | ScalarType::BF16)
                    if literal.parse::<f32>()?.to_bits() == 0 =>
                {
                    vec![0, 0]
                }
                TileElementType::Scalar(ScalarType::I32) => {
                    literal.parse::<i32>()?.to_le_bytes().to_vec()
                }
                TileElementType::Scalar(ScalarType::I64) => {
                    literal.parse::<i64>()?.to_le_bytes().to_vec()
                }
                TileElementType::Scalar(ScalarType::F32) => {
                    // Generic MLIR uses raw hex for values whose short
                    // decimal spelling would not round trip.
                    let bits = if let Some(hex) = literal.strip_prefix("0x") {
                        u32::from_str_radix(hex, 16)?
                    } else {
                        literal.parse::<f32>()?.to_bits()
                    };
                    bits.to_le_bytes().to_vec()
                }
                _ => return Err("unsupported splat type".into()),
            };
            op.attr(
                "value",
                Attribute::DenseElements(DenseElements {
                    element_type: ty.clone(),
                    shape: tile.shape.clone(),
                    data: bits,
                }),
            )
        }
        Scan => {
            // Generic MLIR elides the default i64 type in integer arrays.
            let identity =
                if body.contains("identities = [0]") || body.contains("identities = [0 : i64]") {
                    Attribute::int(0, ScalarType::I64)
                } else {
                    require("identities = [0.000000e+00 : f32]")?;
                    Attribute::float(0., ScalarType::F32)
                };
            let dim = if body.contains("dim = 0 : i32") {
                0
            } else {
                require("dim = 1 : i32")?;
                1
            };
            let reverse = if body.contains("reverse = true") {
                true
            } else {
                require("reverse = false")?;
                false
            };
            op.attr("dim", Attribute::i32(dim))
                .attr("reverse", Attribute::Bool(reverse))
                .attr("identities", Attribute::Array(vec![identity]))
        }
        Cat => {
            let dim = if body.contains("dim = 0 : i64") {
                0
            } else {
                require("dim = 1 : i64")?;
                1
            };
            op.attr("dim", Attribute::int(dim, ScalarType::I64))
        }
        Permute => {
            require("permutation = array<i32: 1, 0>")?;
            op.attr("permutation", Attribute::DenseI32Array(vec![1, 0]))
        }
        ShRI => {
            require("signedness<unsigned>")?;
            op.attr("signedness", Attribute::i32(Signedness::Unsigned as i64))
        }
        FToI => {
            require("signedness<signed>")?;
            require("rounding<nearest_int_to_zero>")?;
            op.attr("signedness", Attribute::i32(Signedness::Signed as i64))
                .attr(
                    "rounding_mode",
                    Attribute::i32(RoundingMode::NearestIntToZero as i64),
                )
        }
        IToF => {
            require("signedness<signed>")?;
            require("rounding<nearest_even>")?;
            op.attr("signedness", Attribute::i32(Signedness::Signed as i64))
                .attr("rounding_mode", Attribute::i32(0))
        }
        ExtI => {
            require("signedness<signed>")?;
            op.attr("signedness", Attribute::i32(Signedness::Signed as i64))
        }
        CmpI => {
            let predicate = if body.contains("comparison_predicate<equal>") {
                ComparisonPredicate::Equal
            } else {
                require("comparison_predicate<less_than>")?;
                ComparisonPredicate::LessThan
            };
            let sign = if body.contains("signedness<unsigned>") {
                Signedness::Unsigned
            } else {
                require("signedness<signed>")?;
                Signedness::Signed
            };
            op.attr("comparison_predicate", Attribute::i32(predicate as i64))
                .attr("signedness", Attribute::i32(sign as i64))
        }
        MinF | MaxF => {
            require("propagate_nan")?;
            op.attr("propagate_nan", Attribute::Bool(true))
        }
        CmpF => {
            use ComparisonPredicate::*;
            let predicate = [
                ("equal", Equal),
                ("not_equal", NotEqual),
                ("less_than", LessThan),
                ("less_than_or_equal", LessThanOrEqual),
                ("greater_than", GreaterThan),
                ("greater_than_or_equal", GreaterThanOrEqual),
            ]
            .into_iter()
            .find(|(p, _)| body.contains(&format!("comparison_predicate<{p}>")))
            .ok_or("unsupported Tile comparison")?
            .1;
            let order = if predicate == NotEqual {
                require("comparison_ordering<unordered>")?;
                ComparisonOrdering::Unordered
            } else {
                require("comparison_ordering<ordered>")?;
                ComparisonOrdering::Ordered
            };
            op.attr("comparison_predicate", Attribute::i32(predicate as i64))
                .attr("comparison_ordering", Attribute::i32(order as i64))
        }
        Exp | TanH => {
            require("rounding<full>")?;
            op.attr("rounding_mode", Attribute::i32(RoundingMode::Full as i64))
        }
        AddF | SubF | DivF | MulF | FToF | Sqrt => {
            require("rounding<nearest_even>")?;
            op.attr("rounding_mode", Attribute::i32(0))
        }
        MakeTensorView => {
            require("operandSegmentSizes = array<i32: 1, 0, 0>")?;
            op.attr(
                "operandSegmentSizes",
                Attribute::Array(vec![
                    Attribute::i32(1),
                    Attribute::i32(0),
                    Attribute::i32(0),
                ]),
            )
        }
        LoadViewTko | StoreViewTko => {
            require("memory_ordering_semantics = 0")?;
            require("inbounds = array<i1: false, false>")?;
            let sizes = if matches!(opcode, LoadViewTko) {
                require("operandSegmentSizes = array<i32: 1, 2, 1>")?;
                vec![1, 2, 1]
            } else {
                require("operandSegmentSizes = array<i32: 1, 1, 2, 1>")?;
                vec![1, 1, 2, 1]
            };
            op.attr(
                "memory_ordering_semantics",
                Attribute::i32(MemoryOrdering::Weak as i64),
            )
            .attr(
                "inbounds",
                Attribute::Array(vec![Attribute::Bool(false); 2]),
            )
            .attr(
                "operandSegmentSizes",
                Attribute::Array(sizes.into_iter().map(Attribute::i32).collect()),
            )
        }
        AtomicRMW => {
            require("memory_ordering_semantics = 1 : i32")?;
            require("memory_scope = 1 : i32")?;
            let mode = if body.contains("mode = 5 : i32") {
                AtomicRMWMode::Max
            } else {
                require("mode = 4 : i32")?;
                AtomicRMWMode::AddF
            };
            require("operandSegmentSizes = array<i32: 1, 1, 1, 1>")?;
            op.attr(
                "memory_ordering_semantics",
                Attribute::i32(MemoryOrdering::Relaxed as i64),
            )
            .attr("memory_scope", Attribute::i32(MemoryScope::Device as i64))
            .attr("mode", Attribute::i32(mode as i64))
            .attr(
                "operandSegmentSizes",
                Attribute::Array(vec![Attribute::i32(1); 4]),
            )
        }
        LoadPtrTko | StorePtrTko => {
            require("memory_ordering_semantics = 0")?;
            require("operandSegmentSizes = array<i32: 1, 1, 1, 1>")?;
            op.attr(
                "memory_ordering_semantics",
                Attribute::i32(MemoryOrdering::Weak as i64),
            )
            .attr(
                "operandSegmentSizes",
                Attribute::Array(vec![Attribute::i32(1); 4]),
            )
        }
        _ => op,
    })
}

fn parameters<'a>(lines: &mut impl Iterator<Item = &'a str>) -> Result<(Vec<Type>, Vec<String>)> {
    let params = lines
        .next()
        .and_then(|s| s.strip_prefix("^bb0("))
        .and_then(|s| s.strip_suffix("):"))
        .ok_or("missing block parameters")?;
    let mut inputs = vec![];
    let mut names = vec![];
    for arg in params.split(", ") {
        let (name, ty) = arg.split_once(": ").ok_or("invalid block parameter")?;
        names.push(name.to_owned());
        inputs.push(parse_type(ty)?);
    }
    Ok((inputs, names))
}

// Values defined outside a loop are visible inside it. Only explicit
// results escape the body, even if MLIR reuses an argument name later.
fn read_block<'a>(
    lines: &mut impl Iterator<Item = &'a str>,
    m: &mut Module,
    block: BlockId,
    values: &mut HashMap<String, Value>,
    terminator: &str,
) -> Result<()> {
    while let Some(line) = lines.next() {
        let (dest, op) = line
            .split_once(" = \"")
            .unwrap_or(("", line.trim_start_matches('"')));
        let (name, body) = op
            .strip_prefix("cuda_tile.")
            .and_then(|s| s.split_once("\"("))
            .ok_or_else(|| format!("unexpected MLIR line: {line}"))?;
        let (refs, rest) = body.split_once(')').ok_or("invalid operand list")?;
        let operands = refs
            .split(", ")
            .filter(|s| !s.is_empty())
            .map(|key| {
                values
                    .get(key)
                    .copied()
                    .ok_or_else(|| format!("unknown operand {key}"))
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut regions = vec![];
        if matches!(name, "for" | "scan") {
            if name == "for" && rest.trim() != "({" {
                return Err("only a signed Tile for loop is supported".into());
            }
            let (params, names) = parameters(lines)?;
            let (region, body, args) = build_single_block_region(m, &params);
            let mut local = values.clone();
            local.extend(names.into_iter().zip(args));
            read_block(
                lines,
                m,
                body,
                &mut local,
                if name == "for" { "continue" } else { "yield" },
            )?;
            regions.push(region);
        } else if name == "if" {
            if rest.trim() != "({" {
                return Err("unsupported Tile if attributes".into());
            }
            for arm in 0..2 {
                if arm == 1 && lines.next() != Some("}, {") {
                    return Err("Tile if requires two arms".into());
                }
                let (region, body, _) = build_single_block_region(m, &[]);
                read_block(lines, m, body, &mut values.clone(), "yield")?;
                regions.push(region);
            }
        }
        let signature = if !regions.is_empty() {
            lines
                .next()
                .and_then(|line| line.strip_prefix("}) : "))
                .ok_or("missing Tile region result signature")?
        } else {
            rest
        };
        let (_, types) = signature
            .rsplit_once(" -> ")
            .ok_or("missing result types")?;
        // A single view type has nested shape, stride and padding fields.
        // Multi-result operations only return plain tiles and tokens.
        let results = if let Some(list) = types.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
        {
            list.split(", ")
                .filter(|s| !s.is_empty())
                .map(parse_type)
                .collect::<Result<Vec<_>>>()?
        } else {
            vec![parse_type(types)?]
        };
        let mut builder = operation(name, rest, &results)?;
        for region in regions {
            builder = builder.region(region);
        }
        let (op, ids) = builder.operands(operands).results(results).build(m);
        append_op(m, block, op);
        let base = dest.split(':').next().unwrap();
        for (i, &id) in ids.iter().enumerate() {
            let key = if ids.len() == 1 {
                base.to_owned()
            } else {
                format!("{base}#{i}")
            };
            values.insert(key, id);
        }
        if name == terminator {
            return Ok(());
        }
        if matches!(name, "continue" | "yield" | "return") {
            return Err("unexpected Tile terminator".into());
        }
    }
    Err("missing Tile terminator".into())
}

fn main() -> Result<()> {
    let source = io::read_to_string(io::stdin())?;
    let mut lines = source.lines().map(str::trim).filter(|s| !s.is_empty());
    let module = lines.next().ok_or("missing module")?;
    let entry = lines.next().ok_or("missing entry")?;
    if !module.starts_with("\"cuda_tile.module\"")
        || !entry.starts_with("\"cuda_tile.entry\"")
        || !entry.contains("sym_name = \"airr_tile\"")
    {
        return Err("expected a single airr_tile entry".into());
    }
    let (inputs, names) = parameters(&mut lines)?;
    let mut m = Module::new("kernels");
    let (region, block, args) = build_single_block_region(&mut m, &inputs);
    let mut values: HashMap<_, _> = names.into_iter().zip(args).collect();
    read_block(&mut lines, &mut m, block, &mut values, "return")?;
    if !lines.eq(["}) : () -> ()", "}) : () -> ()"]) {
        return Err("expected the end of one entry and module".into());
    }
    let (entry, _) = OpBuilder::new(Opcode::Entry, Location::Unknown)
        .attr("sym_name", Attribute::String("airr_tile".into()))
        .attr(
            "function_type",
            Attribute::Type(Type::Func(FuncType {
                inputs,
                results: vec![],
            })),
        )
        .region(region)
        .build(&mut m);
    m.functions.push(entry);
    let bytes = write_bytecode_version(&m, BytecodeVersion::V13_4)?;
    io::stdout().write_all(&bytes)?;
    Ok(())
}
