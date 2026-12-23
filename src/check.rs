mod airr {
    airr_embed::compiler_modules!();
}
mod arrays;
mod bindings;
mod boxed;
mod closures;
mod columns;
mod constants;
mod contracts;
pub(crate) use arrays::specialize_lengths;
pub(crate) use closures::callable_signature;
#[cfg(feature = "ts")]
pub(crate) use closures::export_callback;
pub(crate) use constants::{
    Constants, evaluate_constants, interpret, named as constant_value, validate_proofs,
};
pub(crate) use contracts::{
    ContractSession, EntryGuards, GuardField, ordered_parameter, validate_contracts,
};
pub(crate) use {
    closures::captures,
    constants::owns_constant_data,
    contracts::{Rewrite as PrefixRewrite, ordered_sequence},
};
#[cfg(feature = "compiler")]
pub(crate) use {
    constants::prove_target,
    repl::{ReplHistory, ReplSlot, ReplSlots},
};
mod decisions;
mod enums;
mod flow;
mod functions;
pub(crate) mod graph;
pub(crate) use functions::validate_declarations;
mod hash;
pub(crate) use hash::key_method;
#[cfg(feature = "analysis")]
pub(crate) mod hints;
pub(crate) mod indexed;
mod indexing;
pub(crate) mod inductive;
mod inference;
mod markers;
mod methods;
mod moves;
pub(crate) use moves::LastUses;
mod named;
mod natural;
mod finite;
mod nullable;
mod ownership;
mod places;
mod refinements;
mod query;
mod ranges;
mod reference_joins;
mod references;
#[cfg(feature = "compiler")]
mod repl;
mod result;
mod rust_block;
mod rust_callbacks;
use references::{BorrowInput, LocalReference, Locals};
mod cursors;
mod parallel;
mod scoped;
mod signature;
mod threads;
#[cfg(feature = "compiler")]
mod tensor;
#[cfg(feature = "compiler")]
mod tensor_view;
#[cfg(feature = "compiler")]
mod simt;
#[cfg(feature = "compiler")]
mod cute;
#[cfg(feature = "compiler")]
mod tile;
mod unification;
use crate::diagnostic::{Diagnostic, Position};
use crate::modules::{FunctionId, Item, Project};
use crate::parser::{Argument, Expr, Statement, TypeName};
use crate::value::{
    BigOp, CharOp, ClosureType, Element, ErrorSet, HashOp, HashType, NativeType, Operator, RegexOp,
    TensorOp, Ty, Value, Values,
};
pub(crate) use signature::bind_arguments;
use std::{
    collections::{BTreeSet, HashMap},
    rc::Rc,
};

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Target {
    Item(Item),
    Builtin(Operator),
}

enum Callee {
    Borrowing(references::BorrowingClosure),
    From(Ty),
    Receiver(usize, Option<BorrowInput>),
    Value(usize),
    Named(Option<Target>),
}

fn bound_scope(
    bounds: &HashMap<String, Vec<usize>>,
) -> HashMap<String, crate::modules::ReceiverBounds> {
    bounds
        .iter()
        .map(|(name, ids)| {
            (
                name.clone(),
                [(Vec::new(), ids.clone())].into_iter().collect(),
            )
        })
        .collect()
}

#[derive(PartialEq, Eq)]
enum TestEntry {
    Inferred,
    Annotated,
}

#[derive(Default, PartialEq, Eq)]
struct ActiveCall {
    function: Option<FunctionId>,
    test_entry: Option<TestEntry>,
    allowed: Option<crate::value::ErrorSet>,
    callbacks: Vec<ClosureType>,
    type_bounds: HashMap<String, Vec<usize>>,
    receivers: HashMap<usize, crate::modules::ReceiverBounds>,
    readonly: BTreeSet<String>,
    doc_scope: bool,
    result_exits: Vec<result::CallExit>,
    returns: Vec<result::CallExit>,
    owner_depth: usize,
    can_raise: bool,
    catch_index: bool,
    first_step: usize,
    first_bound: usize,
}

#[derive(Clone, Copy)]
struct Call<'s> {
    name: &'s str,
    arguments: &'s [Argument<'s>],
    places: &'s [Option<BorrowInput>],
    types: &'s [TypeName],
    pos: Position,
}

pub enum Instruction {
    BlockArgument(usize),
    Alias(usize),
    Literal(Value),
    Apply(Operator, Vec<usize>),
    RustCall(Rc<crate::rust_crates::RustFunction>, Vec<usize>),
    #[cfg(feature = "ts")]
    TsCall(Rc<crate::ts::Call>, Vec<usize>),
}

impl Instruction {
    pub fn inputs(&self) -> &[usize] {
        match self {
            Self::Apply(_, args) | Self::RustCall(_, args) => args,
            #[cfg(feature = "ts")]
            Self::TsCall(_, args) => args,
            Self::Alias(input) => std::slice::from_ref(input),
            Self::Literal(_) | Self::BlockArgument(_) => &[],
        }
    }
}

#[derive(Clone)]
pub(crate) struct InlineSite {
    pub file: Rc<str>,
    pub artifact_file: Rc<str>,
    pub pos: Position,
    #[cfg(feature = "compiler")]
    pub device_function: Option<Rc<str>>,
    pub parent: Option<Rc<InlineSite>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RefinementFact {
    VerifiedIndex,
    VerifiedSwap,
    FiniteConversion,
    NonEmptyHead,
    // Signed MIN / -1 and MIN % -1 can still overflow.
    NonzeroDivisor,
}

impl Step {
    pub(crate) fn runtime_error(&self, kind: &'static str, message: impl Into<String>) -> String {
        Diagnostic::new(kind, self.pos, message).at(&self.artifact_source)
    }

    pub(crate) fn artifact_location(&self) -> String {
        format!(
            "{}:{}:{}",
            self.artifact_source, self.pos.line, self.pos.column
        )
    }

    pub fn nonzero_divisor(&self) -> bool {
        self.refinement == Some(RefinementFact::NonzeroDivisor)
    }

    pub fn refined_index(&self) -> bool {
        matches!(
            self.refinement,
            Some(RefinementFact::NonEmptyHead | RefinementFact::VerifiedIndex)
        )
    }

    pub fn verified_swap(&self) -> bool {
        self.refinement == Some(RefinementFact::VerifiedSwap)
    }
}

pub struct Step {
    #[cfg(any(feature = "ts", feature = "cpp-codegen"))]
    pub(crate) binding_name: Option<Box<str>>,
    pub(crate) caller: Option<Rc<InlineSite>>,
    pub block: usize,
    empty_group: Option<usize>,
    /// Text backed exclusively by literals or static Rust borrows.
    /// Owned literals use the same text storage in the interpreter.
    pub static_text: bool,
    /// A range and a Vec share the same element layout in the execution IR.
    /// Only the former needs an explicit copy at a by-value boundary.
    pub borrowed_slice: bool,
    /// A shared view returned by a native receiver method, including its
    /// Option payload. Explicitly cloning the payload ends this dependency.
    pub receiver_view: bool,
    pub analysis_only: bool,
    /// Part of an inlined no_alloc function borrowing a vector. Its
    /// concrete storage and last uses must also be checked in the caller.
    pub(crate) allocation_bound: bool,
    pub proven_safe: bool,
    refinement: Option<RefinementFact>,
    /// The overflow test whose successful edge supplies this arithmetic value.
    pub overflow_guard: Option<usize>,
    pub instruction: Instruction,
    pub ty: Ty,
    pub pos: Position,
    pub source: Rc<str>,
    pub(crate) artifact_source: Rc<str>,
}

pub enum Terminator {
    Jump {
        to: usize,
        args: Vec<usize>,
    },
    Branch {
        condition: usize,
        yes: usize,
        no: usize,
    },
    Panic(usize),
    Return,
}

#[derive(Default)]
pub struct Block {
    pub arguments: Vec<usize>,
    pub end: Option<Terminator>,
    pub range_loop: Option<RangeLoop>,
    pub(crate) chunks_loop: Option<ChunksLoop>,
    #[cfg(feature = "cpp-codegen")]
    /// Final conditional block, including short-circuit conditions.
    pub(crate) loop_test: Option<usize>,
    #[cfg(feature = "cpp-codegen")]
    /// Payload of a standard range or slice traversal.
    pub(crate) iter_item: Option<usize>,
    #[cfg(feature = "cpp-codegen")]
    /// Value, module and line of an exit that can reuse a previous
    /// definition without emitting a new instruction (e.g. `if flag { x }`).
    pub(crate) exit_site: Option<(usize, usize, usize)>,
}

/// Checked single-block iterator body. The original CFG remains available
/// when native lowering cannot preserve all uses of the item.
#[derive(Clone, Copy)]
pub struct RangeLoop {
    pub header: usize,
    pub body: usize,
    pub exit: usize,
    pub item: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct ChunksLoop {
    pub region: RangeLoop,
    pub source: usize,
    pub width: usize,
    pub offset: usize,
}

/// Resolved operation corresponding to a source expression. The Rust emitter
/// uses these links to retain the surface structure after safety checking.
pub(crate) struct SourceSite {
    pub value: usize,
    pub target: Option<Target>,
    pub borrowed: bool,
}
impl SourceSite {
    pub fn compatible(&self, steps: &[Step], other: &Self, other_steps: &[Step]) -> bool {
        let (a, b) = (&steps[self.value], &other_steps[other.value]);
        self.target == other.target
            && self.borrowed == other.borrowed
            && a.ty == b.ty
            && a.proven_safe == b.proven_safe
            && a.refinement == b.refinement
            && a.overflow_guard.is_some() == b.overflow_guard.is_some()
            && match (&a.instruction, &b.instruction) {
                (Instruction::Apply(x, lhs), Instruction::Apply(y, rhs)) => {
                    // Repeated inlining assigns distinct cleanup scopes.
                    // Rust uses lexical ownership for the same box operation.
                    (x == y || matches!((x, y),
                        (Operator::BoxNew(_), Operator::BoxNew(_))
                            | (Operator::BoxTake(..), Operator::BoxTake(..))))
                        && lhs
                            .iter()
                            .map(|&i| &steps[i].ty)
                            .eq(rhs.iter().map(|&i| &other_steps[i].ty))
                }
                (Instruction::RustCall(x, lhs), Instruction::RustCall(y, rhs)) => {
                    x.path == y.path
                        && lhs
                            .iter()
                            .map(|&i| &steps[i].ty)
                            .eq(rhs.iter().map(|&i| &other_steps[i].ty))
                }
                (Instruction::Literal(x), Instruction::Literal(y)) => x == y,
                (Instruction::Alias(_), Instruction::Alias(_))
                | (Instruction::BlockArgument(_), Instruction::BlockArgument(_)) => true,
                _ => false,
            }
    }
}
type SourceSites = HashMap<(usize, usize, usize), Option<SourceSite>>;

/// Concrete arguments and result of an inlined source definition, in declaration order.
pub(crate) struct NativeCall {
    pub caller: (usize, Position),
    pub module: usize,
    pub definition: Position,
    /// The selected implementation, including statically dispatched trait methods.
    pub reference_target: Option<FunctionId>,
    pub inputs: Vec<usize>,
    pub output: usize,
}

pub struct Checked {
    #[cfg(feature = "cpp-codegen")]
    pub(crate) frame_definition: Option<FunctionId>,
    pub(crate) native_calls: Vec<NativeCall>,
    pub is_async: bool,
    pub(crate) sites: SourceSites,
    pub functions: Vec<Checked>,
    pub workers: Vec<Checked>,
    pub blocks: Vec<Block>,
    pub outputs: Vec<usize>,
    pub steps: Vec<Step>,
    pub setup_steps: usize,
}

impl Checked {
    pub(crate) fn frames(&self) -> impl Iterator<Item = &Checked> {
        fn visit<'a>(p: &'a Checked, frames: &mut Vec<&'a Checked>) {
            frames.push(p);
            for f in p.functions.iter().chain(&p.workers) {
                visit(f, frames);
            }
        }
        let mut frames = vec![];
        visit(self, &mut frames);
        frames.into_iter()
    }

    // The host emitter can attach user impls to the generated Rust types.
    // Other backends must not silently use the equality of the field layout.
    pub(crate) fn key_impl_site(&self, project: &Project<'_>) -> Option<&Step> {
        self.frames().find_map(|frame| frame.steps.iter().find(|s| {
            let Instruction::Apply(op, args) = &s.instruction else { return false };
            let Some(&first) = args.first() else { return false };
            let ty = &frame.steps[first].ty;
            match (op, ty) {
                (Operator::Hash(h), Ty::Hash(t)) if h.needs_key() => {
                    !project.structural_trait(t.key(), "PartialEq") || !project.structural_trait(t.key(), "Hash")
                        || args.get(1).is_some_and(|&q| !t.accepts_query(&frame.steps[q].ty))
                }
                (Operator::Eq | Operator::Ne | Operator::AssertEq | Operator::AssertNe,
                    Ty::Struct(_) | Ty::Enum(_)) => !project.structural_trait(ty, "PartialEq")
                    && project.implements_key_trait(ty, "PartialEq", s.pos).unwrap_or(false),
                _ => false,
            }
        }))
    }

    #[cfg(feature = "mlir")]
    pub(crate) fn needs_rust(&self, project: &Project<'_>) -> bool {
        use Operator::*;
        // A folded constant can be the only step left. The CPU word layout
        // must support every nested field, even when no cast remains.
        fn native_layout(ty: &Ty) -> bool {
            match ty {
                Ty::Future(_) | Ty::Vector(Element::RustNumber(_)) => true,
                Ty::RustNumber(n) => *n != crate::value::RustNumber::I32,
                Ty::Vector(e) => native_layout(&e.ty()),
                Ty::Struct(s) if s.is_array() => native_layout(&s.0.arguments[0]),
                Ty::Struct(s) => s.0.fields.iter().any(|f| native_layout(&f.ty)),
                Ty::Closure(c) => c.0.captures.iter().any(|f| native_layout(&f.ty)),
                Ty::Enum(e) => e.0.variants.iter().flat_map(|v| &v.fields).any(native_layout),
                Ty::Hash(t) => t.0.iter().any(native_layout),
                _ => false,
            }
        }
        self.key_impl_site(project).is_some() || self.frames().any(|p| {
            p.is_async
                || p.has_panic()
                || p.steps.iter().any(|s| {
                    matches!(s.instruction, Instruction::RustCall(..))
                        || matches!(&s.instruction, Instruction::Apply(op, _) if op.needs_native_layout())
                        || native_layout(&s.ty)
                        // The CPU builder represents bytes as widened words.
                        // Use the host for operations that depend on the exact width.
                        || matches!(&s.instruction, Instruction::Apply(
                            Not | BitNot | ShiftRight | ShiftLeft, _)
                            if s.ty.unsigned_bits().is_some())
                        || matches!(&s.instruction, Instruction::Apply(
                            WrappingAdd | WrappingSub | Add | Sub | Mul | Div | Rem, _)
                            if s.ty == Ty::U8)
                })
        })
    }

    pub(crate) fn has_panic(&self) -> bool {
        self.blocks
            .iter()
            .any(|block| matches!(block.end, Some(Terminator::Panic(_))))
    }
}

fn number(digits: &str, negative: bool, pos: Position) -> Result<Value, Diagnostic> {
    if digits.contains(['.', 'e', 'E']) {
        let value: f64 = digits
            .parse()
            .map_err(|_| Diagnostic::new("ParseError", pos, "invalid f64 literal"))?;
        Ok(Value::F64(
            (if negative { -value } else { value }).to_bits(),
        ))
    } else {
        let magnitude = digits.parse::<u64>().ok();
        let value = magnitude.and_then(|m| {
            let m = i128::from(m);
            i64::try_from(if negative { -m } else { m }).ok()
        });
        value
            .map(Value::I64)
            .ok_or_else(|| Diagnostic::new("OverflowError", pos, "literal outside i64 range"))
    }
}

fn unsigned_literal(ty: &Ty, digits: &str, pos: Position) -> Result<Value, Diagnostic> {
    if *ty == Ty::Usize {
        return usize_literal(digits, pos);
    }
    Value::typed_number(ty, digits, false).ok_or_else(|| {
        Diagnostic::new(
            "OverflowError",
            pos,
            format!("literal outside {ty:?} range"),
        )
    })
}

fn usize_literal(digits: &str, pos: Position) -> Result<Value, Diagnostic> {
    digits.parse().map(Value::Usize).map_err(|_| {
        Diagnostic::new(
            "OverflowError",
            pos,
            "invalid or out-of-range usize literal",
        )
    })
}

pub(crate) fn named_constant(name: &str) -> Option<Value> {
    use crate::value::WideBits;
    Some(match name {
        "NULL" => Value::Null,
        "true" => Value::Bool(true),
        "false" => Value::Bool(false),
        "Inf" | "f64::INFINITY" => Value::F64(f64::INFINITY.to_bits()),
        "f64::NEG_INFINITY" => Value::F64(f64::NEG_INFINITY.to_bits()),
        "NaN" | "f64::NAN" => Value::F64(f64::NAN.to_bits()),
        "f32::INFINITY" => Value::F32(f32::INFINITY.to_bits()),
        "f32::NEG_INFINITY" => Value::F32(f32::NEG_INFINITY.to_bits()),
        "f32::NAN" => Value::F32(f32::NAN.to_bits()),
        "i8::MAX" => Value::I8(i8::MAX),
        "i8::MIN" => Value::I8(i8::MIN),
        "i16::MAX" => Value::I16(i16::MAX),
        "i16::MIN" => Value::I16(i16::MIN),
        "i32::MAX" => Value::I32(i32::MAX),
        "i32::MIN" => Value::I32(i32::MIN),
        "i64::MAX" => Value::I64(i64::MAX),
        "i64::MIN" => Value::I64(i64::MIN),
        "i128::MAX" => Value::I128(WideBits::new(i128::MAX as u128)),
        "i128::MIN" => Value::I128(WideBits::new(i128::MIN as u128)),
        "isize::MAX" => Value::Isize(isize::MAX as i64),
        "isize::MIN" => Value::Isize(isize::MIN as i64),
        "u128::MAX" => Value::U128(WideBits::new(u128::MAX)),
        "u128::MIN" => Value::U128(WideBits::new(u128::MIN)),
        "u16::MAX" => Value::U16(u16::MAX),
        "u16::MIN" => Value::U16(u16::MIN),
        "f32::MAX" => Value::F32(f32::MAX.to_bits()),
        "f32::MIN" => Value::F32(f32::MIN.to_bits()),
        "f64::MAX" => Value::F64(f64::MAX.to_bits()),
        "f64::MIN" => Value::F64(f64::MIN.to_bits()),
        "u64::MAX" => Value::U64(u64::MAX),
        "u32::MAX" => Value::U32(u32::MAX),
        "usize::MAX" => Value::Usize(usize::MAX),
        "u8::MAX" => Value::U8(u8::MAX),
        "u64::MIN" => Value::U64(u64::MIN),
        "u32::MIN" => Value::U32(u32::MIN),
        "usize::MIN" => Value::Usize(usize::MIN),
        "u8::MIN" => Value::U8(u8::MIN),
        _ => return None,
    })
}

pub fn builtin(name: &str) -> Option<Operator> {
    Some(match name {
        "c" => Operator::Vector,
        "tensor" => Operator::Tensor(TensorOp::New(Ty::Null)),
        "to_device" => Operator::Tensor(TensorOp::ToDevice(0)),
        "to_cpu" => Operator::Tensor(TensorOp::ToCpu),
        "to_cpu_async" => Operator::Tensor(TensorOp::ToCpuAsync),
        "item_async" => Operator::Tensor(TensorOp::ItemAsync),
        "gpu_layout_make" => Operator::Tensor(TensorOp::LayoutMake),
        "gpu_layout_make_tv" => Operator::Tensor(TensorOp::LayoutMakeTv),
        "gpu_layout_tiled_copy" => Operator::Tensor(TensorOp::TiledCopy),
        "gpu_layout_mma_atom" => Operator::Tensor(TensorOp::MmaAtom),
        "gpu_layout_tiled_mma" => Operator::Tensor(TensorOp::TiledMma),
        "gpu_layout_size" => Operator::Tensor(TensorOp::LayoutSize),
        "gpu_layout_cosize" => Operator::Tensor(TensorOp::LayoutCosize),
        "gpu_layout_offset" => Operator::Tensor(TensorOp::LayoutOffset),
        "gpu_layout_byte_offset" => Operator::Tensor(TensorOp::LayoutByteOffset),
        "gpu_layout_mapping" => Operator::Tensor(TensorOp::ViewMapping),
        "gpu_layout_view" => Operator::Tensor(TensorOp::View),
        "gpu_layout_transpose" => Operator::Tensor(TensorOp::ViewTranspose),
        "gpu_layout_slice" => Operator::Tensor(TensorOp::ViewSlice),
        "gpu_layout_local_tile" => Operator::Tensor(TensorOp::ViewTile),
        "gpu_layout_reshape" => Operator::Tensor(TensorOp::ViewReshape),
        "gpu_layout_contiguous" => Operator::Tensor(TensorOp::ViewPack),
        "gpu_layout_get" => Operator::Tensor(TensorOp::ViewGet),
        "gpu_layout_copy" => Operator::Tensor(TensorOp::ViewCopy),
        "gpu_stream" => Operator::Tensor(TensorOp::CudaStream(0)),
        "gpu_capture" => Operator::Tensor(TensorOp::CudaCapture(Default::default(), -1)),
        "gpu_replay" => Operator::Tensor(TensorOp::CudaReplay),
        "gpu_rebind" => Operator::Tensor(TensorOp::CudaRebind),
        "gpu_widen" => Operator::Tensor(TensorOp::SimtWiden),
        "gpu_round_to" => Operator::Tensor(TensorOp::SimtRound(Ty::Null)),
        "rng_key" => Operator::Tensor(TensorOp::RandomKey),
        "rng_bits" => Operator::Tensor(TensorOp::RandomBits),
        "tensor_data_dim" => Operator::Tensor(TensorOp::DataDim),
        "tensor_register" => Operator::Tensor(TensorOp::Register),
        "tensor_implementation" => Operator::Tensor(TensorOp::Implementation),
        "tensor_vjp" => Operator::Tensor(TensorOp::Vjp(false)),
        "tensor_jvp" => Operator::Tensor(TensorOp::Jvp),
        "tensor_with_vjp" => Operator::Tensor(TensorOp::WithVjp(false)),
        "tensor_with_jvp" => Operator::Tensor(TensorOp::WithJvp),
        "tensor_shard_rows" => Operator::Tensor(TensorOp::ShardRows),
        "tensor_shard_k" => Operator::Tensor(TensorOp::ShardK),
        "tensor_with_row_shard" => Operator::Tensor(TensorOp::WithRowShard),
        "train_save_checkpoint" => Operator::Tensor(TensorOp::SaveCheckpoint),
        "train_load_checkpoint" => Operator::Tensor(TensorOp::LoadCheckpoint),
        "gpu_memory_info" => Operator::Tensor(TensorOp::CudaMemoryInfo),
        "gpu_set_pool_limit" => Operator::Tensor(TensorOp::CudaPoolLimit),
        "matmul" => Operator::Tensor(TensorOp::Matmul),
        "launch" => Operator::Tensor(TensorOp::Launch(Default::default(), 0, 0)),
        "tile_exp" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Exp)),
        "tile_exp2" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Exp2)),
        "tile_log" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Log)),
        "tile_log2" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Log2)),
        "tile_sqrt" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Sqrt)),
        "tile_rsqrt" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Rsqrt)),
        "tile_sin" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Sin)),
        "tile_cos" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Cos)),
        "tile_tanh" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Tanh)),
        "tile_abs" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Abs)),
        "tile_ceil" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Ceil)),
        "tile_floor" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Floor)),
        "tile_minimum" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Min)),
        "tile_maximum" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Max)),
        "tile_where" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Where)),
        "tile_keep" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Keep(0))),
        "tile_dropout" => Operator::Tensor(TensorOp::TileDropout(0)),
        "tile_valid" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Valid)),
        "tile_coord" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Coord(0))),
        "tile_logical_and" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::And)),
        "tile_logical_or" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Or)),
        "tile_logical_not" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Not)),
        "tile_round_bf16" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::RoundBF16)),
        "tile_round_fp16" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::RoundFP16)),
        "tile_round_e4m3fn" => {
            Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::RoundE4M3FN))
        }
        "tile_round_e5m2" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::RoundE5M2)),
        "tile_round_e2m1fn" => {
            Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::RoundE2M1FN))
        }
        "tile_widen" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Widen)),
        "tile_extract" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Extract(
            0, 0, 0, 0,
        ))),
        "tile_cumsum" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Scan(0, false))),
        "tile_cat" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Cat(0))),
        "tile_reshape" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Reshape(0, 0))),
        "tile_transpose" => Operator::Tensor(TensorOp::TileMath(crate::value::TileFn::Transpose)),
        "tile_broadcast" => Operator::Tensor(TensorOp::TileBroadcast(0)),
        "tile_block_scale" => Operator::Tensor(TensorOp::TileBlockScale(0)),
        "tile_gather" => Operator::Tensor(TensorOp::TileGather(Default::default())),
        "tile_scatter_sum" => Operator::Tensor(TensorOp::TileScatterSum(0)),
        "tile_histogram" => Operator::Tensor(TensorOp::TileHistogram),
        "tile_last_index" => Operator::Tensor(TensorOp::TileLastIndex),
        "tile_indices" => Operator::Tensor(TensorOp::TileIndices),
        "tile_scatter" => Operator::Tensor(TensorOp::TileScatter(Default::default())),
        "tile_load" => Operator::Tensor(TensorOp::TileLoad),
        "tile_store" => Operator::Tensor(TensorOp::TileStore),
        "tile_id" => Operator::Tensor(TensorOp::TileId),
        "tile_sum" => Operator::Tensor(TensorOp::TileReduce(crate::value::Fold::Sum,0,0)),
        "tile_max" => Operator::Tensor(TensorOp::TileReduce(crate::value::Fold::Max,0,0)),
        "tile_mean" => Operator::Tensor(TensorOp::TileReduce(crate::value::Fold::Mean,0,0)),
        "tile_mma" => Operator::Tensor(TensorOp::TileProduct(true,0)),
        "tile_matmul" => Operator::Tensor(TensorOp::TileProduct(false,0)),
        "tile_permute" => Operator::Tensor(TensorOp::TilePermute),
        "gpu_launch" => Operator::Tensor(TensorOp::Simt(String::new(), 0, Default::default())),
        "parallel_launch" => Operator::Tensor(TensorOp::Parallel(Default::default())),
        "parallel_index" => Operator::Tensor(TensorOp::ParallelIndex),
        "gpu_global_idx" => Operator::Tensor(TensorOp::GlobalIdx(0)),
        "gpu_block_idx" => Operator::Tensor(TensorOp::BlockIdx(0)),
        "gpu_block_dim" => Operator::Tensor(TensorOp::BlockDim(0)),
        "gpu_thread_idx" => Operator::Tensor(TensorOp::ThreadIdx(0)),
        "gpu_shared" => Operator::Tensor(TensorOp::Shared(Ty::Null, 0)),
        "gpu_barrier" => Operator::Tensor(TensorOp::Barrier),
        "gpu_copy_async" => Operator::Tensor(TensorOp::CopyAsync),
        "gpu_commit_group" => Operator::Tensor(TensorOp::CommitGroup),
        "gpu_wait_group" => Operator::Tensor(TensorOp::WaitGroup(0)),
        "gpu_mbarrier" => Operator::Tensor(TensorOp::MBarrier(0)),
        "gpu_warp_size" => Operator::Tensor(TensorOp::WarpSize),
        "gpu_warp_id" => Operator::Tensor(TensorOp::WarpId),
        "gpu_lane_id" => Operator::Tensor(TensorOp::LaneId),
        "gpu_block_sum" => Operator::Tensor(TensorOp::BlockSum),
        "gpu_block_prefix_sum" => Operator::Tensor(TensorOp::BlockPrefix(false)),
        "gpu_block_broadcast" => Operator::Tensor(TensorOp::BlockBroadcast(0)),
        "gpu_warp_sum" => Operator::Tensor(TensorOp::WarpSum),
        "gpu_warp_prefix_sum" => Operator::Tensor(TensorOp::WarpPrefix(false)),
        "gpu_warp_broadcast" => Operator::Tensor(TensorOp::WarpBroadcast(0, 0)),
        "gpu_shuffle_up" => Operator::Tensor(TensorOp::ShuffleUp(0, 0)),
        "gpu_shuffle_down" => Operator::Tensor(TensorOp::ShuffleDown(0, 0)),
        "gpu_shuffle_xor" => Operator::Tensor(TensorOp::ShuffleXor(0, 0)),
        "gpu_syncwarp" => Operator::Tensor(TensorOp::SyncWarp(0)),
        "trace" => Operator::Tensor(TensorOp::Trace(Default::default())),
        "jit" => Operator::Tensor(TensorOp::Jit(crate::value::TensorBackend::Native)),
        "stablehlo" => Operator::Tensor(TensorOp::StableHlo),
        "explain" => Operator::Tensor(TensorOp::Explain),
        "tensor_spec" => Operator::Tensor(TensorOp::Spec(Ty::Null)),
        "zeros" | "ones" => Operator::Tensor(TensorOp::Fill(Ty::Null, name == "ones")),
        "relu" => Operator::Tensor(TensorOp::Relu),
        "as_vector" => Operator::Tensor(TensorOp::AsVector),
        "shape" | "strides" | "dtype" | "ndim" | "numel" => Operator::Tensor(TensorOp::query(name)?),
        "append" => Operator::Append,
        "reserve_hint" => Operator::ReserveHint,
        "fill_vector" => Operator::Repeat,
        "integer" => Operator::Filled(Element::I64),
        "double" => Operator::Filled(Element::F64),
        "logical" => Operator::Filled(Element::Bool),
        "character" => Operator::Filled(Element::String),
        "length" => Operator::Length,
        "indices" => Operator::Indices,
        "nchar" => Operator::Nchar,
        "paste0" => Operator::Paste0,
        "join_text" => Operator::JoinText,
        "print" => Operator::Print,
        "assert" => Operator::Assert,
        "assert_eq" => Operator::AssertEq,
        "assert_ne" => Operator::AssertNe,
        "assert_abs_diff_eq" => Operator::AssertAbsDiffEq,
        "assert_relative_eq" => Operator::AssertRelativeEq,
        "assert_ulps_eq" => Operator::AssertUlpsEq,
        "is_nan" => Operator::IsNan,
        "is_finite" => Operator::IsFinite,
        "as_f64" => Operator::AsF64,
        "checked_f64" => Operator::CheckedF64,
        "as_i64" => Operator::CheckedI64,
        "checked_length" => Operator::CheckedLength,
        "as_u8" => Operator::CheckedU8,
        "string_bytes" => Operator::AsBytes,
        "utf8_next_char" => Operator::Char(CharOp::Next),
        "char_is_alphabetic" => Operator::Char(CharOp::IsAlphabetic),
        "char_is_alphanumeric" => Operator::Char(CharOp::IsAlphanumeric),
        "char_is_ascii_alphabetic" => Operator::Char(CharOp::IsAsciiAlphabetic),
        "char_is_ascii_alphanumeric" => Operator::Char(CharOp::IsAsciiAlphanumeric),
        "slice_first" => Operator::SliceFirst(Ty::Null),
        "string_get_range" => Operator::StringRange(Ty::Null),
        "string_as_str" => Operator::BorrowStr,
        "string_starts_with" => Operator::StartsWith,
        "char_len_utf8" => Operator::Char(CharOp::LenUtf8),
        "char_to_string" => Operator::Char(CharOp::ToString),
        "copy_bytes" => Operator::CopyBytes,
        "from_utf8" => Operator::FromUtf8,
        "sqrt_f64" => Operator::Sqrt,
        "abs_f64" => Operator::AbsF64,
        "wrapping_add_i64" | "wrapping_add_usize" => Operator::WrappingAdd,
        "wrapping_sub_i64" | "wrapping_sub_usize" => Operator::WrappingSub,
        "wrapping_mul_i64" | "wrapping_mul_usize" => Operator::WrappingMul,
        "add_overflows_i64" => Operator::AddOverflows,
        "sub_overflows_i64" => Operator::SubOverflows,
        "mul_overflows_i64" => Operator::MulOverflows,
        "bitwAnd" => Operator::BitAnd,
        "bitwOr" => Operator::BitOr,
        "bitwXor" => Operator::BitXor,
        "bitwNot" => Operator::BitNot,
        "bitwShiftL" => Operator::ShiftLeft,
        "bitwShiftR" => Operator::ShiftRight,
        "parse_int" => Operator::ParseInt,
        "parse_usize_parts" => Operator::ParseUsizeParts,
        "parse_int_parts" => Operator::ParseIntParts,
        "parse_float" => Operator::ParseFloat,
        "format_fixed" => Operator::FormatFixed,
        "compare_utf8" => Operator::StringCmp,
        "compare_float_total" => Operator::FloatTotalCmp,
        "box_new" => Operator::BoxNew(0),
        "parallel_collect" => Operator::Thread(crate::value::ThreadOp::Collect(
            0,
            Element::I64,
            Default::default(),
        )),
        "parallel_reduce" => Operator::Thread(crate::value::ThreadOp::Reduce(
            0,
            0,
            Ty::Null,
            Default::default(),
        )),
        "parallel_join" => Operator::Thread(crate::value::ThreadOp::Fork(
            0,
            0,
            0,
            crate::value::RecordType::tuple(vec![]),
            Default::default(),
        )),
        "parallel_cancelled" => Operator::Thread(crate::value::ThreadOp::Cancelled),
        "parallel_apply" => Operator::Thread(crate::value::ThreadOp::Apply),
        "thread_name" => Operator::Thread(crate::value::ThreadOp::Name),
        "thread_id" => Operator::Thread(crate::value::ThreadOp::Id),
        "thread_scope" => Operator::Thread(crate::value::ThreadOp::Scope(0)),
        "thread_spawn" => Operator::Thread(crate::value::ThreadOp::Spawn(
            0,
            0,
            crate::value::RecordType::join_handle(Ty::Null, Default::default()),
        )),
        "regex_compile" => Operator::Regex(RegexOp::Compile),
        "regex_test" => Operator::Regex(RegexOp::Test),
        "regex_next" => Operator::Regex(RegexOp::Next),
        "regex_replace" => Operator::Regex(RegexOp::Replace),
        "regex_replace_all" => Operator::Regex(RegexOp::ReplaceAll),
        "bigint_parse" => Operator::Big(BigOp::Parse),
        "bigint_from_i64" => Operator::Big(BigOp::FromInt),
        "bigint_text" => Operator::Big(BigOp::Text),
        "hash_contains" => Operator::Hash(HashOp::Contains),
        "hash_finish" => Operator::Hash(HashOp::Finish),
        "hash_bytes" => Operator::Hash(HashOp::Bytes),
        "hash_entries" => Operator::Hash(HashOp::Entries),
        "hash_set_put" => Operator::Hash(HashOp::Put),
        "hash_set_remove" => Operator::Hash(HashOp::Remove),
        "hash_set_insert_result" => Operator::Hash(HashOp::SetInsert),
        "hash_set_remove_result" => Operator::Hash(HashOp::SetRemove),
        "copy_borrowed" => Operator::CopyBorrowed,
        "type_of" => Operator::TypeOf,
        "typeof" => Operator::TypeName,
        _ => Operator::Io(crate::value::IoOp::named(name)?, 0),
    })
}

pub fn check_file<'a>(
    project: &Project<'a>,
    module: usize,
    test: Option<&crate::parser::TestCase<'a>>,
) -> Result<Option<Checked>, Diagnostic> {
    let file = &project.modules[module].file;
    let statements = &file.script.statements;
    let main = file
        .functions
        .iter()
        .enumerate()
        .find(|(_, f)| f.name == "main");
    functions::program(project, |compiler| {
        #[cfg(feature = "compiler")]
        if test.is_none() && project.rust.build.is_some() {
            compiler.outlines = Some(Default::default());
        }
        compiler.script_panic = main.map_or(!file.no_panic, |(_, f)| f.allow_panic);
        if let Some(case) = test {
            if case.doc {
                project.validate_doc_imports(module, &case.imports)?;
                compiler.doc_imports = Some(&case.imports);
            }
            compiler.test_program(module, statements, case)
        } else if let Some((index, main)) = main {
            if !main.parameters.is_empty() || main.is_generic() {
                return Err(Diagnostic::new(
                    "TypeError",
                    main.pos,
                    "main takes no parameters or type parameters",
                ));
            }
            let id = FunctionId::Free(module, index);
            compiler.async_entry = main.is_async;
            compiler.defining = Some(id);
            let mut names = Locals::default();
            let result = compiler.call_function(
                module,
                id,
                None,
                Call {
                    name: main.name,
                    arguments: &[],
                    places: &[],
                    types: &[],
                    pos: main.pos,
                },
                vec![],
                &mut names,
            )?;
            let result = compiler.entry_result(module, result, main.pos)?;
            compiler.finish(result, 0, &names).map(Some)
        } else {
            let mut names = Locals::default();
            let Some(result) = compiler.block(module, statements.iter(), &mut names)? else {
                return Ok(None);
            };
            if let Some(last) = statements.last() {
                compiler.warn_unused_result(module, last, result);
            }
            compiler.finish(result, 0, &names).map(Some)
        }
    })
}

#[cfg(feature = "compiler")]
#[derive(Default)]
pub(crate) struct ReplScope {
    pub moved: BTreeSet<String>,
    pub conditional_moves: BTreeSet<String>,
    pub types: HashMap<String, Ty>,
    pub unchanged: bool,
    pub slot: Option<ReplSlot>,
    pub slots_valid: bool,
    outlines: functions::Outlines,
}

/// Check the retained script so prior moves, loans and declarations
/// still constrain this input. Capture the ownership flags before finish().
#[cfg(feature = "compiler")]
pub(crate) fn check_repl(
    project: &Project<'_>,
    dropped: &[(usize, String)],
    history: ReplHistory<'_>,
    prior: usize,
    observe: bool,
) -> Result<(Option<Checked>, ReplScope), Diagnostic> {
    let file = &project.modules[0].file;
    if let Some(main) = file.functions.iter().find(|f| f.name == "main") {
        return Err(Diagnostic::new(
            "TypeError",
            main.pos,
            "use top-level statements in a REPL",
        ));
    }
    let mut scope = ReplScope::default();
    let program = functions::program(project, |compiler| {
        compiler.script_panic = !file.no_panic;
        let mut names = Locals::default();
        let statements = &file.script.statements;
        // Check the prefix, but only count calls in the emitted cell.
        // With no new statements the previous tail remains the script result.
        let (prefix, current) = statements.split_at(prior);
        let (tail, slots_valid) =
            compiler.repl_prefix(prefix, dropped, history, &mut names, current.is_empty())?;
        if !current.is_empty() && !project.cfg.is_ts() {
            compiler.outlines = Some(Default::default());
        }
        // Compare the actual compiler state, including loans, aliases and
        // move flags. Matching names and types alone cannot prove a read.
        let before = observe.then(|| names.clone());
        let first_step = compiler.steps.len();
        let value = compiler.block(0, current.iter(), &mut names)?.or(tail);
        // A declaration immediately after :drop has an empty final block.
        // Its completion index must still include the surviving bindings.
        scope = ReplScope {
            unchanged: before.as_ref() == Some(&names),
            slot: before.and_then(|before| compiler.repl_slot(before, &names, current)),
            slots_valid,
            outlines: compiler.outlines.take().unwrap_or_default(),
            ..Default::default()
        };
        compiler.repl_bindings(&mut scope, &names, first_step);
        value.map(|id| compiler.finish(id, 0, &names)).transpose()
    })?;
    Ok((program, scope))
}

/// The retained script has already passed check_repl. Build a callable for
/// just the new statements, with the live worker values as parameters.
#[cfg(feature = "compiler")]
pub(crate) fn repl_body<'p, 'a>(
    project: &'p Project<'a>,
    prior: usize,
    inputs: &[(&str, &Ty)],
    scope: &ReplScope,
) -> Result<Option<(Checked, Vec<String>, Option<Ty>)>, Diagnostic> {
    repl_range(
        project,
        prior..project.modules[0].file.script.statements.len(),
        inputs,
        scope,
    )
}

#[cfg(feature = "compiler")]
pub(crate) fn repl_range<'p, 'a>(
    project: &'p Project<'a>,
    range: std::ops::Range<usize>,
    inputs: &[(&str, &Ty)],
    scope: &ReplScope,
) -> Result<Option<(Checked, Vec<String>, Option<Ty>)>, Diagnostic> {
    let file = &project.modules[0].file;
    let statements = &file.script.statements[range];
    let Some(last) = statements.last() else {
        return Ok(None);
    };
    let show = last.binding.is_none() && last.destination.is_empty() && last.pattern.is_none();
    let mut outputs = Vec::new();
    let mut tail = None;
    let mut build = |compiler: &mut Compiler<'p, 'a>| {
        compiler.script_panic = !file.no_panic;
        let mut names = Locals::default();
        for &(name, ty) in inputs {
            let id = compiler.parameter(0, ty.clone(), Position::START);
            names.values.insert(name.into(), id);
        }
        let before = names.values.clone();
        let Some(value) = compiler.block(0, statements.iter(), &mut names)? else {
            return Ok(None);
        };
        // A panic has only an analysis placeholder. There is no value to
        // pack into the worker's result tuple on this edge.
        if project.cfg.is_ts() && compiler.panic_exit() {
            return compiler.finish(value, 0, &names).map(Some);
        }
        // Named arguments and ownership tracking also introduce temporary
        // locals. Only explicit top-level bindings and writes escape a cell.
        outputs = names
            .values
            .iter()
            .filter_map(|(name, id)| {
                let visible = before.contains_key(name)
                    || statements
                        .iter()
                        .any(|s| s.binding.is_some_and(|(n, _)| n == name));
                (visible
                    && name != "_"
                    // The Bun worker runs one statement at a time. A later
                    // statement in this cell may still need the moved input.
                    && (project.cfg.is_ts() || !scope.moved.contains(name))
                    && scope.types.contains_key(name)
                    && before.get(name) != Some(id))
                .then(|| name.clone())
            })
            .collect();
        outputs.sort();
        let pos = last.position().unwrap_or(Position::START);
        let mut ids = Vec::new();
        for name in &outputs {
            let id = names.values[name];
            // A mutable call can return its receiver through a borrowed
            // self. This slot goes back to the same owner, never to a new one.
            if before.contains_key(name) && compiler.steps[id].ty.owns_resources() {
                let slot = compiler.push(0, Instruction::Alias(id), pos)?;
                compiler.own_capture(slot);
                ids.push(slot);
            } else {
                ids.push(id);
            }
        }
        tail = show.then(|| compiler.steps[value].ty.clone());
        if show {
            // A bare resource can be previewed in place. Returning it in an owned
            // tuple would turn a read into an implicit ownership transfer.
            let ty = &compiler.steps[value].ty;
            if !project.cfg.is_ts()
                && matches!(last.expression.as_slice(), [(Expr::Name(_), _)])
                && (matches!(ty, Ty::Struct(s) if !s.is_tuple())
                    || project.result_items(ty, pos).is_some())
            {
                ids.push(compiler.push(0, Instruction::Literal(Value::Null), pos)?);
            } else {
                ids.push(value);
            }
        }
        let types = ids
            .iter()
            .map(|&id| compiler.steps[id].ty.clone())
            .collect::<Vec<_>>();
        #[cfg(feature = "ts")]
        if project.cfg.is_ts() && types.iter().any(|t| matches!(t, Ty::Future(_))) {
            // This tuple only transports live slots to the Bun worker. A
            // pending slot stays unobserved, unlike an AirR tuple operand.
            let tuple = crate::value::RecordType::tuple(types);
            let op = Operator::Construct(tuple.clone());
            let result = compiler.step(0, Instruction::Apply(op, ids), Ty::Struct(tuple), pos);
            return compiler.finish(result, 0, &names).map(Some);
        }
        let op = Operator::Construct(crate::value::RecordType::tuple(types));
        let result = compiler.push(0, Instruction::Apply(op, ids), pos)?;
        compiler.finish(result, 0, &names).map(Some)
    };
    // The full check already expanded each stage. Try to share repeated
    // helpers directly, falling back to the ordinary cell check on failure.
    let program = match scope.outlines.rebuild(project, &mut build) {
        Some(cell) => Some(cell),
        None => functions::program(project, build)?,
    };
    Ok(program.map(|program| (program, outputs, tail)))
}

/// Compile an explicitly selected scalar ABI entry with real input slots.
#[cfg(feature = "compiler")]
pub fn native_entry(project: &Project<'_>, name: &str) -> Result<(Vec<Ty>, Checked), Diagnostic> {
    let pos = Position::START;
    let Some((Item::Function(owner, index), _)) = project.direct(0, name) else {
        return Err(Diagnostic::new(
            "NameError",
            pos,
            format!("unknown native entry {name}"),
        ));
    };
    native_body(project, owner, index)
}

#[cfg(any(feature = "compiler", feature = "cpp-codegen"))]
pub(crate) fn native_body(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<(Vec<Ty>, Checked), Diagnostic> {
    let function = &project.modules[owner].file.functions[index];
    if !function.contract.requires.is_empty() {
        return Err(Diagnostic::new(
            "AbiError",
            function.pos,
            "scalar ABI cannot enforce preconditions",
        ));
    }
    if function.is_async {
        return Err(Diagnostic::new(
            "AbiError",
            function.pos,
            "async fn requires an async main entry",
        ));
    }
    let scalar = |annotation: &Option<TypeName>, returns: bool| {
        let ty = project.resolve_type(
            owner,
            annotation.as_ref().ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    function.pos,
                    "native entries need explicit scalar types",
                )
            })?,
            function.pos,
            None,
        )?;
        let ty = if returns && let Some((ok, _)) = project.result_items(&ty, function.pos) {
            ok.clone()
        } else {
            ty
        };
        if matches!(ty, Ty::I64 | Ty::F64 | Ty::Bool) {
            Ok(ty)
        } else {
            Err(Diagnostic::new(
                "TypeError",
                function.pos,
                "native entries accept i64, f64 or bool",
            ))
        }
    };
    if function.is_generic() {
        return Err(Diagnostic::new(
            "TypeError",
            function.pos,
            "native entries need concrete types",
        ));
    }
    if function.return_origins.is_reference() || function.parameters.iter().any(|p| p.reference) {
        return Err(Diagnostic::new(
            "TypeError",
            function.pos,
            "native scalar entries cannot expose AirR reference parameters or results",
        ));
    }
    if let Some(p) = function.parameters.iter().find(|p| p.mutable) {
        return Err(Diagnostic::new(
            "TypeError",
            function.pos,
            format!(
                "native entries pass scalars by value. Parameter {} requires a mutable AirR binding",
                p.name
            ),
        ));
    }
    scalar(&function.returns, true)?;
    let inputs = function
        .parameters
        .iter()
        .map(|p| scalar(&p.ty, false))
        .collect::<Result<Vec<_>, _>>()?;
    let checked = typed_body(project, FunctionId::Free(owner, index), None, &inputs)?;
    Ok((inputs, checked))
}

pub(crate) fn typed_entry(
    project: &Project<'_>,
    name: &str,
    inputs: &[Ty],
) -> Result<Checked, Diagnostic> {
    let Some((Item::Function(owner, index), _)) = project.direct(0, name) else {
        return Err(Diagnostic::new(
            "NameError",
            Position::START,
            format!("unknown native entry {name}"),
        ));
    };
    typed_body(project, FunctionId::Free(owner, index), None, inputs)
}

pub(crate) fn typed_method(
    project: &Project<'_>,
    index: usize,
    slot: usize,
) -> Result<Checked, Diagnostic> {
    let instance = project.instance(index);
    typed_body(
        project,
        instance.methods[slot],
        Some((index, slot)),
        std::slice::from_ref(&instance.receiver),
    )
}

pub(crate) fn typed_body(
    project: &Project<'_>,
    definition: FunctionId,
    method: Option<(usize, usize)>,
    inputs: &[Ty],
) -> Result<Checked, Diagnostic> {
    let (_, function) = project.function(definition);
    // The synthetic caller of an exported definition has no independent
    // source. Attribute its conversions to the definition's own module.
    let caller_module = 0;
    #[cfg(feature = "cpp-codegen")]
    let caller_module = if project.cfg.cpp_debug { project.function(definition).0 } else { caller_module };
    let checked = functions::program(project, |compiler| {
        compiler.script_panic = function.allow_panic;
        if function.is_async {
            compiler.defining = Some(definition);
            compiler.async_entry = true;
        }
        let ids: Vec<_> = inputs
            .iter()
            .map(|ty| compiler.parameter(caller_module, ty.clone(), function.pos))
            .collect();
        #[cfg(feature = "cpp-codegen")]
        if project.cfg.cpp_debug {
            for (p, &id) in function.parameters.iter().zip(&ids) {
                compiler.steps[id].binding_name = Some(p.name.into());
            }
        }
        let (mut caller, places) = compiler.caller_places(function, &ids);
        let labels: Vec<_> = function
            .parameters
            .iter()
            .map(|p| Argument {
                label: None,
                access: if p.mutable {
                    crate::parser::Access::Mut
                } else {
                    crate::parser::Access::Read
                },
            })
            .collect();
        let call = Call {
            places: &places,
            name: function.name,
            arguments: &labels,
            types: &[],
            pos: function.pos,
        };
        compiler.checking_body = Some(definition);
        let result = match definition {
            FunctionId::Free(m, i) => compiler.call(caller_module, Some(Target::Item(Item::Function(m, i))), call, ids, &mut caller)?,
            _ => compiler.call_function(caller_module, definition, method, call, ids, &mut caller)?,
        };
        compiler.finish(result, 0, &caller).map(Some)
    })?;
    Ok(checked.expect("a typed body always produces a program"))
}

struct Compiler<'p, 'a> {
    #[cfg(feature = "compiler")]
    tracing_tensor: bool,
    #[cfg(feature = "compiler")]
    tile: Option<tile::Entry>,
    #[cfg(feature = "compiler")]
    simt: simt::Context,
    const_eval: bool,
    const_progress: constants::Progress,
    unrolled: usize,
    inline_site: Option<Rc<InlineSite>>,
    native_calls: Vec<NativeCall>,
    outlines: Option<functions::Outlines>,
    async_entry: bool,
    script_panic: bool,
    functions: functions::Functions,
    defining: Option<FunctionId>,
    checking_body: Option<FunctionId>,
    // Only the generated missing-sample branch is outside the candidate's effects.
    plan_messages: Vec<usize>,
    workers: Vec<Checked>,
    thread_depth: usize,
    scopes: Vec<scoped::Region>,
    project: &'p Project<'a>,
    sites: Vec<((usize, usize, usize), SourceSite)>,
    steps: Vec<Step>,
    // SSA values constrained to the same as-yet unknown vector element type.
    empty_groups: Vec<Vec<usize>>,
    blocks: Vec<Block>,
    current: usize,
    returned_references: HashMap<usize, LocalReference>,
    future_returns: references::FutureReturns,
    test_body: bool,
    want_place: bool,
    storage_borrows: Vec<references::StorageBorrow>,
    static_borrows: Vec<(usize, usize, Position)>,
    cursors: cursors::Cursors,
    split_places: HashMap<usize, [LocalReference; 2]>,
    split_bounds: Vec<(usize, usize, usize)>,
    ownership: ownership::Ownership,
    map_borrows: hash::MapBorrows,
    markers: markers::Markers,
    reference_functions: std::collections::HashSet<&'a str>,
    calls: Vec<ActiveCall>,
    catches: Vec<result::CatchScope>,
    success_tests: HashMap<usize, (usize, bool)>,
    decisions: HashMap<usize, (usize, usize)>,
    conjunctions: HashMap<usize, (usize, usize)>,
    vector_lengths: HashMap<usize, (usize, contracts::LengthChange)>,
    vector_field_lengths: HashMap<usize, HashMap<String, usize>>,
    safe_options: std::collections::HashSet<usize>,
    checked_unwraps: Vec<usize>,
    loops: Vec<flow::Loop>,
    ranges: Vec<ranges::Bound>,
    type_arguments: HashMap<String, Ty>,
    inferred: Vec<Option<Ty>>,
    // Steps with unresolved types. A constraint can resolve only part of a
    // composite type, so keep its step here until the last variable is bound.
    pending_types: Vec<usize>,
    // Empty vectors and generic locals may acquire a type after declaration.
    #[cfg(feature = "analysis")]
    pending_hints: Vec<(Position, usize)>,
    declared_effects: Option<BTreeSet<String>>,
    doc_imports: Option<&'p [crate::parser::Import<'a>]>,
}

impl<'p, 'a> Compiler<'p, 'a> {
    fn on_device(&self) -> bool {
        #[cfg(feature = "compiler")]
        return self.simt.device();
        #[cfg(not(feature = "compiler"))]
        false
    }

    fn new(project: &'p Project<'a>) -> Self {
        Self {
            #[cfg(feature = "compiler")]
            tracing_tensor: false,
            #[cfg(feature = "compiler")]
            tile: None,
            #[cfg(feature = "compiler")]
            simt: simt::Context::Host,
            const_eval: false,
            const_progress: Default::default(),
            unrolled: 0,
            inline_site: None,
            native_calls: Vec::new(),
            outlines: None,
            async_entry: false,
            script_panic: false,
            functions: Default::default(),
            defining: None,
            checking_body: None,
            plan_messages: Vec::new(),
            workers: vec![],
            thread_depth: 0,
            scopes: vec![],
            project,
            sites: Vec::new(),
            steps: vec![],
            empty_groups: vec![],
            blocks: vec![Block::default()],
            current: 0,
            returned_references: HashMap::new(),
            future_returns: Default::default(),
            test_body: false,
            want_place: false,
            storage_borrows: vec![],
            static_borrows: vec![],
            cursors: Default::default(),
            split_places: Default::default(),
            split_bounds: vec![],
            ownership: Default::default(),
            map_borrows: Default::default(),
            markers: Default::default(),
            reference_functions: project
                .modules
                .iter()
                .flat_map(|m| {
                    m.file
                        .functions
                        .iter()
                        .chain(
                            m.file
                                .traits
                                .iter()
                                .flat_map(|t| t.methods.iter().map(|m| &m.function)),
                        )
                        .chain(m.file.implementations.iter().flat_map(|i| &i.methods))
                })
                .filter(|f| f.parameters.iter().any(|p| p.reference))
                .map(|f| f.name)
                .collect(),
            calls: vec![],
            catches: vec![],
            success_tests: HashMap::new(),
            decisions: HashMap::new(),
            conjunctions: HashMap::new(),
            vector_lengths: HashMap::new(),
            vector_field_lengths: HashMap::new(),
            safe_options: Default::default(),
            checked_unwraps: vec![],
            loops: vec![],
            ranges: vec![],
            type_arguments: HashMap::new(),
            inferred: vec![],
            pending_types: vec![],
            #[cfg(feature = "analysis")]
            pending_hints: vec![],
            declared_effects: None,
            doc_imports: None,
        }
    }

    fn test_program(
        &mut self,
        module: usize,
        statements: &[Statement<'a>],
        case: &crate::parser::TestCase<'a>,
    ) -> Result<Option<Checked>, Diagnostic> {
        let mut names = Locals::default();
        let setup = statements
            .iter()
            .filter(|s| !case.doc && (s.binding.is_some() || s.pattern.is_some()));
        self.block_with_tail(module, setup, &mut names, false)?;
        let setup_steps = self.steps.len();
        self.async_entry = case.is_async;
        self.test_body = true;
        let body = case.body.as_deref().map_err(Clone::clone)?;
        let mut bindings = bindings::Bindings::new(self.project, module, &[]);
        if !case.doc {
            bindings.statements(statements)?;
        }
        bindings.test_body(body)?;
        let pos = case.pos;
        let expected = case
            .returns
            .as_ref()
            .map(|ty| self.project.resolve_type(module, ty, pos, None))
            .transpose()?;
        // A test can read the script's bindings, but return and ? belong to
        // the test itself. Setup errors cannot satisfy #[should_error].
        self.calls.push(ActiveCall {
            test_entry: Some(if expected.is_some() {
                TestEntry::Annotated
            } else {
                TestEntry::Inferred
            }),
            doc_scope: case.doc,
            catch_index: expected.as_ref().is_some_and(|ty| self.returns_index_error(ty, pos)),
            can_raise: expected
                .as_ref()
                .is_some_and(|ty| self.is_std_result(ty, pos)),
            first_step: setup_steps,
            first_bound: self.ranges.len(),
            owner_depth: self.owner_depth(),
            ..Default::default()
        });
        self.enter_owner_scope();
        let tail = self.block(module, body.iter(), &mut names)?;
        let tail = self.join_returns(module, tail, &mut names, &[], pos)?;
        let tail = if self.blocks[self.current].end.is_some()
            && !self.calls.last().unwrap().result_exits.is_empty()
        {
            Some(self.normal_after_exit(module, expected.as_ref(), pos))
        } else {
            tail
        };
        let result =
            self.join_result_exits(module, tail, &mut names, &[], expected.as_ref(), pos)?;
        self.calls.pop();
        let result = match result {
            Some(id) => id,
            None => self.push(module, Instruction::Literal(Value::Null), pos)?,
        };
        if !self.panic_exit() {
            self.require_type(expected, result, pos, "test return")?;
            self.leave_owner_scope(module, Some(result), &[], &names, pos)?;
        }
        self.pop_owner_scope();
        let result = self.entry_result(module, result, pos)?;
        self.finish(result, setup_steps, &names).map(Some)
    }

    fn finish(
        &mut self,
        result: usize,
        _setup_steps: usize,
        names: &Locals,
    ) -> Result<Checked, Diagnostic> {
        if let Some(step) = self.steps.iter().find(|s| s.empty_group.is_some()) {
            return Err(step.unknown_element());
        }
        if self.steps.iter().any(|s| s.ty.has_inference()) {
            self.infer_entry_results()?;
        }
        if let Some(step) = self.steps.iter().find(|s| s.ty.has_inference()) {
            return Err(Diagnostic::new(
                "TypeError",
                step.pos,
                format!(
                    "cannot infer type arguments for {:?}. Add a type annotation",
                    step.ty
                ),
            )
            .in_file(&step.source));
        }
        #[cfg(feature = "analysis")]
        if let Some(hints) = &self.project.hints {
            let mut hints = hints.borrow_mut();
            for (pos, id) in self.pending_hints.drain(..) {
                hints.binding(pos, true, &self.steps[id].ty);
            }
        }
        self.blocks[self.current]
            .end
            .get_or_insert(Terminator::Return);
        self.note_map_use(0, result, names, self.steps[result].pos);
        self.verify_markers()?;
        self.verify_storage_borrows()?;
        self.verify_ownership()?;
        self.verify_unwraps()?;
        self.verify_map_borrows()?;
        // Generic constructors may acquire their error or payload type from the
        // caller. Compare repeated sites only after those constraints are solved.
        let mut sites = SourceSites::new();
        for (key, site) in std::mem::take(&mut self.sites) {
            sites
                .entry(key)
                .and_modify(|candidate| {
                    if candidate
                        .as_ref()
                        .is_some_and(|old| !old.compatible(&self.steps, &site, &self.steps))
                    {
                        *candidate = None;
                    }
                })
                .or_insert(Some(site));
        }
        let mut program = Checked {
            #[cfg(feature = "cpp-codegen")]
            frame_definition: self.defining.or(self.checking_body),
            native_calls: std::mem::take(&mut self.native_calls),
            is_async: self.async_entry,
            sites,
            functions: vec![],
            workers: std::mem::take(&mut self.workers),
            steps: std::mem::take(&mut self.steps),
            blocks: std::mem::take(&mut self.blocks),
            outputs: vec![result],
            setup_steps: _setup_steps,
        };
        if program.steps.iter().any(|s| s.allocation_bound) {
            // Writebacks are observable at a declaration boundary, even if
            // no caller in this module reads the final vector version.
            let declaration = self.checking_body.map(|id| self.project.function(id).1);
            if let Some(function) = declaration {
                for param in function.parameters.iter().filter(|p| p.mutable) {
                    if let Some(place) = names.location(param.name) {
                        program.outputs.extend(
                            place.paths.iter().filter_map(|path| names.values.get(&path.root)),
                        );
                    }
                }
            }
            crate::storage::check_borrowed_storage(self.project, &program, declaration.map(|f| f.name))?;
            program.outputs.truncate(1);
        }
        Ok(program)
    }

    fn block<'s>(
        &mut self,
        module: usize,
        statements: impl Iterator<Item = &'s Statement<'a>>,
        names: &mut Locals,
    ) -> Result<Option<usize>, Diagnostic>
    where
        'a: 's,
    {
        self.block_with_tail(module, statements, names, true)
    }

    fn block_with_tail<'s>(
        &mut self,
        module: usize,
        statements: impl Iterator<Item = &'s Statement<'a>>,
        names: &mut Locals,
        keep_last: bool,
    ) -> Result<Option<usize>, Diagnostic>
    where
        'a: 's,
    {
        let mut last = None;
        let mut statements = statements.peekable();
        while let Some(statement) = statements.next() {
            if self.blocks[self.current].end.is_some() {
                break;
            }
            let keep = keep_last && statements.peek().is_none();
            last = Some(
                self.statement(module, statement, names, false, keep)
                    .map_err(|error| error.in_file(&self.project.modules[module].source))?,
            );
        }
        Ok(last)
    }

    fn push(
        &mut self,
        module: usize,
        mut instruction: Instruction,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if let Some(value) = self.hash_lookup(module, &instruction, pos)? {
            return Ok(value);
        }
        if let Instruction::Apply(op @ (Operator::Eq | Operator::Ne | Operator::AssertEq | Operator::AssertNe), args) = &instruction
            && let Some(value) = self.custom_equality(module, op, args, pos)?
        {
            return Ok(value);
        }
        if let Instruction::Apply(Operator::Length, ids) = &instruction
            && let [id] = ids.as_slice()
            && let Some((_, n)) = self.steps[*id].ty.array_parts()
        {
            instruction = Instruction::Literal(Value::I64(n as i64));
        }
        if let Instruction::Apply(op, args) = &mut instruction
            && let [a, b] = args.as_slice()
            && let Some(i) = op.usize_length_operand(&self.steps[*a].ty, &self.steps[*b].ty)
            && let Instruction::Apply(Operator::Length, ids) = &self.steps[args[i]].instruction
            && matches!(self.steps[ids[0]].ty, Ty::Vector(_))
        {
            args[i] = self.push(
                module,
                Instruction::Apply(Operator::ScalarCast(Ty::Usize), vec![args[i]]),
                pos,
            )?;
        }
        if let Instruction::Apply(op, args) = &mut instruction
            && let Some(nat) = crate::value::NatOp::arithmetic(op)
            && args.iter().any(|&id| self.steps[id].ty == Ty::Nat)
        {
            // A proof about signed subtraction cannot authorize Nat's
            // saturating subtraction inside a bounded constructor.
            if *op == Operator::Sub && self.verified_operator(module, pos, op) {
                return Err(Diagnostic::new("VerificationError", pos,
                    "use i64 operands for subtraction in verified code"));
            }
            *op = Operator::Nat(nat);
        }
        if let Instruction::Apply(op, args) = &mut instruction
            && let Some(big) = BigOp::arithmetic(op)
            && args.iter().any(|&v| self.steps[v].ty == Ty::BigInt)
        {
            for value in args {
                if self.steps[*value].ty == Ty::I64 {
                    *value = self.push(
                        module,
                        Instruction::Apply(Operator::Big(BigOp::FromInt), vec![*value]),
                        pos,
                    )?;
                }
            }
            *op = Operator::Big(big);
        }
        if let Instruction::Apply(
            Operator::BoxNew(scope)
            | Operator::BoxTake(_, scope)
            | Operator::Io(
                crate::value::IoOp::Open
                | crate::value::IoOp::Create
                | crate::value::IoOp::TryClone,
                scope,
            ),
            _,
        ) = &mut instruction
        {
            *scope = self.owner_scope();
            self.note_owners();
        }
        if let Instruction::Apply(
            Operator::BoxNew(_)
            | Operator::BoxTake(..)
            | Operator::Construct(_)
            | Operator::Variant(..)
            | Operator::Closure(_)
            | Operator::Io(crate::value::IoOp::Close, _),
            args,
        ) = &instruction
        {
            for &id in args {
                self.require_owner(id, pos, module);
            }
        }
        let (ty, group) = match &instruction {
            Instruction::BlockArgument(_) => unreachable!("block parameter has an explicit type"),
            Instruction::Alias(input) => (
                self.steps[*input].ty.clone(),
                self.steps[*input].empty_group,
            ),
            Instruction::Literal(v) => (v.ty(), None),
            Instruction::Apply(op, args) => self.application_type(op, args, pos)?,
            #[cfg(feature = "ts")]
            Instruction::TsCall(..) => unreachable!("a TypeScript call has a declared return type"),
            Instruction::RustCall(function, ids) => {
                let signature = function.signature.as_ref().expect("checked Rust signature");
                let output = signature.output.airr(self.project, pos)?;
                let ty = if signature.is_async {
                    use std::hash::{DefaultHasher, Hash, Hasher};
                    let mut hash = DefaultHasher::new();
                    function.path.hash(&mut hash);
                    for &id in ids {
                        self.steps[id].ty.hash(&mut hash);
                    }
                    Ty::future(
                        format!("airr_future_{:016x}", hash.finish()),
                        output,
                        Default::default(),
                        false,
                    )
                } else if signature.has_writebacks() {
                    let mut fields = vec![output];
                    for ((_, ty), &arg) in signature.inputs.iter().zip(ids) {
                        if ty.writable() {
                            fields.push(self.steps[arg].ty.clone());
                        }
                    }
                    Ty::Struct(crate::value::RecordType::tuple(fields))
                } else {
                    output
                };
                (ty, None)
            }
        };
        let id = self.step(module, instruction, ty, pos);
        self.add_to_empty_group(id, group);
        if matches!(
            self.steps[id].instruction,
            Instruction::Apply(Operator::Construct(_), _)
        ) {
            self.check_record_invariant(module, id, pos)?;
        }
        if let Instruction::Apply(Operator::Field(field), args) = &self.steps[id].instruction
            && let Some(frame) = self.calls.last_mut()
            && let Some(paths) = frame.receivers.get(&args[0])
        {
            let fields: crate::modules::ReceiverBounds = paths
                .iter()
                .filter_map(|(path, bounds)| {
                    let (head, tail) = path.split_first()?;
                    (head == field).then(|| (tail.to_vec(), bounds.clone()))
                })
                .collect();
            if !fields.is_empty() {
                frame.receivers.insert(id, fields);
            }
        }
        Ok(id)
    }

    fn step(&mut self, module: usize, instruction: Instruction, ty: Ty, pos: Position) -> usize {
        let id = self.steps.len();
        let refinement = match &instruction {
            Instruction::Apply(Operator::Div | Operator::Rem, args)
                if ty == Ty::I64 && self.excludes_zero(args[1]) => Some(RefinementFact::NonzeroDivisor),
            Instruction::Apply(Operator::Index, args)
                if self.refined_head(args) => Some(RefinementFact::NonEmptyHead),
            Instruction::Apply(Operator::Index | Operator::Slice, _)
                if self.contract_proves(module, &instruction, pos) =>
            {
                Some(RefinementFact::VerifiedIndex)
            }
            _ => None,
        };
        let proven_safe = refinement == Some(RefinementFact::NonEmptyHead)
            || self.proven_in_range(&instruction, &ty)
            // Keep the CPU's checked loads for solver-proved subscripts.
            || refinement != Some(RefinementFact::VerifiedIndex)
                && self.contract_proves(module, &instruction, pos);
        let borrowed_slice = match &instruction {
            Instruction::Apply(Operator::Slice, _) => matches!(ty, Ty::Vector(_)),
            Instruction::Apply(Operator::Print, args) => self.steps[args[0]].borrowed_slice,
            Instruction::RustCall(f, _) => f.signature.as_ref().is_ok_and(|s| {
                matches!(s.output, crate::rust_crates::RustType::SliceSnapshot(_))
            }),
            Instruction::Alias(input) => self.steps[*input].borrowed_slice,
            _ => false,
        };
        let receiver_view = match &instruction {
            Instruction::RustCall(f, _) => f.borrows_receiver(),
            Instruction::Alias(input) => self.steps[*input].receiver_view,
            Instruction::Apply(
                Operator::Unwrap | Operator::Payload(..) | Operator::Print,
                args,
            ) => self.steps[args[0]].receiver_view,
            _ => false,
        };
        self.steps.push(Step {
            #[cfg(any(feature = "ts", feature = "cpp-codegen"))]
            binding_name: None,
            borrowed_slice,
            receiver_view,
            caller: self.inline_site.clone(),
            static_text: false,
            analysis_only: false,
            allocation_bound: false,
            block: self.current,
            empty_group: None,
            proven_safe,
            refinement,
            overflow_guard: None,
            instruction,
            ty,
            pos,
            source: self.project.modules[module].source.clone(),
            artifact_source: self.project.modules[module].artifact_source.clone(),
        });
        if self.steps[id].needs_inference() {
            self.pending_types.push(id);
        }
        id
    }

    fn planned_body(&self) -> bool {
        self.calls
            .last()
            .and_then(|frame| frame.function)
            .is_some_and(|id| {
                let (owner, f) = self.project.function(id);
                self.project.cfg.planned(owner, f)
            })
    }

    fn panic_allowed(&self) -> bool {
        self.project.cfg.skip_panic_check
            || self
                .calls
                .iter()
                .rev()
                .find_map(|frame| frame.function)
                .map_or(self.script_panic, |id| {
                    self.project.function(id).1.allow_panic
                })
    }

    fn panic_exit(&self) -> bool {
        matches!(self.blocks[self.current].end, Some(Terminator::Panic(_)))
    }

    fn diverging_value(&mut self, module: usize, ty: Option<Ty>, pos: Position) -> usize {
        // The value records the call's type for signature checking. There is
        // no result to materialize on the panic edge.
        self.analysis_value(module, ty.unwrap_or(Ty::Null), pos)
    }

    fn analysis_value(&mut self, module: usize, ty: Ty, pos: Position) -> usize {
        let value = self.step(module, Instruction::Literal(Value::Null), ty, pos);
        self.steps[value].analysis_only = true;
        value
    }

    fn original_id(&self, mut id: usize) -> usize {
        while let Instruction::Alias(source) = self.steps[id].instruction {
            id = source;
        }
        id
    }

    fn source_site(&mut self, module: usize, pos: Position, value: usize, target: Option<Target>) {
        #[cfg(feature = "analysis")]
        if module == 0 && let Some(hints) = &self.project.hints
            && self.steps[value].empty_group.is_none()
        {
            hints.borrow_mut().observe(pos, &self.steps[value].ty);
        }
        if (!self.project.cfg.single_file || self.project.record_native_calls)
            && (self.project.modules[module].owned || self.project.record_dependency_sites)
        {
            let borrowed = self.returned_references.contains_key(&value);
            self.sites.push(((module, pos.line, pos.column), SourceSite { value, target, borrowed }));
        }
    }

    fn original(&self, id: usize) -> &Step {
        &self.steps[self.original_id(id)]
    }

    fn expression(
        &mut self,
        module: usize,
        expression: &[(Expr<'a>, Position)],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        self.value_expression(module, expression, names, false, false)
    }

    fn value_expression(
        &mut self,
        module: usize,
        expression: &[(Expr<'a>, Position)],
        names: &mut Locals,
        take: bool,
        natural: bool,
    ) -> Result<usize, Diagnostic> {
        if let Some(id) = self.indexed_sum(module, expression, names)? {
            return Ok(id);
        }
        let mut stack = Vec::<usize>::new();
        let mut callees = Vec::new();
        let mut arguments_seen = Vec::new();
        let mut subscript_bases = Vec::new();
        let mut columns = Vec::<(usize, Ty)>::new();
        let mut missing = std::collections::HashSet::new();
        let mut consumed = 0;
        for (offset, (expr, pos)) in expression.iter().enumerate() {
            if offset < consumed {
                continue;
            }
            while columns.last().is_some_and(|(end, _)| offset >= *end) {
                columns.pop();
            }
            if self.blocks[self.current].end.is_some() {
                return Ok(*stack.last().expect("control transfer has a value"));
            }
            let pos = *pos;
            let read_place = !self.scopes.is_empty()
                && !matches!(
                    expression.get(offset + 1),
                    Some((Expr::Field(_) | Expr::IndexBase(_), _))
                );
            if (matches!(expr, Expr::Closure(f) if f.writable_captures > 0)
                || matches!(expr, Expr::Name(n) if names.borrowing_closures.contains_key(n)))
                && Self::is_callback_argument(&expression[offset..])
            {
                let callback = match expr {
                    Expr::Closure(f) => self.borrowing_closure(module, f, names, pos)?,
                    Expr::Name(n) => names.borrowing_closures[n].clone(),
                    _ => unreachable!(),
                };
                stack.push(callback.value);
                continue;
            }
            let (op, count) = match expr {
                Expr::Implies(_) | Expr::Iff | Expr::Exists { .. } => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "expected a contract expression",
                    ));
                }
                Expr::Const { body, assertion } => {
                    let purpose = if *assertion {
                        constants::Purpose::Assert
                    } else {
                        constants::Purpose::Value
                    };
                    let value = self.nested_const(module, body, purpose, pos, names)?;
                    let id = self.push_constant(module, value, pos)?;
                    self.source_site(module, pos, id, None);
                    stack.push(id);
                    continue;
                }
                Expr::ConstFor {
                    element,
                    bounds,
                    body,
                } => {
                    let result = self.unroll(module, element, bounds, body, names, pos)?;
                    stack.push(result);
                    continue;
                }
                Expr::ConstSelect {
                    selector,
                    arms,
                    discard,
                } => {
                    let value = self.nested_const(
                        module,
                        std::slice::from_ref(selector),
                        constants::Purpose::Select(arms),
                        pos,
                        names,
                    )?;
                    let body = constants::selected(&value, arms, pos)?;
                    let result = self.selected_block(
                        module,
                        body,
                        names,
                        pos,
                        *discard,
                        take && offset + 1 == expression.len(),
                    )?;
                    stack.push(result);
                    continue;
                }
                Expr::ColumnStart { len, expected } => {
                    let end = offset + len;
                    let ty = self.column_type(
                        module,
                        expected.as_ref(),
                        &expression[end..],
                        callees.last(),
                        &stack,
                        pos,
                    )?;
                    columns.push((end, ty));
                    continue;
                }
                Expr::Column(name) => {
                    let (_, ty) = columns
                        .last()
                        .ok_or_else(|| columns::missing_context(pos))?;
                    let value = self.push(
                        module,
                        Instruction::Literal(Value::String((*name).into())),
                        pos,
                    )?;
                    stack.push(self.column_operand(
                        module,
                        ty,
                        "col",
                        (value, None),
                        names,
                        pos,
                    )?);
                    continue;
                }
                Expr::ColumnLiteral(len) => {
                    let (_, ty) = columns
                        .last()
                        .ok_or_else(|| columns::missing_context(pos))?;
                    let value = stack.pop().expect("column literal");
                    let place =
                        self.expression_place(&expression[offset - len..offset], value, names);
                    let input = (value, place.and_then(|p| names.borrow_input(p)));
                    stack.push(self.column_operand(module, ty, "lit", input, names, pos)?);
                    continue;
                }
                Expr::ColumnBinary(operator) => {
                    let (_, ty) = columns
                        .last()
                        .ok_or_else(|| columns::missing_context(pos))?;
                    let rhs = stack.pop().expect("column right operand");
                    let lhs = stack.pop().expect("column left operand");
                    stack.push(self.column_binary(module, ty, operator, (lhs, rhs), names, pos)?);
                    continue;
                }
                Expr::Await => {
                    // A script can wait at the point of use. An explicit
                    // function, closure or test still needs its own permission.
                    let allowed = self.calls.last().is_none_or(|frame| {
                        frame.test_entry.is_some() && self.async_entry
                            || frame
                                .function
                                .is_some_and(|id| self.project.function(id).1.is_async)
                    });
                    if !allowed || self.thread_depth != 0 {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            "await requires an async fn",
                        ));
                    }
                    let input = stack.pop().expect("await operand");
                    let Ty::Future(future) = &self.steps[input].ty else {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("await expects a Future, got {:?}", self.steps[input].ty),
                        ));
                    };
                    let signature = future.0.clone();
                    if signature.declared_panic && !self.panic_allowed() {
                        return Err(Diagnostic::new(
                            "EffectError",
                            pos,
                            format!(
                                "no_panic code cannot await #[panic] function {}",
                                signature.producer
                            ),
                        ));
                    }
                    self.check_call_effects("await", Some(&signature.errors), pos)?;
                    self.note_map_use(module, input, names, pos);
                    let value = self.push(
                        module,
                        Instruction::Apply(Operator::Await, vec![input]),
                        pos,
                    )?;
                    self.await_reference(module, input, value, names, pos)?;
                    self.source_site(module, pos, value, None);
                    stack.push(value);
                    continue;
                }
                #[cfg(feature = "ts")]
                Expr::TsCall {
                    target,
                    inputs,
                    output,
                } => {
                    if !self.project.cfg.is_ts() {
                        return Err(Diagnostic::new(
                            "BackendError",
                            pos,
                            "TypeScript calls require the TypeScript backend",
                        ));
                    }
                    if matches!(target, crate::ts::Target::Inline { .. }) && !self.panic_allowed() {
                        return Err(Diagnostic::new(
                            "EffectError",
                            pos,
                            "unsafe ts requires #[panic]",
                        ));
                    }
                    let mut args = Vec::new();
                    let mut callbacks = std::collections::BTreeMap::new();
                    for &name in inputs {
                        let input =
                            self.local_value(module, name, names, pos)?.ok_or_else(|| {
                                Diagnostic::new(
                                    "NameError",
                                    pos,
                                    format!("unknown TypeScript input {name}"),
                                )
                            })?;
                        let ty = &self.steps[input].ty;
                        let hint = target.callback_input(args.len());
                        if hint.is_some() && !matches!(ty, Ty::Closure(_)) {
                            return Err(Diagnostic::new(
                                "TypeError",
                                pos,
                                "expected a function or closure for a TypeScript callback",
                            ));
                        }
                        if let Ty::Closure(c) = ty
                            && !matches!(c.0.code, crate::value::Code::TsCallback(..))
                        {
                            let hint = hint
                                .map(|t| {
                                    self.project.bound_type(
                                        module,
                                        t,
                                        &self.type_arguments,
                                        self.imports(),
                                        pos,
                                    )
                                })
                                .transpose()?;
                            let closure = c.clone();
                            let project = self.project;
                            let at_definition =
                                |e| crate::ts::callback::at_definition(project, &closure, pos, e);
                            let dynamic = matches!(target, crate::ts::Target::Js { callback: Some(_), .. });
                            let body = self
                                .ts_callback(ty.clone(), hint.as_ref(), pos, dynamic)
                                .map_err(at_definition)?;
                            if hint.is_some() && body.once {
                                return Err(at_definition(Diagnostic::new(
                                    "TypeError",
                                    pos,
                                    "Fn requires a repeatable callback, but this closure consumes a capture",
                                )));
                            }
                            if target.requires_pure_callback() && !functions::pure_callback(&body.program) {
                                return Err(at_definition(Diagnostic::new(
                                    "EffectError", pos, "this binding requires a pure AirR callback",
                                )));
                            }
                            if body.once {
                                if names.aliases.contains_key(name) || self.borrowed_parameter(name)
                                {
                                    return Err(Diagnostic::new(
                                        "BorrowError",
                                        pos,
                                        "cannot transfer a borrowed once callback to TypeScript",
                                    ));
                                }
                                self.move_binding(module, name, input, names, pos)?;
                            }
                            callbacks.insert(args.len(), body);
                        } else {
                            if hint.is_some() && target.requires_pure_callback() {
                                return Err(crate::ts::callback::at_caller(
                                    self.project, self.inline_site.as_deref(),
                                    Diagnostic::new("EffectError", pos, "this binding requires a pure AirR callback"),
                                ));
                            }
                            target.check_value(self.project, ty, pos, self.inline_site.as_deref())?;
                        }
                        if let Some(place) = names.location(name) {
                            self.scope_access(&place, false, names, pos)?;
                        }
                        args.push(input);
                    }
                    let ty = self.project.bound_type(
                        module,
                        output,
                        &self.type_arguments,
                        self.imports(),
                        pos,
                    )?;
                    target.check_value(self.project, &ty, pos, self.inline_site.as_deref())?;
                    let call = crate::ts::Call {
                        target: target.clone(),
                        names: inputs.iter().map(|n| n.to_string()).collect(),
                        callbacks,
                    };
                    let value =
                        self.step(module, Instruction::TsCall(Rc::new(call), args), ty, pos);
                    self.source_site(module, pos, value, None);
                    stack.push(value);
                    continue;
                }
                #[cfg(feature = "compiler")]
                Expr::RustBlock {
                    body,
                    start,
                    inputs,
                    output,
                } if !self.project.cfg.single_file => {
                    let id = self.rust_block(
                        module,
                        body,
                        *start,
                        inputs.as_deref(),
                        output.as_ref(),
                        names,
                        pos,
                    )?;
                    stack.push(id);
                    continue;
                }
                Expr::RustBlock { .. } => {
                    return Err(Diagnostic::new("BackendError", pos, "inline Rust requires the native compiler"));
                }
                Expr::Return => {
                    let value = stack.pop().expect("parsed return value");
                    if !self.want_place {
                        self.require_owned_slice(module, value, pos)?;
                    }
                    let place = self.expression_place(&expression[..offset], value, names);
                    self.early_return(module, value, place, names, pos)?;
                    return Ok(value);
                }
                Expr::RequireExit => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "let else branch must exit",
                    ));
                }
                Expr::Raise => {
                    let error = stack.pop().expect("raise operand");
                    let value = self.raise_result(module, error, names, pos)?;
                    self.source_site(module, pos, value, None);
                    stack.push(value);
                    continue;
                }
                Expr::Panic => {
                    // Only the generated sample lookup may stop on a missing row.
                    let generated = self.planned_body();
                    if !self.panic_allowed() && !generated {
                        return Err(Diagnostic::new(
                            "EffectError",
                            pos,
                            "panic! is forbidden in no_panic code",
                        ));
                    }
                    let message = stack.pop().expect("parsed panic message");
                    if generated {
                        self.plan_messages.push(message);
                    }
                    self.blocks[self.current].end = Some(Terminator::Panic(message));
                    return Ok(self.diverging_value(module, None, pos));
                }
                Expr::Try {
                    body,
                    error_type,
                    arms,
                } => {
                    let result = self.catch_result(
                        module,
                        body,
                        error_type.as_ref(),
                        arms,
                        names,
                        pos,
                        take && offset + 1 == expression.len(),
                    )?;
                    self.source_site(module, pos, result, None);
                    stack.push(result);
                    continue;
                }
                Expr::Propagate => {
                    let value = stack.pop().expect("postfix operand");
                    let id = self.propagate_result(module, value, names, pos)?;
                    self.source_site(module, pos, id, None);
                    stack.push(id);
                    continue;
                }
                Expr::Move(name) => {
                    stack.push(self.move_owner(module, name, names, pos)?);
                    continue;
                }
                Expr::QuerySource(len) => {
                    let source = stack.pop().expect("query source");
                    let input = self
                        .expression_place(&expression[offset - len..offset], source, names)
                        .and_then(|p| names.borrow_input(p));
                    stack.push(self.query_source(module, source, input, names, pos)?);
                    continue;
                }
                Expr::QueryWrite(method) => {
                    let source = *stack.last().expect("query receiver");
                    let input = arguments_seen.last().and_then(Option::as_ref);
                    self.check_query_write(module, source, input, method, pos)?;
                    continue;
                }
                Expr::IndexBase(len) => {
                    let mut vector = *stack.last().expect("parsed vector");
                    let mut place =
                        self.expression_place(&expression[offset - len..offset], vector, names);
                    if self.project.is_refined_vector(&self.steps[vector].ty) {
                        // Keep the payload in the borrow path so writes via an
                        // element reference also recheck the enclosing value.
                        vector = self.push(
                            module,
                            Instruction::Apply(Operator::Field("value".into()), vec![vector]),
                            pos,
                        )?;
                        *stack.last_mut().unwrap() = vector;
                        if let Some(place) = &mut place {
                            for path in &mut place.paths {
                                path.path
                                    .push(references::Projection::Field("value".into()));
                            }
                        }
                    }
                    let mut witnesses = Vec::new();
                    if let Some(place) = &place {
                        for path in &place.paths {
                            witnesses.push(if place.paths.len() == 1 {
                                vector
                            } else {
                                self.storage_witness(
                                    module,
                                    names.values[&path.root],
                                    &path.path,
                                    pos,
                                )?
                            });
                        }
                    }
                    subscript_bases.push((place, witnesses));
                    continue;
                }
                Expr::ArgumentValue(len) => {
                    let id = *stack.last().expect("parsed argument value");
                    let place = self.expression_place(&expression[offset - len..offset], id, names);
                    arguments_seen.push(place.and_then(|p| names.borrow_input(p)));
                    continue;
                }
                Expr::Next | Expr::Break => {
                    let id = self.push(module, Instruction::Literal(Value::Null), pos)?;
                    if matches!(expr, Expr::Break) {
                        self.break_loop(module, names, pos)?;
                    } else {
                        self.next_iteration(module, names, pos)?;
                    }
                    return Ok(id);
                }
                Expr::TypedNumber(value) => {
                    stack.push(self.push(module, Instruction::Literal(value.clone()), pos)?);
                    continue;
                }
                Expr::Usize(digits) => {
                    let value = usize_literal(digits, pos)?;
                    stack.push(self.push(module, Instruction::Literal(value), pos)?);
                    continue;
                }
                Expr::Number { digits, negative } => {
                    // A bare literal in assert_eq(n, 3) can take n's integer type.
                    let assertion_operand = matches!(
                        callees.last(),
                        Some(Callee::Named(Some(Target::Builtin(
                            Operator::AssertEq | Operator::AssertNe
                        ))))
                    ) && matches!(
                        expression.get(offset + 1),
                        Some((Expr::ArgumentValue(1), _))
                    ) && matches!(expression.get(offset + 2), Some((Expr::Call { arguments, .. }, _)) if arguments.len() == 2);
                    let asserted = stack
                        .last()
                        .filter(|_| assertion_operand)
                        .map(|&id| &self.steps[id].ty);
                    // A shift count has its own type. Only infer the left
                    // operand from the right when the widths must agree.
                    let context = match &expression[offset + 1..] {
                        [(Expr::Binary(_), _), ..] => stack.last().map(|&id| self.steps[id].ty.clone()),
                        [(other, _), (Expr::Binary(op), _), ..]
                            if !matches!(op, Operator::ShiftLeft | Operator::ShiftRight) =>
                        {
                            match other {
                                Expr::Name(n) => names.values.get(n.as_str())
                                    .map(|&id| self.steps[id].ty.clone())
                                    .or_else(|| named_constant(n).map(|v| v.ty())),
                                Expr::TypedNumber(value) => Some(value.ty()),
                                Expr::Usize(_) => Some(Ty::Usize),
                                _ => None,
                            }
                        }
                        _ => asserted.cloned(),
                    };
                    let literal = if !negative
                        && !digits.contains(['.', 'e', 'E'])
                        && let Some(t) = &context
                        && t.unsigned_bits().is_some()
                    {
                        unsigned_literal(t, digits, pos)?
                    } else if let Some(t) = &context
                        && let Some(n) = Value::contextual_number(t, digits, *negative)
                    {
                        n
                    } else if natural
                        || asserted == Some(&Ty::Nat)
                        || self.nat_operand(module, &expression[offset + 1..], &stack, names)
                    {
                        Self::nat_literal(digits, *negative, pos)?
                    } else if !negative
                        && !digits.contains(['.', 'e', 'E'])
                        && (asserted == Some(&Ty::Usize)
                            || self.usize_operand(
                                module,
                                &expression[offset + 1..],
                                &stack,
                                names,
                            )?) {
                        usize_literal(digits, pos)?
                    } else {
                        number(digits, *negative, pos)?
                    };
                    let instruction = if self.on_device() && let Value::F64(bits) = literal
                        && let n = f64::from_bits(bits)
                        && n.is_finite() && f64::from(n as f32) == n {
                        Instruction::Apply(Operator::Tensor(TensorOp::SimtLiteral((n as f32).to_bits())), vec![])
                    } else {
                        Instruction::Literal(literal)
                    };
                    let id = self.push(module, instruction, pos)?;
                    if matches!(self.steps[id].ty, Ty::Nat | Ty::U8 | Ty::Usize | Ty::RustNumber(_)) {
                        self.source_site(module, pos, id, None);
                    }
                    stack.push(id);
                    continue;
                }
                Expr::Array { count, repeat } => {
                    let ids = stack.split_off(stack.len() - count);
                    stack.push(self.array_literal(module, ids, repeat.as_deref(), names, pos)?);
                    continue;
                }
                Expr::Tuple(count) => {
                    let ids = stack.split_off(stack.len() - count);
                    for &id in &ids {
                        self.require_owned_slice(module, id, pos)?;
                    }
                    let types = ids
                        .iter()
                        .map(|&id| self.argument_type(id, pos))
                        .collect::<Result<_, _>>()?;
                    let op = Operator::Construct(crate::value::RecordType::tuple(types));
                    stack.push(self.push(module, Instruction::Apply(op, ids), pos)?);
                    continue;
                }
                Expr::Text(s) | Expr::OwnedText(s) => {
                    let id = self.push(
                        module,
                        Instruction::Literal(Value::String(s.clone().into())),
                        pos,
                    )?;
                    self.steps[id].static_text = matches!(expr, Expr::Text(_));
                    stack.push(id);
                    continue;
                }
                Expr::Specialize { name, types } => {
                    let Some(Target::Item(Item::Variant(m, e, tag))) =
                        self.target(module, name, pos)?
                    else {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            "expected a call after type arguments",
                        ));
                    };
                    stack.push(self.construct_variant(
                        module,
                        (m, e, tag),
                        Call {
                            places: &[],
                            name,
                            arguments: &[],
                            types,
                            pos,
                        },
                        &[],
                    )?);
                    continue;
                }
                Expr::Name(name)
                    if name == "NA"
                        && names.location(name).is_none()
                        && matches!(
                            callees.last(),
                            Some(Callee::Named(Some(Target::Builtin(Operator::Vector))))
                        )
                        && matches!(
                            expression.get(offset + 1),
                            Some((Expr::ArgumentValue(1), _))
                        )
                        && self.target(module, name, pos)?.is_none() =>
                {
                    let id = self.missing_element(module, pos)?;
                    missing.insert(id);
                    stack.push(id);
                    continue;
                }
                Expr::DottedName { name, projection }
                    if name.split_once("::").is_some_and(|(root, _)| names.location(root).is_some()) =>
                {
                    stack.push(self.expression(module, projection, names)?);
                    continue;
                }
                Expr::Name(name) | Expr::DottedName { name, .. } => {
                    // A field of a record can outlive a different field's
                    // owner. Defer the loan check to the projected value.
                    let argument = if let Some((Expr::Field(field), _)) = expression.get(offset + 1)
                        && let Some(&id) = names.values.get(name)
                        && !names.aliases.contains_key(name)
                        && matches!(&self.steps[id].ty, Ty::Struct(s) if s.0.fields.iter()
                            .any(|f| f.name == *field && matches!(&f.ty, Ty::Struct(t) if t.is_borrow())))
                    {
                        self.read_owner(module, id, name, names, pos)?
                    } else if let Some(id) = self.local_value(module, name, names, pos)? {
                        id
                    } else if let Some(value) = named_constant(name) {
                        let id = self.push(module, Instruction::Literal(value), pos)?;
                        names.values.insert(name.clone(), id);
                        id
                    } else {
                        match self.target(module, name, pos)? {
                            None if let Some(NativeType::Scalar(ty)) = NativeType::named(name)
                                && ty.tensor_element() =>
                            {
                                self.push(module, Instruction::Literal(Value::Type(ty.clone())), pos)?
                            }
                            Some(Target::Item(
                                Item::Proof(..)
                                | Item::ProofImport(_)
                                | Item::ProofConstructor(..)
                                | Item::Lemma(..)
                                | Item::Predicate(..)
                                | Item::Relation(..),
                            )) => {
                                return Err(Diagnostic::new(
                                    "TypeError",
                                    pos,
                                    format!("{name} is a proof and has no runtime value"),
                                ));
                            }
                            Some(Target::Item(Item::Constant(owner, index))) => {
                                let value = constants::named(self.project, owner, index)?;
                                let id = self.push_constant(module, value, pos)?;
                                if self.steps[id].ty.owns_resources() {
                                    self.source_site(module, pos, id, None);
                                }
                                id
                            }
                            Some(Target::Item(Item::RustFunction(index))) => {
                                let f = self.project.rust.function(index);
                                if !f.constant { return Err(Diagnostic::new("NameError", pos, name)); }
                                f.signature.as_ref().map_err(|why| Diagnostic::new("AbiError", pos, format!("{}: {why}", f.display)))?;
                                self.push(module, Instruction::RustCall(f, vec![]), pos)?
                            }
                            Some(Target::Item(v @ Item::Variant(m, e, tag))) => {
                                if self.project.modules[m].file.enums[e].variants[tag]
                                    .1
                                    .is_empty()
                                {
                                    let value = self.construct_variant(
                                        module,
                                        (m, e, tag),
                                        Call {
                                            places: &[],
                                            name,
                                            arguments: &[],
                                            types: &[],
                                            pos,
                                        },
                                        &[],
                                    )?;
                                    self.source_site(module, pos, value, Some(Target::Item(v)));
                                    value
                                } else {
                                    self.function_value(module, Target::Item(v), pos)?
                                }
                            }
                            Some(
                                target @ (Target::Item(
                                    Item::Function(_, _) | Item::TraitMethod(..),
                                )
                                | Target::Builtin(_)),
                            ) => self.function_value(module, target, pos)?,
                            None if name == "NA"
                                && let Some(Callee::Named(Some(Target::Item(item)))) =
                                    callees.last()
                                && let Some(ty) = self.refined_argument(
                                    *item,
                                    &expression[offset + 1..],
                                    pos,
                                ) =>
                            {
                                return Err(Diagnostic::new(
                                    "TypeError",
                                    pos,
                                    format!("NA cannot inhabit {ty:?}"),
                                ));
                            }
                            _ => {
                                return Err(bindings::unknown(
                                    name,
                                    pos,
                                    names
                                        .values
                                        .keys()
                                        .chain(names.aliases.keys())
                                        .map(String::as_str),
                                    false,
                                ));
                            }
                        }
                    };
                    if read_place && let Some(place) = names.location(name) {
                        self.scope_access(&place, false, names, pos)?;
                    }
                    let argument = if (take && expression.len() == 1)
                        || matches!(
                            expression.get(offset + 1),
                            Some((
                                Expr::Propagate | Expr::Raise | Expr::Return | Expr::Await,
                                _
                            ))
                        ) {
                        self.move_binding(module, name, argument, names, pos)?
                    } else {
                        argument
                    };
                    stack.push(argument);
                    continue;
                }
                Expr::Match(arms) => {
                    let value = stack.pop().expect("parsed match value");
                    let result = self.match_value(
                        module,
                        value,
                        arms,
                        names,
                        pos,
                        take && offset + 1 == expression.len(),
                    )?;
                    self.source_site(module, pos, result, None);
                    stack.push(result);
                    continue;
                }
                Expr::Logical { op, rhs } => {
                    let lhs = stack.pop().expect("parsed logical operand");
                    let and = *op == crate::parser::LogicalOp::And;
                    let skipped = Statement::from_expression(vec![(
                        Expr::Name((!and).to_string()),
                        pos,
                    )]);
                    let (yes, no) = if and {
                        (rhs.as_ref(), &skipped)
                    } else {
                        (&skipped, rhs.as_ref())
                    };
                    let result = self.conditional(
                        module,
                        lhs,
                        std::slice::from_ref(yes),
                        Some(std::slice::from_ref(no)),
                        names,
                        pos,
                        false,
                        Some(*op),
                    )?;
                    stack.push(result);
                    continue;
                }
                Expr::If { yes, no } => {
                    let condition = stack.pop().expect("parsed condition");
                    let result = self.conditional(
                        module,
                        condition,
                        yes,
                        no.as_deref(),
                        names,
                        pos,
                        take && offset + 1 == expression.len(),
                        None,
                    )?;
                    if no.is_some() && (self.steps[result].static_text ||
                        matches!(&self.steps[result].ty, Ty::Struct(s) if s.object_trait().is_some())) {
                        self.source_site(module, pos, result, None);
                    }
                    stack.push(result);
                    continue;
                }
                Expr::While { condition, body } => {
                    let result = self.while_loop(module, condition, body, names, pos)?;
                    stack.push(result);
                    continue;
                }
                Expr::For { element, body } => {
                    let mut iterable = stack.pop().expect("parsed iterable");
                    if (matches!(self.steps[iterable].ty, Ty::Vector(_))
                        || self.steps[iterable].ty.owns_resources())
                        && let Some((Expr::Name(name), at)) = offset.checked_sub(1).and_then(|i| expression.get(i))
                    {
                        iterable = self.move_binding(module, name, iterable, names, *at)?;
                    }
                    let result = self.for_loop(module, element, iterable, body, names, pos)?;
                    stack.push(result);
                    continue;
                }
                Expr::Closure(closure) => {
                    if closure.writable_captures != 0 {
                        return Err(Diagnostic::new("BorrowError", pos, "bind the borrowing closure to a local name before calling it"));
                    }
                    stack.push(self.make_closure(module, closure, names, pos, vec![])?);
                    continue;
                }
                Expr::Format {
                    plan,
                    slots,
                    count,
                    output,
                } => {
                    if let Some(output) = output
                        && !self.panic_allowed()
                    {
                        return Err(Diagnostic::new(
                            "EffectError",
                            pos,
                            format!("{}! is forbidden in no_panic code", output.name()),
                        ));
                    }
                    let args = stack.split_off(stack.len() - count);
                    let mut fields = Vec::with_capacity(slots.len());
                    for (spec, &slot) in plan.specs().zip(slots) {
                        let id = args[slot];
                        if spec.accepts(&self.steps[id].ty)
                            || spec.diagnostic_value(&self.steps[id].ty) && self.planned_body()
                        {
                            fields.push(id);
                        } else if matches!(self.steps[id].ty, Ty::Struct(_) | Ty::Enum(_))
                            && *spec == crate::value::FormatSpec::default()
                        {
                            let display = self.project.std_item(&["fmt", "display"], pos)?;
                            fields.push(self.call(
                                module,
                                Some(Target::Item(display)),
                                Call {
                                    name: "display",
                                    arguments: &[Argument::default()],
                                    places: &[],
                                    types: &[],
                                    pos,
                                },
                                vec![id],
                                names,
                            )?);
                        } else {
                            return Err(Diagnostic::new(
                                "TypeError",
                                pos,
                                format!(
                                    "format specifier {:?} does not accept {:?}",
                                    spec.kind, self.steps[id].ty
                                ),
                            ));
                        }
                    }
                    let op = match output {
                        Some(output) => Operator::PrintFormatted(*output, plan.clone()),
                        None => Operator::Format(plan.clone()),
                    };
                    let id = self.push(module, Instruction::Apply(op, fields), pos)?;
                    self.source_site(module, pos, id, None);
                    stack.push(id);
                    continue;
                }
                Expr::Expand { name, input } => {
                    let project = self.project;
                    let (owner, template) = project.expression_template(
                        module,
                        name,
                        pos,
                        self.imports(),
                        input.repeat,
                    )?;
                    let target = self
                        .target_with_imports(owner, &template.callee, template.pos, None)
                        .map_err(|e| e.in_file(&project.modules[owner].source))?;
                    let vector = matches!(target, Some(Target::Builtin(Operator::Vector)));
                    let mut args = Vec::new();
                    for &splice in &template.splices {
                        let expressions = if input.repeat {
                            &input.expressions[splice..=splice]
                        } else {
                            &input.expressions[..]
                        };
                        for expr in expressions {
                            if vector
                                && let [(Expr::Name(name), at)] = expr.as_slice()
                                && name == "NA"
                                && names.location(name).is_none()
                                && self.target(module, name, *at)?.is_none()
                            {
                                let id = self.missing_element(module, *at)?;
                                missing.insert(id);
                                args.push(id);
                                continue;
                            }
                            let id = self.expression(module, expr, names)?;
                            if self.blocks[self.current].end.is_some() {
                                return Ok(id);
                            }
                            args.push(id);
                        }
                    }
                    let labels = vec![Argument::default(); args.len()];
                    let call = Call {
                        name: &template.callee,
                        places: &[],
                        arguments: &labels,
                        types: &[],
                        pos,
                    };
                    if vector && !missing.is_empty() && args.iter().any(|id| missing.contains(id)) {
                        stack.push(self.nullable_vector(module, call, args, &mut missing, None)?);
                        continue;
                    }
                    let id = self.call(module, target.clone(), call, args, names)?;
                    // Only the identity expansion can use the arguments in their
                    // original order. Other templates keep their checked IR.
                    if template
                        .splices
                        .iter()
                        .copied()
                        .eq(0..if input.repeat { 2 } else { 1 })
                    {
                        self.source_site(module, pos, id, target);
                    }
                    stack.push(id);
                    continue;
                }
                Expr::Invoke(arguments) => {
                    let ids = stack.split_off(stack.len() - arguments.len());
                    let callee = stack.pop().expect("parsed callee");
                    let places = arguments_seen.split_off(arguments_seen.len() - arguments.len());
                    let call = Call {
                        places: &places,
                        name: "closure",
                        arguments,
                        types: &[],
                        pos,
                    };
                    stack.push(self.invoke(module, callee, call, ids, names)?);
                    continue;
                }
                Expr::Unary(op) => (op.clone(), 1),
                Expr::Binary(op) => (op.clone(), 2),
                Expr::Range => {
                    let ids = stack.split_off(stack.len() - 2);
                    let target = self.project.std_item(&["ops", "Range"], pos)?;
                    let arguments = ["start", "end"].map(|name| Argument {
                        label: Some(name),
                        ..Default::default()
                    });
                    stack.push(self.call(
                        module,
                        Some(Target::Item(target)),
                        Call {
                            name: "Range",
                            arguments: &arguments,
                            places: &[],
                            types: &[],
                            pos,
                        },
                        ids,
                        names,
                    )?);
                    continue;
                }
                Expr::Index { range } => {
                    let args = stack.split_off(stack.len() - if *range { 3 } else { 2 });
                    let base = subscript_bases.pop().expect("parsed subscript base");
                    let result = self.read_subscript(module, args, *range, base, names, pos, read_place)?;
                    stack.push(result);
                    continue;
                }
                Expr::Method {
                    name,
                    arguments,
                    types,
                    field_first,
                    expected,
                } => {
                    let mut ids = stack.split_off(stack.len() - arguments.len());
                    let receiver = stack.pop().expect("parsed method receiver");
                    let first = ids.first().map(|&id| &self.steps[id].ty);
                    let name = self.query_method(module, receiver, name, first, pos)?;
                    self.check_object_view(receiver, name, &expression[offset + 1..], pos)?;
                    let mut places =
                        arguments_seen.split_off(arguments_seen.len() - arguments.len());
                    let place = arguments_seen.pop().expect("parsed method receiver");
                    let packed = self.pack_arguments(
                        module,
                        &expression[..=offset],
                        None,
                        Some(receiver),
                        &mut ids,
                        &mut places,
                        names,
                    )?;
                    let call = Call {
                        places: &places,
                        name,
                        arguments: packed.as_deref().unwrap_or(arguments),
                        types,
                        pos,
                    };
                    stack.push(self.method_call(
                        module,
                        (receiver, place, *field_first),
                        expected.as_ref(),
                        call,
                        ids,
                        names,
                    )?);
                    continue;
                }
                Expr::Field(name) => {
                    if stack
                        .last()
                        .is_some_and(|&id| self.steps[id].ty.array_parts().is_some())
                    {
                        return Err(Diagnostic::new(
                            "FieldError",
                            pos,
                            "use a subscript to access an array element",
                        ));
                    }
                    if let Some(receiver) = stack.last_mut()
                        && let Some(value) = self.read_referent(module, *receiver, pos)?
                    {
                        *receiver = value;
                    }
                    if let Some(&receiver) = stack.last() {
                        #[cfg(feature = "compiler")]
                        if (self.steps[receiver].ty.tensor_parts().is_some()
                            || self.steps[receiver].ty.graph_inputs(false).is_some())
                            && let Some(op) = TensorOp::query(name)
                        {
                            *stack.last_mut().unwrap() = self.tensor_property(module, receiver, op, pos)?;
                            continue;
                        }
                        self.project.check_field(module, &self.steps[receiver].ty, name, pos)?;
                    }
                    (Operator::Field((*name).into()), 1)
                }
                Expr::Callee { name, dotted } => {
                    // An argument may rebind the receiver or the callable.
                    let callee = if !*dotted && let Some(closure) = names.borrowing_closures.get(name.as_ref()) {
                        Callee::Borrowing(closure.clone())
                    } else if *dotted
                        && let Some((path, _)) = name.rsplit_once("::")
                        && let Some((id, place)) = self.dotted_receiver(module, path, names, pos)?
                    {
                        Callee::Receiver(id, place.and_then(|p| names.borrow_input(p)))
                    } else if let Some(id) = self.local_value(module, name, names, pos)? {
                        Callee::Value(id)
                    } else if let Some(prefix) = name.strip_suffix("::from")
                        && let Ok(ty) = self.project.bound_type(
                            module,
                            &TypeName::Named(prefix.into()),
                            &self.type_arguments,
                            self.imports(),
                            pos,
                        )
                    {
                        if let Some(item) = self.project.nominal_item(&ty)
                            && let Some(id) = self
                                .project
                                .associated_function(module, item, "from", self.imports().is_some())
                                .map_err(|why| Diagnostic::new("ModuleError", pos, why))?
                        {
                            Callee::Named(Some(Target::Item(Item::Inherent(id))))
                        } else {
                            Callee::From(ty)
                        }
                    } else {
                        Callee::Named(self.target(module, name, pos)?)
                    };
                    // Resolve user functions and closures first. The intrinsic
                    // must guard the argument before the normal call evaluates it.
                    if name.as_ref() == "debug_assert" && matches!(callee, Callee::Named(None)) {
                        let (id, len) = self.debug_assertion(module, &expression[offset..], names)?;
                        stack.push(id);
                        consumed = offset + len;
                        continue;
                    }
                    if let Callee::Named(target) = &callee
                        && let Some((id, len)) = self.proof_call(
                            module,
                            name,
                            target.as_ref(),
                            &expression[offset..],
                            names,
                        )?
                    {
                        stack.push(id);
                        consumed = offset + len;
                        continue;
                    }
                    callees.push(callee);
                    continue;
                }
                Expr::Call {
                    name,
                    arguments,
                    types,
                    expected,
                    ..
                } => {
                    let mut ids = stack.split_off(stack.len() - arguments.len());
                    let mut places =
                        arguments_seen.split_off(arguments_seen.len() - arguments.len());
                    let callee = callees.pop().expect("parsed callee");
                    if !missing.is_empty()
                        && matches!(
                            callee,
                            Callee::Named(Some(Target::Builtin(Operator::Vector)))
                        )
                        && ids.iter().any(|id| missing.contains(id))
                    {
                        let call = Call {
                            name,
                            arguments,
                            places: &places,
                            types,
                            pos,
                        };
                        self.check_owner_arguments(module, &ids, call, names)?;
                        let id = self.nullable_vector(
                            module,
                            call,
                            ids,
                            &mut missing,
                            expected.as_ref(),
                        )?;
                        stack.push(id);
                        continue;
                    }
                    let packed = self.pack_arguments(
                        module,
                        &expression[..=offset],
                        Some(&callee),
                        None,
                        &mut ids,
                        &mut places,
                        names,
                    )?;
                    let call = Call {
                        places: &places,
                        name,
                        arguments: packed.as_deref().unwrap_or(arguments),
                        types,
                        pos,
                    };
                    if let Callee::Receiver(id, _) = &callee {
                        self.check_object_view(*id, name.rsplit("::").next().unwrap(), &expression[offset + 1..], pos)?;
                    }
                    let target = match &callee {
                        Callee::Named(t) => t.clone(),
                        _ => None,
                    };
                    let result = match callee {
                        Callee::Receiver(id, place) => self.method_call(
                            module,
                            (id, place, false),
                            expected.as_ref(),
                            Call {
                                name: name.rsplit_once("::").expect("dotted method").1,
                                ..call
                            },
                            ids,
                            names,
                        )?,
                        Callee::From(ty) => self.from_call(module, &ty, call, ids, names)?,
                        Callee::Borrowing(closure) => {
                            let result = self.call_borrowing_closure(module, &closure, call, ids, names)?;
                            self.source_site(module, pos, result, None);
                            result
                        }
                        Callee::Value(id) => {
                            let result = self.invoke(module, id, call, ids, names)?;
                            if matches!(&self.steps[id].ty, Ty::Closure(c) if matches!(c.0.code, crate::value::Code::Named(_))) {
                                self.source_site(module, pos, result, None);
                            }
                            result
                        }
                        Callee::Named(target) => self.call_at(
                            module,
                            target,
                            call,
                            ids,
                            names,
                            matches!(expression.get(offset + 1), Some((Expr::Await, _))),
                            expected.as_ref(),
                        )?,
                    };
                    if target.is_some() {
                        self.source_site(module, pos, result, target);
                    }
                    stack.push(result);
                    continue;
                }
            };
            let args = stack.split_off(stack.len() - count);
            #[cfg(feature = "compiler")]
            let mut args = args;
            #[cfg(feature = "compiler")]
            let op = if let Some(math) = self.tile_arithmetic(&op, &args) {
                Operator::Tensor(TensorOp::TileMath(math))
            } else if matches!(op, Operator::Add | Operator::Sub | Operator::Mul)
                && args.iter().any(|&i| self.steps[i].ty.tensor_parts().is_some()) {
                match op {
                    Operator::Add => Operator::Tensor(TensorOp::Add),
                    Operator::Mul => Operator::Tensor(TensorOp::Multiply),
                    Operator::Sub if let [x, rhs] = args.as_slice()
                        && let Some((_, ty)) = self.steps[*x].ty.tensor_parts()
                        && let Instruction::Literal(Value::I64(n)) = self.original(*rhs).instruction =>
                    {
                        if matches!(ty, Ty::RustNumber(crate::value::RustNumber::F32)) && n as f32 as i128 != n as i128 {
                            return Err(Diagnostic::new("PrecisionLossError", pos, "tensor scalar is not exactly representable in f32"));
                        }
                        args.truncate(1);
                        Operator::Tensor(TensorOp::SubtractScalar(n))
                    }
                    _ => op,
                }
            } else {
                op
            };
            let arithmetic_trait = match op {
                Operator::Add => Some(("Add", "add")),
                Operator::Mul => Some(("Mul", "mul")),
                Operator::Div => Some(("Div", "div")),
                _ => None,
            };
            if let Some((trait_name, method)) = arithmetic_trait
                && args
                    .iter()
                    .any(|&i| matches!(self.steps[i].ty, Ty::Struct(_) | Ty::Enum(_)))
                && let Item::TraitMethod(id, slot) =
                    self.project.std_item(&["ops", trait_name, method], pos)?
                && !self
                    .project
                    .candidates(
                        id,
                        &self.steps[args[0]].ty,
                        Some(std::slice::from_ref(&self.steps[args[1]].ty)),
                        pos,
                    )?
                    .is_empty()
            {
                let call = Call {
                    name: method,
                    places: &[None, None],
                    arguments: &[Argument::default(), Argument::default()],
                    types: &[],
                    pos,
                };
                stack.push(self.call(
                    module,
                    Some(Target::Item(Item::TraitMethod(id, slot))),
                    call,
                    args,
                    names,
                )?);
                continue;
            }
            let mut args = args;
            if matches!(op, Operator::Div | Operator::Rem) {
                for id in &mut args {
                    if let Ty::Struct(record) = &self.steps[*id].ty
                        && self.project.refinement(&self.steps[*id].ty).is_some()
                        && record.0.fields[0].ty == Ty::I64
                    {
                        *id = self.coerce_refinement(module, &Ty::I64, *id, names, pos)?;
                    }
                }
            }
            let id = self.arithmetic_expression(module, op, args, names, pos)?;
            let target = matches!(expr, Expr::Unary(Operator::Assert))
                .then_some(Target::Builtin(Operator::Assert));
            self.source_site(module, pos, id, target);
            if matches!(expr, Expr::Field(_)) {
                self.note_map_use(module, id, names, pos);
            }
            if read_place
                && matches!(expr, Expr::Field(_))
                && let Some(place) = self.expression_place(&expression[..=offset], id, names)
            {
                self.scope_access(&place, false, names, pos)?;
            }
            stack.push(id);
        }
        debug_assert_eq!(stack.len(), 1);
        Ok(stack.pop().expect("one value per expression"))
    }

    fn warn_unused_result(&self, module: usize, statement: &Statement<'_>, value: usize) {
        if !self.project.cfg.single_file
            && !self.project.cfg.editor
            && statement.binding.is_none()
            && statement.pattern.is_none()
            && statement.destination.is_empty()
            && self.blocks[self.current].end.is_none()
            && self.project.modules[module].owned
            && let Some(pos) = statement.position()
            && !matches!(
                self.original(value).instruction,
                Instruction::Apply(Operator::Print, _)
            )
            && self.is_std_result(&self.steps[value].ty, pos)
            && self
                .project
                .warned_results
                .borrow_mut()
                .insert((module, pos))
        {
            let warning = Diagnostic::new(
                "Warning",
                pos,
                "unused Result. Use 'let _ = ...' to discard it or '?' to propagate the error",
            );
            eprintln!("{}", warning.at(&self.project.modules[module].source));
        }
    }

    fn statement(
        &mut self,
        module: usize,
        statement: &Statement<'a>,
        names: &mut Locals,
        take: bool,
        keep_result: bool,
    ) -> Result<usize, Diagnostic> {
        let temps = names.maps.temporaries.len();
        self.push_scope(true);
        // A tactic can nest loops, matches and conditionals without making
        // another function call. Guard this recursive descent as well.
        let result = crate::with_stack(|| {
            self.value_statement(module, statement, names, take, keep_result)
        })
            .and_then(|value| {
                if !keep_result {
                    self.warn_unused_result(module, statement, value);
                } else if !self.want_place && statement.binding.is_none()
                    && self.blocks[self.current].end.is_none()
                {
                    let display = matches!(self.original(value).instruction, Instruction::Apply(Operator::Print, _))
                        && (self.calls.is_empty() || self.calls.len() == 1
                            && self.calls[0].function.is_some_and(|id| self.project.function(id).1.name == "main"));
                    if !display {
                        self.require_owned_slice(module, value, self.steps[value].pos)?;
                    }
                }
                if keep_result
                    && statement.discards_value()
                    && self.blocks[self.current].end.is_none()
                {
                    let pos = statement.binding.unwrap().1;
                    self.push(module, Instruction::Literal(Value::Null), pos)
                } else {
                    Ok(value)
                }
            });
        names.maps.temporaries.truncate(temps);
        if let Ok(value) = result
            && self.blocks[self.current].end.is_none()
        {
            let pos = statement.position().unwrap_or(Position::START);
            #[cfg(feature = "cpp-codegen")]
            if self.project.cfg.cpp_debug && keep_result && statement.expression.len() == 1
                && self.project.modules[module].owned
            {
                self.blocks[self.current].exit_site = Some((value, module, pos.line));
            }
            self.leave_statement(module, keep_result.then_some(value), names, pos)?;
        }
        self.pop_owner_scope();
        result
    }

    fn value_block(
        &mut self,
        module: usize,
        body: &[Statement<'a>],
        names: &mut Locals,
        take: bool,
    ) -> Result<Option<usize>, Diagnostic> {
        if take && let Some((last, prefix)) = body.split_last() {
            let prior = self.block_with_tail(module, prefix.iter(), names, false)?;
            if self.blocks[self.current].end.is_some() {
                return Ok(prior);
            }
            return self.statement(module, last, names, true, true).map(Some);
        }
        self.block(module, body.iter(), names)
    }

    fn value_statement(
        &mut self,
        module: usize,
        statement: &Statement<'a>,
        names: &mut Locals,
        take: bool,
        keep_result: bool,
    ) -> Result<usize, Diagnostic> {
        if let Some((name, pos)) = statement.binding {
            if names.readonly.contains(name) {
                return Err(bindings::readonly(name, pos));
            }
            if statement.binding_kind == crate::parser::BindingKind::Update {
                if names.location(name).is_none() {
                    return Err(bindings::unknown(
                        name,
                        pos,
                        names
                            .values
                            .keys()
                            .chain(names.aliases.keys())
                            .map(String::as_str),
                        true,
                    ));
                }
                if self
                    .calls
                    .last()
                    .is_some_and(|f| f.function.is_none() && f.test_entry.is_none())
                {
                    self.check_writable(name, pos)?;
                }
            }
            if !statement.reference
                && statement.destination.is_empty()
                && statement.annotation.is_none()
                && let [(Expr::Closure(closure), _)] = statement.expression.as_slice()
                && closure.writable_captures != 0
            {
                return self.bind_borrowing_closure(module, name, closure, names, pos);
            }
            if names.borrowing_closures.contains_key(name) {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "cannot rebind a borrowing closure",
                ));
            }
        }
        if matches!(
            statement.destination.last(),
            Some((Expr::Index { range: false }, _))
        ) && let Some(result) = self.set_index(module, statement, names)?
        {
            return Ok(result);
        }
        // A bare integer stored in a vector takes its element type, just
        // like the literal on the other side of a scalar comparison.
        let literal = if let [(Expr::Number { digits, negative: false }, pos)] =
            statement.expression.as_slice()
            && !digits.contains(['.', 'e', 'E'])
            && let Some(target) = statement.element_write()
            && let Some(&id) = names.values.get(target.base)
            && let Some(t) = target.element_type(&self.steps[id].ty)
            && t.unsigned_bits().is_some()
        {
            let value = unsigned_literal(&t, digits, *pos)?;
            let result = self.push(module, Instruction::Literal(value), *pos)?;
            self.source_site(module, *pos, result, None);
            Some(result)
        } else {
            None
        };
        let previous = self.want_place;
        self.want_place |= statement.reference
            || statement
                .expression
                .iter()
                .any(|(node, _)| matches!(node, Expr::Return))
                && self
                    .calls
                    .last()
                    .and_then(|f| f.function)
                    .is_some_and(|id| self.project.function(id).1.return_origins.is_reference())
            || statement.expression.iter().any(|(node, _)| match node {
                Expr::Call {
                    name, arguments, ..
                } => {
                    self.reference_functions
                        .contains(name.rsplit("::").next().unwrap())
                        || arguments
                            .iter()
                            .any(|a| a.access == crate::parser::Access::Mut)
                }
                Expr::Method { .. } | Expr::Invoke(_) => true,
                _ => false,
            });
        let result = if let Some(id) = literal {
            Ok(id)
        } else {
            self.value_expression(
                module,
                &statement.expression,
                names,
                !statement.reference
                    && (take || statement.binding.is_some() || statement.pattern.is_some()),
                self.nat_expression(module, statement, keep_result),
            )
        };
        self.want_place = previous;
        let result = result?;
        if self.blocks[self.current].end.is_some() {
            return Ok(result);
        }
        if let Some(pattern) = &statement.pattern {
            let pos = pattern.pos;
            let valid = if let Some(constructor) = &pattern.constructor {
                match (
                    self.target(module, constructor, pos)?,
                    &self.steps[result].ty,
                ) {
                    (Some(Target::Item(Item::Struct(owner, index))), Ty::Struct(record)) => {
                        let decl = &self.project.modules[owner].file.structs[index];
                        decl.positional
                            && record.0.module == self.project.modules[owner].identity
                            && record.0.name == decl.name
                            && decl.fields.len() == pattern.fields.len()
                    }
                    _ => false,
                }
            } else if pattern.fields.is_empty() {
                self.steps[result].ty == Ty::Null
            } else {
                self.steps[result]
                    .ty
                    .tuple_fields()
                    .is_some_and(|items| items.len() == pattern.fields.len())
            };
            if !valid {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!(
                        "{} pattern with {} fields does not match {:?}",
                        pattern.constructor.as_deref().unwrap_or("tuple"),
                        pattern.fields.len(),
                        self.steps[result].ty
                    ),
                ));
            }
            if let Ty::Struct(record) = &self.steps[result].ty {
                for &index in &pattern.null_fields {
                    let actual = &record.0.fields[index].ty;
                    if *actual != Ty::Null {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pattern.fields[index].1,
                            format!("NULL pattern requires Null, received {actual:?}"),
                        ));
                    }
                }
            }
            let from_split = statement.expression.last().is_some_and(|(op, _)| match op {
                Expr::Method { name, .. } => *name == "split_at_mut",
                Expr::Call {
                    name, dotted: true, ..
                } => name.ends_with("::split_at_mut"),
                _ => false,
            });
            self.require_owner(result, pos, module);
            for (index, &(name, at, reference)) in pattern.fields.iter().enumerate() {
                if name == "_" {
                    continue;
                }
                let field = self.push(
                    module,
                    Instruction::Apply(Operator::Field(index.to_string()), vec![result]),
                    at,
                )?;
                if reference {
                    let source = if from_split
                        && let Some(place) =
                            self.split_places.get(&result).and_then(|p| p.get(index))
                    {
                        place.clone()
                    } else {
                        self.cursor_element(module, field, None, names, at)?
                    };
                    self.validate_place(module, &source, names, at)?;
                    names.aliases.insert(name.into(), source);
                    continue;
                }
                // The destructured value must be owned; each field is transferred once.
                if self.steps[field].ty.owns_resources() {
                    self.own_capture(field);
                }
                let mut binding = Statement::from_expression(vec![]);
                binding.binding = Some((name, at));
                binding.binding_kind = statement.binding_kind;
                self.bind_statement(module, &binding, field, names)?;
            }
            return self.push(module, Instruction::Literal(Value::Null), pos);
        }
        let id = self.bind_statement(module, statement, result, names)?;
        #[cfg(feature = "analysis")]
        if module == 0 && let Some(hints) = &self.project.hints
            && let Some((name, pos)) = statement.binding
            && name != "_" && !name.starts_with('#')
        {
            let mut hints = hints.borrow_mut();
            if matches!(statement.binding_kind, crate::parser::BindingKind::Update) {
                hints.writes.insert(pos);
            } else {
                let step = &self.steps[id];
                if statement.annotation.is_none() && (step.empty_group.is_some() || step.ty.has_inference()) {
                    self.pending_hints.push((pos, id));
                } else {
                    hints.binding(pos, statement.annotation.is_none(), &step.ty);
                }
                if let Some(place) = names.aliases.get(name)
                    && let [root] = place.paths.as_slice()
                {
                    hints.aliases.insert(pos, (root.root.clone(), root.readonly));
                }
            }
        }
        Ok(id)
    }

    // The same literal may also be read as a shared string elsewhere.
    // Keep an explicit String conversion independent of those uses.
    fn own_text(&mut self, module: usize, id: usize, pos: Position) -> Result<usize, Diagnostic> {
        if !self.steps[id].static_text {
            return Ok(id);
        }
        // JS strings are immutable. Keep the original value visible to
        // codegen while giving the owned string a distinct checked step.
        #[cfg(feature = "ts")]
        if self.project.cfg.is_ts() {
            return self.push(module, Instruction::Alias(id), pos);
        }
        let owned = match &self.steps[id].instruction {
            Instruction::Literal(value) => Instruction::Literal(value.clone()),
            _ => Instruction::Alias(id),
        };
        self.push(module, owned, pos)
    }

    fn require_owned_slice(
        &self,
        module: usize,
        value: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        // Standard slice adapters carry views through internal Vec-shaped
        // slots (e.g. Chunks::next). User libraries follow the caller rules.
        if self.steps[value].borrowed_slice && !self.project.is_standard(module) {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "a slice is borrowed. Use 'ref part := v[a..b]' to borrow or 'v[a..b].to_vec()' to copy",
            ));
        }
        Ok(())
    }

    fn bind_statement(
        &mut self,
        module: usize,
        statement: &Statement<'a>,
        mut result: usize,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        if let Some((name, pos)) = statement.binding {
            if !statement.reference && statement.destination.is_empty() && !names.aliases.contains_key(name) {
                self.require_owned_slice(module, result, pos)?;
            }
            if let Some(annotation) = &statement.annotation {
                let marker = annotation.marker_annotation();
                let annotation = if let Some((sources, ty)) = &marker {
                    let region = self.marker_binding(sources, names, pos)?;
                    names.marker_bindings.insert(name.into(), region);
                    ty
                } else {
                    annotation
                };
                let ty = self.project.bound_type(
                    module,
                    names.with_lengths(annotation, pos)?.as_ref(),
                    &self.type_arguments,
                    self.imports(),
                    pos,
                )?;
                if self.steps[result].static_text
                    && matches!(&ty, Ty::Struct(s) if s.is_borrow() && s.0.arguments[0] == Ty::String)
                {
                    result = self.push(
                        module,
                        Instruction::Apply(Operator::BorrowStr, vec![result]),
                        pos,
                    )?;
                } else if !statement.reference {
                    result = self.own_text(module, result, pos)?;
                }
                if !statement.reference {
                    result = self.coerce_refinement(module, &ty, result, names, pos)?;
                }
                self.require_type(Some(ty), result, pos, name)?;
            }
            if let Some(&region) = names.marker_bindings.get(name) {
                result = self.marker_conversion(module, result, region, pos, false)?;
            }
            if statement.reference {
                if matches!(self.steps[result].ty, Ty::Future(_)) {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        "await consumes its Future; use an owning binding",
                    ));
                }
                if self.calls.is_empty() && !self.test_body
                    && !self.returned_references.get(&result).is_some_and(|place| {
                        place.candidates().all(|p| p.root.starts_with("#static:"))
                    })
                {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        "ref bindings require a synchronous function",
                    ));
                }
                if names.location(name).is_some() || named_constant(name).is_some() {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        format!("reference binding {name} already exists"),
                    ));
                }
                let source = self
                    .expression_place(&statement.expression, result, names)
                    .ok_or_else(|| {
                        Diagnostic::new(
                            "BorrowError",
                            pos,
                            "ref requires a live local place or a borrowed return",
                        )
                    })?;
                self.validate_place(module, &source, names, pos)?;
                names.aliases.insert(name.into(), source);
                return Ok(result);
            }
            if matches!(self.steps[result].ty, Ty::Hash(_))
                && (names.location(name).is_some() || !statement.destination.is_empty())
            {
                // Rebinding to a saved version also invalidates existing map references.
                self.require_owner(result, pos, module);
                result = self.push(
                    module,
                    Instruction::Apply(Operator::Hash(HashOp::Rebind), vec![result]),
                    pos,
                )?;
            }
            let reference_parameter =
                self.calls
                    .last()
                    .and_then(|f| f.function)
                    .is_some_and(|id| {
                        self.project
                            .function(id)
                            .1
                            .parameters
                            .iter()
                            .any(|p| p.reference && p.name == name)
                    });
            self.require_owner(result, pos, module);
            if statement.destination.is_empty()
                && let Some(place) = names.location(name)
            {
                self.scope_access(&place, true, names, pos)?;
            }
            if !statement.destination.is_empty()
                || names.aliases.contains_key(name)
                || reference_parameter
            {
                if names.location(name).is_none() {
                    self.local_value(module, name, names, pos)?;
                }
                let place = if statement.destination.is_empty() {
                    names
                        .location(name)
                        .ok_or_else(|| Diagnostic::new("NameError", pos, name))?
                } else {
                    let id = self.expression(module, &statement.destination, names)?;
                    if self.blocks[self.current].end.is_some() {
                        return Ok(id);
                    }
                    self.expression_place(&statement.destination, id, names)
                        .ok_or_else(|| {
                            let message = if matches!(&self.steps[id].instruction,
                                Instruction::Apply(Operator::Index | Operator::Slice, args) if self.steps[args[0]].ty == Ty::ByteView
                            ) {
                                "byte view is read-only. Call .to_vec() for a writable copy"
                            } else {
                                "assignment requires a writable field, element or contiguous slice"
                            };
                            Diagnostic::new(
                                "TypeError",
                                pos,
                                message,
                            )
                        })?
                };
                self.check_place_writable(&place, pos)?;
                // Writing into an existing range copies elements in place.
                // Replacing an owned Vec field or alias needs an owned value.
                if !place.paths.iter().all(|p| matches!(p.path.last(), Some(references::Projection::Range { .. }))) {
                    self.require_owned_slice(module, result, pos)?;
                }
                self.write_reference(module, &place, result, names, pos)?;
                return Ok(result);
            }
            if named_constant(name).is_some()
                || !self.project.constants.is_empty()
                    && matches!(
                        self.target(module, name, pos)?,
                        Some(Target::Item(Item::Constant(..)))
                    )
            {
                return Err(Diagnostic::new(
                    "NameError",
                    pos,
                    format!("{name} is read-only"),
                ));
            }
            if !names.values.contains_key(name)
                && self.calls.is_empty()
                && self.project.declared(module, name)
            {
                return Err(Diagnostic::new(
                    "ModuleError",
                    pos,
                    format!("conflicting name {name}"),
                ));
            }
            if let Some(&prior) = names.values.get(name) {
                let expected = self.steps[prior].ty.clone();
                result = self.coerce_refinement(module, &expected, result, names, pos)?;
                self.unify_values(prior, result, pos, name)?;
                if !self.steps[prior].static_text {
                    result = self.own_text(module, result, pos)?;
                } else if self.steps[result].static_text {
                    self.source_site(module, pos, result, None);
                }
            }
            if statement.binding_kind == crate::parser::BindingKind::Let {
                if name == "_" {
                    return Ok(result);
                }
                names.readonly.insert(name.into());
            }
            #[cfg(any(feature = "ts", feature = "cpp-codegen"))]
            if self.project.cfg.keep_binding_names()
                && self.project.modules[module].owned
                && name != "_"
                && !name.starts_with('#')
                && self.steps[result].binding_name.is_none()
                && !(self.steps[result].block == 0
                    && matches!(self.steps[result].instruction, Instruction::BlockArgument(_)))
            {
                self.steps[result].binding_name = Some(name.into());
            }
            if self.steps[result].ty.owns_resources() {
                self.replace_owner(module, name, result, names, pos)?;
                names.values.insert(name.into(), result);
                self.set_owner_flag(module, name, true, names, pos)?;
                let borrowed = self.read_owner(module, result, name, names, pos)?;
                return Ok(borrowed);
            }
            if names.values.contains_key(&ownership::flag(name)) {
                self.set_owner_flag(module, name, true, names, pos)?;
            }
            names.values.insert(name.into(), result);
        }
        Ok(result)
    }

    fn imports(&self) -> Option<&'p [crate::parser::Import<'a>]> {
        if self.calls.last().is_none_or(|f| f.doc_scope) {
            self.doc_imports
        } else {
            None
        }
    }

    fn target(
        &self,
        module: usize,
        name: &str,
        pos: Position,
    ) -> Result<Option<Target>, Diagnostic> {
        self.target_with_imports(module, name, pos, self.imports())
    }

    fn target_with_imports(
        &self,
        module: usize,
        name: &str,
        pos: Position,
        imports: Option<&[crate::parser::Import<'a>]>,
    ) -> Result<Option<Target>, Diagnostic> {
        if (name == "Self" || name.starts_with("Self::"))
            && let Some(ty) = self.type_arguments.get("Self")
            && let Some(item) = self.project.nominal_item(ty)
        {
            if name == "Self" {
                return Ok(Some(Target::Item(item)));
            }
            let member = &name["Self::".len()..];
            return self
                .project
                .associated_item(module, item, member, false)
                .map_err(|why| Diagnostic::new("ModuleError", pos, why))?
                .map(|item| Some(Target::Item(item)))
                .ok_or_else(|| {
                    Diagnostic::new(
                        "ModuleError",
                        pos,
                        format!("unknown associated item {name}"),
                    )
                });
        }
        Ok(
            match self.project.resolve_item(module, name, pos, imports)? {
                Some(Item::Primitive(owner, index)) => {
                    builtin(self.project.modules[owner].file.imports[index].path[0])
                        .map(Target::Builtin)
                }
                Some(item) => Some(Target::Item(item)),
                None if name == "min" && self.on_device() => {
                    Some(Target::Builtin(Operator::Tensor(TensorOp::SimtMin)))
                }
                None => builtin(name).map(Target::Builtin),
            },
        )
    }

    fn call(
        &mut self,
        module: usize,
        target: Option<Target>,
        call: Call<'_>,
        ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        self.call_at(module, target, call, ids, names, false, None)
    }

    fn call_at(
        &mut self,
        module: usize,
        target: Option<Target>,
        call: Call<'_>,
        mut ids: Vec<usize>,
        names: &mut Locals,
        awaited: bool,
        expected: Option<&TypeName>,
    ) -> Result<usize, Diagnostic> {
        self.check_owner_arguments(module, &ids, call, names)?;
        if ids
            .iter()
            .any(|&id| matches!(self.steps[id].ty, Ty::Future(_)))
        {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                "await the Future before passing its value as a function argument",
            ));
        }
        for &id in &ids {
            self.note_map_use(module, id, names, call.pos);
        }
        let Call {
            name,
            arguments,
            types: explicit,
            pos,
            ..
        } = call;
        let project = self.project;
        let imports = self.imports();
        if project.cfg.single_file
            && matches!(target, Some(Target::Builtin(Operator::Tensor(_) | Operator::Thread(_) | Operator::Io(..))))
        {
            return Err(Diagnostic::new("BackendError", pos, format!("{name} requires the native compiler")));
        }
        if matches!(target, Some(Target::Item(Item::Struct(..) | Item::Variant(..)))) {
            for &id in &ids {
                self.require_owned_slice(module, id, pos)?;
            }
        }
        if matches!(
            target,
            Some(Target::Builtin(Operator::Thread(
                crate::value::ThreadOp::Scope(_)
            )))
        ) {
            return self.thread_scope(module, call, &ids, names);
        }
        #[cfg(feature = "compiler")]
        if self.simt.device()
            && let Some(Target::Item(Item::Function(m, i))) = &target
            && project.modules[*m].file.functions[*i].raises.is_some()
        {
            return Err(simt::device_error(
                self.inline_site.as_deref(),
                pos,
                format!("{name} can raise a host error and is unavailable in a SIMT kernel"),
            ).in_file(&project.modules[module].source));
        }
        #[cfg(feature = "compiler")]
        if let Some(Target::Builtin(Operator::Tensor(op))) = &target {
            match op {
                TensorOp::Simt(..) => return self.launch_simt(module, call, &ids, names),
                TensorOp::Parallel(..) => return self.launch_parallel(module, call, &ids, names),
                TensorOp::TiledCopy | TensorOp::MmaAtom | TensorOp::TiledMma =>
                    return self.cute_intrinsic(module, call, op, &ids),
                TensorOp::View | TensorOp::ViewTile
                    if self.simt != simt::Context::Host && call.arguments.iter().any(|a| a.access == crate::parser::Access::Mut) =>
                    return self.cute_intrinsic(module, call, op, &ids),
                TensorOp::ViewCopy => return self.copy_view(module, call, &ids, names),
                TensorOp::CudaCapture(..) | TensorOp::CudaReplay | TensorOp::CudaRebind => {
                    return self.cuda_graph(module, call, op, &ids, names);
                }
                TensorOp::ParallelIndex
                | TensorOp::GlobalIdx(_)
                | TensorOp::SimtWiden
                | TensorOp::SimtRound(_)
                | TensorOp::ThreadIdx(_)
                | TensorOp::BlockIdx(_)
                | TensorOp::BlockDim(_)
                | TensorOp::Shared(..)
                | TensorOp::Barrier
                | TensorOp::CopyAsync
                | TensorOp::CommitGroup
                | TensorOp::WaitGroup(_)
                | TensorOp::MBarrier(_)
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
                | TensorOp::SimtMin => {
                    return self.simt_intrinsic(module, call, op, &ids);
                }
                TensorOp::TileMath(_)
                | TensorOp::TileLoad
                | TensorOp::TileBroadcast(_)
                | TensorOp::TileBlockScale(_)
                | TensorOp::TileDropout(_)
                | TensorOp::TileGather(_)
                | TensorOp::TileScatterSum(_)
                | TensorOp::TileHistogram
                | TensorOp::TileLastIndex
                | TensorOp::TileIndices
                | TensorOp::TileScatter(_)
                | TensorOp::TileStore
                | TensorOp::TileId
                | TensorOp::TilePermute
                | TensorOp::TileReduce(..)
                | TensorOp::TileProduct(..) => {
                    return self.tile_instruction(module, call, op, ids, names);
                }
                _ => (),
            }
        }
        if matches!(
            target,
            Some(Target::Builtin(_) | Target::Item(Item::Struct(..)))
        ) {
            call.check_read_arguments()?;
        }
        let op = match target {
            Some(Target::Item(Item::RefinementCheck(m, i))) => {
                call.check_read_arguments()?;
                if project.modules[m].file.structs[i].nat_bound().is_some() {
                    return self.construct_finite(module, (m, i), call, &ids, names, true);
                }
                let (record, value) = self.refinement_input(module, m, i, call, &ids)?;
                return self.try_refinement(module, record, value, pos);
            }
            Some(Target::Item(Item::ArenaNew(id))) => {
                let [element] = call.types else {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "Arena::new requires an element type",
                    ));
                };
                bind_arguments(name, &[], arguments, &ids, pos)?;
                let item = project.bound_type(
                    module,
                    element,
                    &self.type_arguments,
                    self.imports(),
                    pos,
                )?;
                let alias = project
                    .rust
                    .dependency_alias(id)
                    .expect("resolved arena crate");
                let arena = crate::value::RecordType::arena(alias, item.box_key());
                return self.push(
                    module,
                    Instruction::Apply(Operator::ArenaNew(arena), vec![]),
                    pos,
                );
            }
            Some(Target::Item(Item::RustFunction(index))) => {
                let id = self.rust_call(module, index, call, &ids, names, awaited, expected)?;
                if self.steps[id].ty.owns_resources() && !self.returned_references.contains_key(&id) {
                    if self.steps[id].ty.needs_statement_cleanup() {
                        self.track_temporary(module, id, pos)?;
                    } else {
                        self.bind_owners(module, std::iter::once(id), pos)?;
                    }
                }
                return Ok(id);
            }
            Some(Target::Item(Item::Variant(m, e, tag))) => {
                if project.modules[m].file.enums[e].variants[tag].1.is_empty() {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("{name} is a unit variant, use it without parentheses"),
                    ));
                }
                return self.construct_variant(module, (m, e, tag), call, &ids);
            }
            Some(Target::Item(Item::Struct(owner, index))) => {
                project.check_public_fields(module, owner, index, None, pos)?;
                let decl = &project.modules[owner].file.structs[index];
                if decl.nat_bound().is_some() {
                    return self.construct_finite(module, (owner, index), call, &ids, names, false);
                }
                if decl.refinement.is_some() {
                    let (record, value) =
                        self.refinement_input(module, owner, index, call, &ids)?;
                    return self.refine(module, record, value, names, pos);
                }
                if decl.proof_field.is_some() {
                    return Err(Diagnostic::new(
                        "ProofError",
                        pos,
                        "proof fields require direct construction",
                    ));
                }
                let fields: Vec<_> = decl.fields.iter().map(|f| f.0.as_str()).collect();
                if decl.positional && arguments.iter().any(|a| a.label.is_some()) {
                    return Err(Diagnostic::new(
                        "ArgumentError",
                        pos,
                        format!("{name} expects positional fields"),
                    ));
                }
                if !decl.positional && arguments.iter().any(|a| a.label.is_none()) {
                    return Err(Diagnostic::new(
                        "ArgumentError",
                        pos,
                        format!("{name} expects named fields"),
                    ));
                }
                let mut ids = bind_arguments(name, &fields, arguments, &ids, pos)?;
                let args = self.constructor_arguments(
                    module,
                    call,
                    &decl.parameters,
                    decl.fields.iter().map(|f| &f.1),
                    &ids,
                )?;
                let record = project.record_type(owner, index, args, &mut vec![])?;
                for (field, id) in record.0.fields.iter().zip(&mut ids) {
                    if self.steps[*id].static_text
                        && matches!(&field.ty, Ty::Struct(view) if view.is_borrow() && view.0.arguments[0] == Ty::String)
                    {
                        self.static_borrows.push((*id, module, pos));
                        *id = self.push(module, Instruction::Apply(Operator::BorrowStr, vec![*id]), pos)?;
                    }
                    self.require_type(Some(field.ty.clone()), *id, pos, &field.name)?;
                }
                return self.push(
                    module,
                    Instruction::Apply(
                        Operator::Construct(
                            match self.resolve_inference(&Ty::Struct(record), pos)? {
                                Ty::Struct(r) => r,
                                _ => unreachable!(),
                            },
                        ),
                        ids,
                    ),
                    pos,
                );
            }
            Some(Target::Item(Item::Inherent(id))) => {
                return self.call_function(module, id, None, call, ids, names);
            }
            Some(Target::Item(Item::Function(owner, index))) => {
                return self.call_function(
                    module,
                    FunctionId::Free(owner, index),
                    None,
                    call,
                    ids,
                    names,
                );
            }
            Some(Target::Item(Item::TraitMethod(id, slot))) => {
                return self.dispatch(module, call, ids, Some((id, slot)), None, names);
            }
            Some(Target::Item(Item::Predicate(..) | Item::Relation(..))) => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("{name} produces a proposition (Prop), expected a runtime value or bool"),
                ));
            }
            Some(Target::Item(Item::Proof(..) | Item::ProofImport(_) | Item::ProofConstructor(..) | Item::Lemma(..))) => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("{name} is a proof and cannot be called at runtime"),
                ));
            }
            Some(Target::Item(Item::Template(..))) => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("call {name}! with macro brackets"),
                ));
            }
            Some(Target::Item(Item::Constant(..))) => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("{name} is a constant"),
                ));
            }
            Some(Target::Item(Item::Type(t @ (NativeType::HashMap | NativeType::HashSet)))) => {
                let count = if t == NativeType::HashMap { 2 } else { 1 };
                if !ids.is_empty() || explicit.len() != count {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("{name} expects {count} type arguments and no values"),
                    ));
                }
                let args = explicit
                    .iter()
                    .map(|t| project.bound_type(module, t, &self.type_arguments, imports, pos))
                    .collect::<Result<Vec<_>, _>>()?;
                let op = HashOp::New(HashType(args));
                return self.push(module, Instruction::Apply(Operator::Hash(op), vec![]), pos);
            }
            Some(Target::Item(Item::Type(_) | Item::TypeAlias(..) | Item::Trait(_) | Item::Enum(..))) => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("{name} is a type"),
                ));
            }
            Some(Target::Item(Item::Module(_) | Item::RustCrate(_))) => {
                return Err(Diagnostic::new(
                    "ModuleError",
                    pos,
                    format!("{name} is a module"),
                ));
            }
            Some(Target::Item(Item::RustDeclaration(_))) => return Err(Diagnostic::new("TypeError", pos, format!("{name} is a Rust declaration and cannot be called as a function"))),
            #[cfg(feature = "compiler")]
            Some(Target::Builtin(Operator::Tensor(op))) => {
                return self.tensor_call(module, call, op, ids, names);
            }
            Some(Target::Builtin(op)) => op,
            Some(Target::Item(Item::Primitive(..))) => unreachable!("resolved primitive"),
            None if name == "next" => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "use it.next() or Iterator::next(mut it) to advance an iterator",
                ));
            }
            None => return self.dispatch(module, call, ids, None, None, names),
        };
        if let Operator::Thread(
            op @ (crate::value::ThreadOp::Collect(..)
            | crate::value::ThreadOp::Reduce(..)
            | crate::value::ThreadOp::Fork(..)
            | crate::value::ThreadOp::Apply),
        ) = &op
        {
            return self.parallel_call(module, op, call, &ids, names);
        }
        if matches!(op, Operator::Thread(crate::value::ThreadOp::Spawn(..))) {
            return self.spawn_thread(module, call, &ids, names);
        }
        // Both c() and the list form of vec![] reach this builtin. Defer
        // choosing their element type until the caller supplies a constraint.
        if op == Operator::Vector && ids.is_empty() && explicit.is_empty() {
            let id = self.push(module, Instruction::Literal(Value::Null), pos)?;
            self.steps[id].empty_group = Some(self.empty_groups.len());
            self.empty_groups.push(vec![id]);
            return Ok(id);
        }
        if !explicit.is_empty() {
            if op != Operator::Vector {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("{name} has no type parameters"),
                ));
            }
            let [element] = explicit else {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!(
                        "{name} expects one element type, received {}",
                        explicit.len()
                    ),
                ));
            };
            let ty = project.bound_type(module, element, &self.type_arguments, imports, pos)?;
            let el = ty.element().ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("unsupported vector element type {ty:?}"),
                )
            })?;
            for &id in &ids {
                self.require_type(Some(ty.clone()), id, pos, name)?;
            }
            if ids.is_empty() {
                return self.push(
                    module,
                    Instruction::Literal(Value::Vector(el, Values(vec![]))),
                    pos,
                );
            }
        }
        if matches!(op, Operator::Hash(HashOp::Put | HashOp::Remove))
            && !matches!(ids.first().map(|&i| &self.steps[i].ty),Some(Ty::Hash(t)) if t.value().is_none())
        {
            return Err(Diagnostic::new("TypeError", pos, "expected a HashSet"));
        }
        if let Some(named) = arguments.iter().find_map(|a| a.label) {
            use Operator::*;
            let parameters: &[&str] = match op {
                Nchar if arguments.len() <= 2 => &["x", "type"][..arguments.len()],
                Io(crate::value::IoOp::ReadLines, _) if arguments.len() <= 2 => {
                    &["con", "warn"][..arguments.len()]
                }
                FormatFixed => &["x", "digits"],
                ParseInt | ParseFloat => &["text"],
                CheckedF64 | CheckedI64 | CheckedU8 | CheckedLength | BitNot => &["x"],
                FromUtf8 => &["bytes"],
                BitAnd | BitOr | BitXor => &["a", "b"],
                ShiftLeft | ShiftRight => &["a", "n"],
                _ => {
                    return Err(Diagnostic::new(
                        "ArgumentError",
                        pos,
                        format!("{name}: unknown argument {named}"),
                    ));
                }
            };
            ids = bind_arguments(name, parameters, arguments, &ids, pos)?;
        }
        // The text operators share one storage type. Reflect the source
        // literal as the same shared view returned by String::as_str().
        if op == Operator::TypeOf
            && let [id] = ids[..]
            && self.steps[id].static_text
        {
            ids[0] = self.push(
                module,
                Instruction::Apply(Operator::BorrowStr, vec![id]),
                pos,
            )?;
        }
        let op = if matches!(op, Operator::StringRange(Ty::Null)) {
            Operator::StringRange(Ty::Enum(self.option_of(
                Ty::Struct(crate::value::RecordType::borrowed(Ty::String)),
                pos,
            )?))
        } else if matches!(op, Operator::SliceFirst(_)) {
            let [xs] = ids.as_slice() else {
                return Err(Diagnostic::new("ArgumentError", pos, "first expects one vector"));
            };
            let item = self.steps[*xs].ty.vector_element()
                .ok_or_else(|| Diagnostic::new("TypeError", pos, "first expects a vector"))?;
            if self.steps[*xs].empty_group.is_some() {
                return Err(self.steps[*xs].unknown_element());
            }
            Operator::SliceFirst(Ty::Enum(self.option_of(Ty::Struct(crate::value::RecordType::borrowed(item)), pos)?))
        } else {
            op
        };
        if matches!(
            op,
            Operator::BorrowStr | Operator::StringRange(_) | Operator::SliceFirst(_)
        ) {
            let result = self.push(module, Instruction::Apply(op, ids.clone()), pos)?;
            self.track_native_loans(
                module,
                result,
                &[(ids[0], call.places.first().and_then(Option::as_ref), false)],
                names,
                pos,
            )?;
            return Ok(result);
        }
        self.push(module, Instruction::Apply(op, ids), pos)
    }

    // At a call site the declared contract also applies to errors the current
    // implementation happens never to raise. Unannotated wrappers infer it.
    fn check_call_effects(
        &mut self,
        name: &str,
        raised: Option<&crate::value::ErrorSet>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if let (Some(collected), Some(raised)) = (&mut self.declared_effects, raised) {
            collected.extend(raised.0.iter().cloned());
        }
        if let Some(raised) = raised
            && let Some(frame) = self.calls.iter().rev().find(|f| f.allowed.is_some())
        {
            let allowed = &frame.allowed.as_ref().unwrap().0;
            let missing: Vec<_> = raised
                .0
                .iter()
                .filter(|e| !allowed.contains(e))
                .map(String::as_str)
                .collect();
            if !missing.is_empty() {
                let caller = frame
                    .function
                    .map(|id| self.project.function(id).1.name)
                    .unwrap_or("closure");
                return Err(Diagnostic::new(
                    "EffectError",
                    pos,
                    format!(
                        "{caller} may raise undeclared {} by calling {name}",
                        missing.join(" | ")
                    ),
                ));
            }
        }
        Ok(())
    }

    fn inferred_effects(&mut self) -> Result<ErrorSet, Diagnostic> {
        let mut errors = self
            .declared_effects
            .take()
            .expect("collecting callable effects");
        self.visit_effects(0, |kind, _| {
            errors.insert(kind.into());
            Ok(())
        })?;
        Ok(ErrorSet(errors.into_iter().collect()))
    }

    fn check_effects(
        &self,
        start: usize,
        allowed: &[String],
        name: &str,
    ) -> Result<(), Diagnostic> {
        self.visit_effects(start, |kind, step| {
            if allowed.iter().any(|e| e == kind) {
                Ok(())
            } else {
                Err(Diagnostic::new(
                    "EffectError",
                    step.pos,
                    format!("{name} may raise undeclared {kind}"),
                )
                .in_file(&step.source))
            }
        })
    }

    fn visit_effects(
        &self,
        start: usize,
        mut visit: impl FnMut(&str, &Step) -> Result<(), Diagnostic>,
    ) -> Result<(), Diagnostic> {
        use Operator::*;
        for step in &self.steps[start..] {
            if step.proven_safe
                || matches!(
                    step.refinement,
                    Some(RefinementFact::FiniteConversion | RefinementFact::VerifiedIndex)
                )
            {
                continue;
            }
            if let Instruction::RustCall(f, ids) = &step.instruction
                && f.signature.as_ref().is_ok_and(|s| {
                    s.inputs.iter().zip(ids).any(|((_, t), &id)| {
                        matches!(t, crate::rust_crates::RustType::Array(..))
                            && self.steps[id].ty.array_parts().is_none()
                    })
                })
            {
                visit("ShapeError", step)?;
            }
            if let Instruction::RustCall(f, args) = &step.instruction && f.thread==Some(crate::rust_crates::RustThread::Join)
                && let Ty::Struct(handle)=&self.steps[args[0]].ty && let Ty::Errors(errors)=&handle.0.arguments[1] {
                for kind in &errors.0 { visit(kind,step)?; }
            }
            if let Instruction::RustCall(f, _) = &step.instruction && let Some((_, errors)) = &f.callback {
                for kind in &errors.0 { visit(kind, step)?; }
            }
            let Instruction::Apply(op, args) = &step.instruction else {
                continue;
            };
            let mut require = |kind| visit(kind, step);
            let mut check_promotions = |args: &[usize]| -> Result<(), Diagnostic> {
                for &id in args {
                    if self.steps[id].ty == Ty::I64 {
                        if let Some(&Value::I64(n)) = self.literal_since(id, start)
                            && i128::from(n) == (n as f64) as i128
                        {
                            continue;
                        }
                        require("PrecisionLossError")?;
                    }
                }
                Ok(())
            };
            match op {
                Await => {
                    if let Ty::Future(f) = &self.steps[args[0]].ty {
                        for kind in &f.0.errors.0 {
                            require(kind)?;
                        }
                    }
                }
                Call(function) => {
                    for kind in &function.errors.0 {
                        require(kind)?;
                    }
                }
                Thread(
                    crate::value::ThreadOp::Collect(_, _, errors)
                    | crate::value::ThreadOp::Reduce(_, _, _, errors)
                    | crate::value::ThreadOp::Fork(_, _, _, _, errors),
                ) => {
                    require("ThreadError")?;
                    for kind in &errors.0 {
                        require(kind)?;
                    }
                }
                Thread(
                    crate::value::ThreadOp::Spawn(..) | crate::value::ThreadOp::ScopedSpawn(..),
                ) => require("ThreadError")?,
                Thread(crate::value::ThreadOp::ScopeWait(e)) => {
                    for kind in &e.0 {
                        require(kind)?;
                    }
                    require("ThreadError")?;
                }
                Thread(crate::value::ThreadOp::ScopeMerge(_)) => require("ShapeError")?,
                Thread(crate::value::ThreadOp::Join(_)) => {
                    if let Ty::Struct(s) = &self.steps[args[0]].ty
                        && let Ty::Errors(errors) = &s.0.arguments[1]
                    {
                        for kind in &errors.0 {
                            require(kind)?;
                        }
                    }
                    require("ThreadError")?;
                }
                Regex(RegexOp::Compile) => require("RegexError")?,
                Big(op) => {
                    if let Some(kind) = op.error() {
                        require(kind)?;
                    }
                }
                Io(op, _) => {
                    if let Some(kind) = op.error_kind() {
                        require(kind)?;
                    }
                }
                Add | Sub | Mul | Neg if step.ty.integer_bits().is_some() => {
                    require("OverflowError")?
                }
                Div | Rem if step.ty.unsigned_bits().is_some() => {
                    if !matches!(self.literal_since(args[1], start),
                        Some(n) if n.unsigned().is_some_and(|x| x != 0))
                    {
                        require("DivisionByZeroError")?;
                    }
                }
                Div | Rem if step.ty == Ty::I64 => {
                    if !step.nonzero_divisor() {
                        require("DivisionByZeroError")?;
                    }
                    require("OverflowError")?;
                }
                ShiftLeft | ShiftRight => require("OverflowError")?,
                CheckedF64 => check_promotions(args)?,
                CheckedI64 if matches!(self.steps[args[0]].ty, Ty::F64 | Ty::Usize) => {
                    require("PrecisionLossError")?
                }
                CheckedU8 if self.steps[args[0]].ty == Ty::I64 => require("OverflowError")?,
                FromUtf8 => require("Utf8Error")?,
                ParseInt | ParseFloat => require("ParseError")?,
                FormatFixed => require("ArgumentError")?,
                Add | Sub | Mul | Div if args.iter().any(|&id| self.steps[id].ty == Ty::F64) => {
                    check_promotions(args)?
                }
                Assert | AssertEq | AssertNe => require("AssertionError")?,
                AssertAbsDiffEq | AssertRelativeEq | AssertUlpsEq => {
                    check_promotions(if *op == AssertUlpsEq {
                        &args[..2]
                    } else {
                        args
                    })?;
                    require("AssertionError")?;
                }
                Index if self.steps[args[1]].ty == Ty::Vector(Element::Bool) => {
                    require("ShapeError")?
                }
                Index | Slice => require("IndexError")?,
                SetRange => require("ShapeError")?,
                Eq | Ne | Lt | Le | Gt | Ge
                    if args.iter().all(|&id| {
                        self.steps[id].empty_group.is_some()
                            || matches!(self.steps[id].ty, Ty::Vector(_))
                    }) =>
                {
                    require("ShapeError")?
                }
                Filled(_) | Repeat | CheckedLength => require("LengthError")?,
                Nchar
                    if args.len() == 2
                        && !matches!(&self.original(args[1]).instruction,
                    Instruction::Literal(Value::String(mode)) if matches!(mode.as_str(), "chars" | "bytes")) =>
                {
                    require("ArgumentError")?
                }
                Print => require("IoError")?,
                _ => {}
            }
        }
        Ok(())
    }
}
