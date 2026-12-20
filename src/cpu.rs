mod aggregates;
mod arithmetic;
mod invoke;
mod vectors;
mod word_maps;

use crate::diagnostic::{Diagnostic, Position};
use crate::dialect::{
    ApplyOp, CondOp, ConstantOp, JumpOp, PanicOp, ReturnOp, Unit, WordOp, value_type,
};
use crate::runtime;
use crate::snapshots::Snapshots;
use crate::value::{Element, HashOp, Operator, Ty, Value as AirValue};
use melior::{
    Context,
    dialect::{DialectHandle, arith, cf, func, llvm},
    ir::{
        Attribute, Block, BlockRef, Identifier, Location, Module, Operation, Region, RegionLike,
        Type, Value,
        attribute::{
            DenseI32ArrayAttribute, FlatSymbolRefAttribute, FloatAttribute, IntegerAttribute,
            StringAttribute, TypeAttribute,
        },
        block::BlockLike,
        operation::{OperationBuilder, OperationLike, OperationPrintingFlags},
        r#type::{FunctionType, IntegerType},
    },
    pass::{PassManager, conversion},
};
use pliron::{
    builtin::{op_interfaces::OneRegionInterface, type_interfaces::FunctionTypeInterface},
    graph::traversals::region::topological_order,
    linked_list::ContainsLinkedList,
    op::Op,
    operation::Operation as PlironOp,
    printable::Printable,
    r#type::{Typed, TypedHandle},
};
use runtime::{CallSite, Data, Kernel};
use std::collections::HashMap;

fn native_location<'c>(
    ctx: &'c Context,
    ir: &pliron::context::Context,
    loc: &pliron::location::Location,
) -> Option<(Location<'c>, String, Position)> {
    use pliron::location::{Location as SourceLocation, Source};
    match loc {
        SourceLocation::SrcPos {
            src: Source::File(file),
            pos,
        } => {
            let path = pliron::uniqued_any::get(ir, *file)
                .to_string_lossy()
                .into_owned();
            let pos = Position {
                line: pos.line as usize,
                column: pos.column as usize,
            };
            Some((Location::new(ctx, &path, pos.line, pos.column), path, pos))
        }
        SourceLocation::CallSite { callee, caller } => {
            let (loc, file, pos) = native_location(ctx, ir, callee)?;
            let (caller, _, _) = native_location(ctx, ir, caller)?;
            Some((Location::call_site(loc, caller), file, pos))
        }
        _ => None,
    }
}

impl Snapshots {
    fn mlir(&self, ext: &str, module: &Module) -> Result<(), Diagnostic> {
        self.write(ext, || {
            module
                .as_operation()
                .to_string_with_flags(OperationPrintingFlags::new().enable_debug_info(true, false))
                .map_err(Diagnostic::compiler)
        })
    }
}

pub fn execute(
    unit: &Unit,
    source: &str,
    snapshots: &Snapshots,
    host: runtime::Host<'_>,
) -> Result<Vec<AirValue>, Diagnostic> {
    with_llvm_module(unit, source, snapshots, runtime::ENTRY, |executable| {
        let engine = invoke::Engine::new(&executable.module, executable.workers)?;
        invoke::invoke(
            &engine,
            &executable.outputs,
            executable.data,
            &executable.errors,
            &[],
            host,
        )
    })
}

pub(crate) struct JitWorkload {
    engine: invoke::Engine,
    data: Data,
    outputs: Vec<Ty>,
    errors: Vec<Diagnostic>,
}

impl JitWorkload {
    pub fn compile(unit: &Unit, source: &str) -> Result<Self, Diagnostic> {
        with_llvm_module(
            unit,
            source,
            &Snapshots::default(),
            runtime::ENTRY,
            |executable| {
                let engine = invoke::Engine::new(&executable.module, executable.workers)?;
                // Symbol lookup materializes the machine code before build timing stops.
                engine.materialize()?;
                Ok(Self {
                    engine,
                    data: executable.data,
                    outputs: executable.outputs,
                    errors: executable.errors,
                })
            },
        )
    }

    pub fn call(&self, n: i64) -> Result<i64, Diagnostic> {
        let values = invoke::invoke(
            &self.engine,
            &self.outputs,
            self.data.clone(),
            &self.errors,
            &[n as u64],
            runtime::Host {
                process: &mut runtime::Process::default(),
                input: None,
                output: &mut std::io::stdout(),
                error: &mut std::io::stderr(),
            },
        )?;
        match values.as_slice() {
            [AirValue::I64(value)] => Ok(*value),
            [AirValue::Variant(e, 0, items)] if e.0.name == "Result" => match items.0.as_slice() {
                [AirValue::I64(value)] => Ok(*value),
                _ => Err(Diagnostic::compiler("benchmark must return i64")),
            },
            [AirValue::Variant(e, 1, items)] if e.0.name == "Result" => Err(Diagnostic::compiler(
                format!("benchmark returned Err({})", items.0[0]),
            )),
            _ => Err(Diagnostic::compiler("benchmark must return i64")),
        }
    }
}

struct Executable<'c> {
    workers: usize,
    module: Module<'c>,
    outputs: Vec<Ty>,
    data: Data,
    errors: Vec<Diagnostic>,
}

fn with_llvm_module<T>(
    unit: &Unit,
    source: &str,
    snapshots: &Snapshots,
    entry_name: &str,
    finish: impl FnOnce(Executable<'_>) -> Result<T, Diagnostic>,
) -> Result<T, Diagnostic> {
    snapshots.write("pliron", || {
        Ok(unit.module.get_operation().disp(&unit.ctx).to_string())
    })?;
    // Keep unused dialects out of the static link. ExecutionEngine registers
    // the builtin and LLVM translations when it creates the JIT.
    let ctx = Context::new_with_threading(false);
    for dialect in [
        DialectHandle::arith(),
        DialectHandle::cf(),
        DialectHandle::func(),
        DialectHandle::llvm(),
    ] {
        dialect.load_dialect(&ctx);
    }
    let mut executable = lower(&ctx, unit, source, entry_name)?;
    if !executable.module.as_operation().verify() {
        return Err(Diagnostic::compiler("MLIR verification failed"));
    }
    snapshots.mlir("mlir", &executable.module)?;
    snapshots.mlir("cpu.mlir", &executable.module)?;
    let passes = PassManager::new(&ctx);
    passes.add_pass(conversion::create_func_to_llvm());
    passes.add_pass(conversion::create_arith_to_llvm());
    passes.add_pass(conversion::create_control_flow_to_llvm());
    passes.add_pass(conversion::create_reconcile_unrealized_casts());
    passes
        .run(&mut executable.module)
        .map_err(Diagnostic::compiler)?;
    finish(executable)
}

#[derive(Clone, Copy)]
struct Operand<'c, 'r> {
    ty: &'r Ty,
    value: Value<'c, 'r>,
}

struct Builder<'c, 'r> {
    ctx: &'c Context,
    region: &'r Region<'c>,
    block: BlockRef<'c, 'r>,
    failure: Option<BlockRef<'c, 'r>>,
    frame: Value<'c, 'r>,
    scratch: Value<'c, 'r>,
    loc: Location<'c>,
    pos: Position,
    source: String,
    in_body: bool,
    data: &'r mut Data,
    errors: &'r mut Vec<Diagnostic>,
    may_grow_vectors: bool,
    function_prefix: &'r str,
}

impl<'c, 'r> Builder<'c, 'r> {
    fn pointer(&self) -> Type<'c> {
        llvm::r#type::pointer(self.ctx, 0)
    }

    fn int(&self, width: u32) -> Type<'c> {
        IntegerType::new(self.ctx, width).into()
    }

    fn emit(&self, op: Operation<'c>) -> Value<'c, 'r> {
        self.block
            .append_operation(op)
            .result(0)
            .expect("scalar operation has a result")
            .into()
    }

    fn load(&self, address: Value<'c, 'r>, ty: Type<'c>) -> Value<'c, 'r> {
        self.emit(llvm::load(
            self.ctx,
            address,
            ty,
            self.loc,
            Default::default(),
        ))
    }

    fn integer(&self, value: i64, width: u32) -> Value<'c, 'r> {
        self.emit(arith::constant(
            self.ctx,
            IntegerAttribute::new(self.int(width), value).into(),
            self.loc,
        ))
    }

    fn constant(&mut self, value: &AirValue) -> Value<'c, 'r> {
        match value {
            AirValue::Usize(n) => self.integer(*n as i64, 64),
            AirValue::I64(n) => self.integer(*n, 64),
            AirValue::I32(n) => self.integer(i64::from(*n), 64),
            AirValue::U8(n) => self.integer(i64::from(*n), 64),
            AirValue::F64(bits) => self.emit(arith::constant(
                self.ctx,
                FloatAttribute::new(self.ctx, Type::float64(self.ctx), f64::from_bits(*bits))
                    .into(),
                self.loc,
            )),
            AirValue::Bool(b) => self.integer(i64::from(*b), 1),
            AirValue::Struct(_, items) | AirValue::Closure(_, items) => {
                let fields = items.0.iter().map(|v| self.constant(v)).collect::<Vec<_>>();
                self.record(&value.ty(), &fields)
            }
            AirValue::Variant(_, _, items) => {
                let ty = value.ty();
                let mut bits = vec![];
                if let AirValue::Variant(_, tag, _) = value {
                    bits.push(*tag as u64);
                }
                bits.extend(items.0.iter().map(|v| self.data.heap.encode(v)));
                let words = bits
                    .iter()
                    .map(|&w| self.integer(w as i64, 64))
                    .collect::<Vec<_>>();
                self.aggregate(&ty, &words)
            }
            AirValue::Vector(..) | AirValue::ByteView(..) | AirValue::SharedView(_) => {
                let handle = self.data.heap.encode(value);
                self.open_vector(self.integer(handle as i64, 64))
            }
            other => {
                let bits = self.data.heap.encode(other);
                self.integer(bits as i64, 64)
            }
        }
    }

    fn tag(&mut self, ty: &Ty) -> Value<'c, 'r> {
        let id = self.data.heap.type_id(ty);
        self.integer(id as i64, 64)
    }

    fn call(&self, symbol: &str, args: &[Value<'c, 'r>], result: Type<'c>) -> Value<'c, 'r> {
        self.emit(func::call(
            self.ctx,
            FlatSymbolRefAttribute::new(self.ctx, symbol),
            args,
            &[result],
            self.loc,
        ))
    }

    /// Status zero is success. Each failing instruction returns its own diagnostic index.
    fn guard(&mut self, ok: Value<'c, 'r>, kind: &'static str, message: &'static str) {
        self.guard_with_detail(ok, kind, message, None);
    }

    fn guard_with_detail(
        &mut self,
        ok: Value<'c, 'r>,
        kind: &'static str,
        message: &'static str,
        detail: Option<Operation<'c>>,
    ) {
        let mut error = Diagnostic::new(kind, self.pos, message).in_file(&self.source);
        error.test_body_error = self.in_body;
        self.errors.push(error);
        let status = self.integer(self.errors.len() as i64, 64);
        self.branch_on_status(ok, status, detail);
    }

    fn branch_on_status(
        &mut self,
        ok: Value<'c, 'r>,
        status: Value<'c, 'r>,
        detail: Option<Operation<'c>>,
    ) {
        let next = self.region.append_block(Block::new(&[], &[]).unwrap());
        let failure = match (self.failure, detail) {
            (Some(block), None) => block,
            (_, detail) => {
                let block = self
                    .region
                    .append_block(Block::new(&[self.int(64)], &[self.loc]).unwrap());
                if let Some(operation) = detail {
                    block.append_operation(operation);
                } else {
                    self.failure = Some(block);
                }
                block.append_operation(func::r#return(
                    &[block.argument(0).unwrap().into()],
                    self.loc,
                ));
                block
            }
        };
        // SAFETY: both successor blocks belong to the same function region as
        // the branch and stay attached until that region and its operations drop.
        let branch =
            unsafe { cf::cond_br(self.ctx, ok, &next, &failure, &[], &[status], self.loc) };
        self.block.append_operation(branch);
        self.block = next;
    }

    fn word_slot(&self, index: usize) -> Value<'c, 'r> {
        if index == 0 {
            return self.scratch;
        }
        self.emit(llvm::get_element_ptr(
            self.ctx,
            self.scratch,
            DenseI32ArrayAttribute::new(self.ctx, &[index as i32]),
            self.int(64),
            llvm::r#type::pointer(self.ctx, 0),
            self.loc,
        ))
    }

    fn collection(
        &mut self,
        kernel: Kernel,
        inputs: &[Operand<'c, 'r>],
        result: &Ty,
    ) -> Value<'c, 'r> {
        let words = inputs.iter().map(|&v| self.bits(v)).collect::<Vec<_>>();
        let bits = self.collection_words(kernel, &words);
        self.decode_word(result, bits)
    }

    fn collection_words(&mut self, kernel: Kernel, words: &[Value<'c, 'r>]) -> Value<'c, 'r> {
        let word = self.int(64);
        for (i, &v) in words.iter().enumerate() {
            self.block.append_operation(llvm::store(
                self.ctx,
                v,
                self.word_slot(i),
                self.loc,
                Default::default(),
            ));
        }
        let arity = words.len();
        let kind = kernel.error_kind(arity);
        let site = self.integer(self.data.sites.len() as i64, 64);
        self.data.sites.push(CallSite { kernel, arity });
        let status = self.call(runtime::COLLECTION, &[self.frame, site, self.scratch], word);
        if let Some(kind) = kind {
            let ok = self.emit(arith::trunci(status, self.int(1), self.loc));
            self.guard(ok, kind, "collection operation failed");
        }
        self.emit(llvm::load(
            self.ctx,
            self.scratch,
            word,
            self.loc,
            Default::default(),
        ))
    }

    fn apply(
        &mut self,
        op: Operator,
        inputs: &[Operand<'c, 'r>],
        result: &Ty,
        proven_safe: bool,
    ) -> Value<'c, 'r> {
        use Operator::*;
        if proven_safe {
            let a = inputs[0].value;
            return match op {
                Slice => self.slice_in_bounds(a, inputs[1].value, inputs[2].value),
                Index => self.load_element(a, inputs[1].value, result),
                Add => self.emit(arith::addi(a, inputs[1].value, self.loc)),
                Sub => self.emit(arith::subi(a, inputs[1].value, self.loc)),
                Mul => self.emit(arith::muli(a, inputs[1].value, self.loc)),
                Div if *result == Ty::Usize => {
                    self.emit(arith::divui(a, inputs[1].value, self.loc))
                }
                Div => self.emit(arith::divsi(a, inputs[1].value, self.loc)),
                Rem if *result == Ty::Usize => {
                    self.emit(arith::remui(a, inputs[1].value, self.loc))
                }
                Rem => self.emit(arith::remsi(a, inputs[1].value, self.loc)),
                ShiftLeft => self.emit(arith::shli(a, inputs[1].value, self.loc)),
                ShiftRight => self.emit(arith::shrsi(a, inputs[1].value, self.loc)),
                Neg => self.emit(arith::subi(self.integer(0, 64), a, self.loc)),
                _ => unreachable!("checked range proof"),
            };
        }
        let kernel = match &op {
            Call(function) => {
                let mut args = vec![self.frame, self.scratch];
                args.extend(inputs.iter().map(|operand| self.bits(*operand)));
                let status = self.call(
                    &format!("{}_fn_{}", self.function_prefix, function.index),
                    &args,
                    self.int(64),
                );
                let ok = self.emit(arith::cmpi(
                    self.ctx,
                    arith::CmpiPredicate::Eq,
                    status,
                    self.integer(0, 64),
                    self.loc,
                ));
                self.branch_on_status(ok, status, None);
                let bits = self.load(self.scratch, self.int(64));
                return self.decode_word(result, bits);
            }
            Thread(op) => Some(Kernel::Thread(
                op.clone(),
                inputs.iter().map(|v| v.ty.clone()).collect(),
            )),
            Regex(op) => Some(Kernel::Regex(*op)),
            Char(op) => Some(Kernel::Char(*op)),
            Big(op) => Some(Kernel::Big(*op)),
            Nat(op) => Some(Kernel::Nat(*op)),
            CloneBox(op) => Some(Kernel::CloneBox(
                op.clone(),
                inputs.last().unwrap().ty.clone(),
            )),
            BoxNew(scope) => Some(Kernel::BoxNew(*scope, inputs[0].ty.clone())),
            BoxTag => {
                let Ty::Struct(record) = inputs[0].ty else { unreachable!() };
                Some(Kernel::BoxTag(record.box_payloads().to_vec()))
            }
            BoxRead(ty) if matches!(inputs[0].ty, Ty::Struct(s) if s.box_payloads().len() > 1) =>
                Some(Kernel::BoxCase(ty.box_key())),
            BoxRead(_) => Some(Kernel::BoxRead),
            BoxTake(_, scope) => Some(Kernel::BoxTake(*scope)),
            BoxWrite => Some(Kernel::BoxWrite(inputs[1].ty.clone())),
            SliceSlot(_) => Some(Kernel::SliceSlot),
            SliceFirst(_) => Some(Kernel::SliceFirst),
            StringRange(_) => Some(Kernel::StringRange),
            BorrowStr => {
                // Ref also has map-source and revision slots. String views use
                // compile-time loans, so only the payload is read.
                let source = self.constant(&AirValue::String("".into()));
                return self.record(result, &[inputs[0].value, source, self.integer(0, 64)]);
            }
            CopyBorrowed => return self.field(inputs[0].value, 0, result),
            Hash(op) => Some(Kernel::Hash(
                op.clone(),
                inputs.get(if matches!(op, crate::value::HashOp::Bytes) { 0 } else { 1 }).map(|v| v.ty.clone()),
            )),
            Length if matches!(inputs[0].ty, Ty::Hash(_)) => {
                Some(Kernel::Hash(crate::value::HashOp::Len, None))
            }
            Io(op, scope) => Some(Kernel::Io(*op, *scope)),
            Owners(action) => Some(Kernel::Owners(
                *action,
                inputs.iter().map(|i| i.ty.clone()).collect(),
            )),
            Construct(_) | Closure(_) => {
                return self.record(result, &inputs.iter().map(|v| v.value).collect::<Vec<_>>());
            }
            Variant(..) => {
                let mut words = Vec::new();
                if let Variant(_, tag) = &op {
                    words.push(self.integer(*tag as i64, 64));
                }
                words.extend(inputs.iter().map(|&v| self.bits(v)));
                return self.aggregate(result, &words);
            }
            Discriminant => return self.extract_word(inputs[0].value, 0),
            CheckResult { diagnostic } => {
                let Ty::Enum(layout) = inputs[0].ty else {
                    unreachable!("checked Result")
                };
                let error = layout.0.arguments[1].clone();
                let tag = self.extract_word(inputs[0].value, 0);
                let payload = self.extract_word(inputs[0].value, 1);
                let kernel = Kernel::CheckResult {
                    error,
                    diagnostic: *diagnostic,
                };
                return self.collection_words(kernel, &[tag, payload]);
            }
            Unwrap => {
                let tag = self.extract_word(inputs[0].value, 0);
                let present = self.emit(arith::cmpi(
                    self.ctx,
                    arith::CmpiPredicate::Eq,
                    tag,
                    self.integer(0, 64),
                    self.loc,
                ));
                let message = if matches!(&inputs[0].ty, Ty::Enum(e) if e.0.name == "Result") {
                    "called Result::unwrap on Err"
                } else {
                    "called Option::unwrap on None"
                };
                self.guard(present, "Panic", message);
                let word = self.extract_word(inputs[0].value, 1);
                return self.decode_word(result, word);
            }
            Payload(_, i) => {
                let word = self.extract_word(inputs[0].value, *i + 1);
                return self.decode_word(result, word);
            }
            Vector if *result == Ty::Vector(Element::U8) => Some(Kernel::PackBytes),
            Vector => Some(Kernel::Pack),
            Capture(i) => return self.field(inputs[0].value, *i, result),
            Append => return self.append_vector(inputs[0].value, inputs[1]),
            EmptyPrefix => return self.empty_prefix(inputs[0].value),
            ExtendPrefix => return self.extend_prefix(inputs[0].value, inputs[1]),
            ReserveHint => Some(Kernel::ReserveHint),
            SetElement => Some(Kernel::SetElement),
            StoreElement => return self.store_element(inputs[0].value, inputs[1].value, inputs[2]),
            SetRange => Some(Kernel::SetRange),
            Slice => return self.slice_vector(inputs[0].value, inputs[1].value, inputs[2].value),
            Field(name) => {
                let Ty::Struct(record) = inputs[0].ty else {
                    unreachable!("verified field receiver")
                };
                let index = record
                    .0
                    .fields
                    .iter()
                    .position(|f| f.name == *name)
                    .expect("verified field");
                return self.field(inputs[0].value, index, result);
            }
            Index if *inputs[1].ty == Ty::I64 => {
                return self.index_vector(inputs[0].value, inputs[1].value, result);
            }
            Index if *inputs[1].ty == Ty::Vector(Element::Bool) => Some(Kernel::Mask),
            Index => Some(Kernel::Gather),
            Eq | Ne | Lt | Le | Gt | Ge if matches!(result, Ty::Vector(_)) => {
                Some(Kernel::Compare {
                    op: op.clone(),
                    left: inputs[0].ty.clone(),
                    right: inputs[1].ty.clone(),
                })
            }
            Indices => return self.indices(self.vector_length(inputs[0].value)),
            Filled(el) => Some(Kernel::Filled(el.clone())),
            Repeat => Some(Kernel::Filled(
                inputs[0].ty.element().expect("verified element"),
            )),
            Length if matches!(inputs[0].ty, Ty::Vector(_) | Ty::ByteView) => {
                return self.vector_length(inputs[0].value);
            }
            Length => return self.integer(1, 64),
            Nchar => Some(Kernel::Nchar),
            StringLen => Some(Kernel::StringLen),
            Paste0 => Some(Kernel::Paste0(
                inputs.iter().map(|x| x.ty.clone()).collect(),
            )),
            Format(plan) => Some(Kernel::Format(
                plan.clone(),
                inputs.iter().map(|x| x.ty.clone()).collect(),
            )),
            PrintFormatted(output, plan) => Some(Kernel::PrintFormatted(
                *output,
                plan.clone(),
                inputs.iter().map(|x| x.ty.clone()).collect(),
            )),
            JoinText => Some(Kernel::JoinText),
            ParseInt => Some(Kernel::ParseInt),
            ParseUsizeParts => Some(Kernel::ParseUsizeParts),
            ParseIntParts => Some(Kernel::ParseIntParts),
            ParseFloat => Some(Kernel::ParseFloat),
            FormatFixed => Some(Kernel::FormatFixed(inputs[0].ty.clone())),
            AsBytes => Some(Kernel::AsBytes),
            CopyBytes => Some(Kernel::CopyBytes),
            FromUtf8 => Some(Kernel::FromUtf8),
            StringCmp => Some(Kernel::StringCmp),
            StartsWith => Some(Kernel::StartsWith),
            _ => None,
        };
        if let Some(kernel) = kernel {
            return self.collection(kernel, inputs, result);
        }
        let a = inputs[0];
        match op {
            ScalarCast(_) | LeadingZeros | TrailingZeros | CheckedInteger(..)
            | SaturatingInteger(_) | Await | Tensor(_) => {
                unreachable!("lowered by the Rust host backend")
            }
            ProofApp(_) | ProofSide(..) | ProofDefEq | ProofQuery(..) | ProofContext(..) => unreachable!("proof queries only run in const evaluation"),
            Call(_) => unreachable!("ordinary function call lowered above"),
            Assert => {
                self.guard(a.value, "AssertionError", "expected true, actual false");
                self.constant(&AirValue::Null)
            }
            AssertEq | AssertNe => {
                let expected = inputs[1];
                let comparison = self.compare(if op == AssertEq { Eq } else { Ne }, a, expected);
                let actual_tag = self.tag(a.ty);
                let expected_tag = self.tag(expected.ty);
                let actual_bits = self.bits(a);
                let expected_bits = self.bits(expected);
                let detail = func::call(
                    self.ctx,
                    FlatSymbolRefAttribute::new(self.ctx, runtime::REPORT_COMPARISON),
                    &[
                        self.frame,
                        actual_tag,
                        actual_bits,
                        expected_tag,
                        expected_bits,
                        self.integer(i64::from(op == AssertNe), 64),
                    ],
                    &[],
                    self.loc,
                );
                self.guard_with_detail(
                    comparison,
                    "AssertionError",
                    "comparison failed",
                    Some(detail),
                );
                self.constant(&AirValue::Null)
            }
            AssertAbsDiffEq | AssertRelativeEq | AssertUlpsEq => {
                let actual = self.promote(a);
                let expected = self.promote(inputs[1]);
                let passed = if op == AssertUlpsEq {
                    self.call(
                        runtime::CHECK_ULPS,
                        &[self.frame, actual, expected, inputs[2].value],
                        self.int(64),
                    )
                } else {
                    let zero = self.constant(&AirValue::F64(0));
                    let tolerance = self.promote(inputs[2]);
                    let (epsilon, relative) = if op == AssertAbsDiffEq {
                        (tolerance, zero)
                    } else {
                        (inputs.get(3).map_or(zero, |v| self.promote(*v)), tolerance)
                    };
                    self.call(
                        runtime::CHECK_CLOSE,
                        &[self.frame, actual, expected, epsilon, relative],
                        self.int(64),
                    )
                };
                let ok = self.emit(arith::trunci(passed, self.int(1), self.loc));
                self.guard(ok, "AssertionError", "outside tolerance");
                self.constant(&AirValue::Null)
            }
            IsNan | IsFinite if *a.ty == Ty::I64 => self.integer(i64::from(op == IsFinite), 1),
            IsNan => self.emit(arith::cmpf(
                self.ctx,
                arith::CmpfPredicate::Uno,
                a.value,
                a.value,
                self.loc,
            )),
            IsFinite => {
                let bits = self.bits(a);
                let magnitude = self.emit(arith::andi(bits, self.integer(i64::MAX, 64), self.loc));
                self.emit(arith::cmpi(
                    self.ctx,
                    arith::CmpiPredicate::Ult,
                    magnitude,
                    self.integer(f64::INFINITY.to_bits() as i64, 64),
                    self.loc,
                ))
            }
            Print => {
                let tag = self.tag(a.ty);
                let bits = self.bits(a);
                let printed = self.call(runtime::PRINT, &[self.frame, tag, bits], self.int(64));
                let ok = self.emit(arith::cmpi(
                    self.ctx,
                    arith::CmpiPredicate::Ne,
                    printed,
                    self.integer(0, 64),
                    self.loc,
                ));
                self.guard(ok, "IoError", "print failed");
                a.value
            }
            TypeName => self.constant(&AirValue::String(a.ty.r_name().into())),
            TypeOf => self.constant(&AirValue::Type(a.ty.clone())),
            AsF64 if *a.ty == Ty::Usize => self.emit(arith::uitofp(a.value, Type::float64(self.ctx), self.loc)),
            AsF64 => {
                if *a.ty != Ty::F64 {
                    self.emit(arith::sitofp(a.value, Type::float64(self.ctx), self.loc))
                } else {
                    a.value
                }
            }
            Pos | BoxErase(_) => a.value,
            CheckedF64 => self.promote(a),
            CheckedI64 => self.checked_i64(a),
            CheckedLength => {
                let fits = self.emit(arith::cmpi(
                    self.ctx,
                    arith::CmpiPredicate::Sge,
                    a.value,
                    self.integer(0, 64),
                    self.loc,
                ));
                self.guard(fits, "LengthError", "length must be nonnegative");
                a.value
            }
            CheckedU8 => {
                if *a.ty == Ty::I64 {
                    let fits = self.emit(arith::cmpi(
                        self.ctx,
                        arith::CmpiPredicate::Ule,
                        a.value,
                        self.integer(255, 64),
                        self.loc,
                    ));
                    self.guard(fits, "OverflowError", "value outside u8 range 0..255");
                }
                a.value
            }
            Sqrt | AbsF64 => self.emit(
                OperationBuilder::new(
                    if op == Sqrt {
                        "llvm.intr.sqrt"
                    } else {
                        "llvm.intr.fabs"
                    },
                    self.loc,
                )
                .add_operands(&[a.value])
                .add_results(&[Type::float64(self.ctx)])
                .build()
                .expect("unary f64 intrinsic"),
            ),
            Rem => self.integer_division(op, a.value, inputs[1].value, *a.ty == Ty::Usize),
            WrappingAdd => self.emit(arith::addi(a.value, inputs[1].value, self.loc)),
            WrappingSub => self.emit(arith::subi(a.value, inputs[1].value, self.loc)),
            WrappingMul => self.emit(arith::muli(a.value, inputs[1].value, self.loc)),
            AddOverflows | SubOverflows | MulOverflows => {
                self.checked_integer(op, a.value, inputs[1].value, *a.ty == Ty::Usize)
            }
            BitAnd => self.emit(arith::andi(a.value, inputs[1].value, self.loc)),
            BitOr => self.emit(arith::ori(a.value, inputs[1].value, self.loc)),
            BitXor => self.emit(arith::xori(a.value, inputs[1].value, self.loc)),
            BitNot => self.emit(arith::xori(a.value, self.integer(-1, 64), self.loc)),
            Not if *a.ty == Ty::I64 => {
                self.emit(arith::xori(a.value, self.integer(-1, 64), self.loc))
            }
            Not => self.emit(arith::xori(a.value, self.integer(1, 1), self.loc)),
            ShiftLeft | ShiftRight => self.shift(op, a.value, inputs[1].value),
            Neg if *a.ty == Ty::F64 => self.emit(arith::negf(a.value, self.loc)),
            Neg => self.checked_integer(Sub, self.integer(0, 64), a.value, false),
            Eq | Ne | Lt | Le | Gt | Ge => self.compare(op, a, inputs[1]),
            Add | Sub | Mul | Div => self.arithmetic(op, a, inputs[1]),
            Vector | Append | ReserveHint | SetElement | StoreElement | Slice | SetRange
            | Construct(_) | Variant(..) | Discriminant | Unwrap | CheckResult { .. } | Payload(..) | Closure(_)
            | Capture(_) | Field(_) | Index | Indices | Filled(_) | Repeat | Length | Nchar | StringLen
            | Paste0 | Format(_) | PrintFormatted(..) | JoinText | EmptyPrefix | ExtendPrefix
            | ParseInt | ParseIntParts | ParseUsizeParts | ParseFloat | FormatFixed | AsBytes | CopyBytes
            | FromUtf8 | Io(..) | Owners(_) | StringCmp | StartsWith | StringRange(_) | SliceFirst(_) | SliceSlot(_) | BorrowStr | Hash(_)
            | MutexLock(_) | GuardRead | GuardWrite | CopyBorrowed | ReadReferent(_) | ArenaNew(_) | ArenaBorrow | ArenaAlloc | BoxNew(_) | BoxRead(_) | BoxTag | BoxTake(..) | BoxWrite | CloneBox(_)
            | Regex(_) | Big(_) | Nat(_) | Thread(_) | Char(_) => {
                unreachable!("collection lowered above")
            }
            FloatTotalCmp => self.float_total_cmp(a.value, inputs[1].value),
        }
    }
}

fn declare<'c>(
    ctx: &'c Context,
    module: &Module<'c>,
    name: &str,
    inputs: &[Type<'c>],
    results: &[Type<'c>],
) {
    module.body().append_operation(func::func(
        ctx,
        StringAttribute::new(ctx, name),
        TypeAttribute::new(FunctionType::new(ctx, inputs, results).into()),
        Region::new(),
        &[(
            Identifier::new(ctx, "sym_visibility"),
            StringAttribute::new(ctx, "private").into(),
        )],
        Location::unknown(ctx),
    ));
}

fn lower<'c>(
    ctx: &'c Context,
    unit: &Unit,
    source: &str,
    entry_name: &str,
) -> Result<Executable<'c>, Diagnostic> {
    let loc = Location::unknown(ctx);
    let module = Module::new(loc);
    let i64_ty = IntegerType::new(ctx, 64).into();
    let ptr = llvm::r#type::pointer(ctx, 0);
    declare(
        ctx,
        &module,
        runtime::VECTOR_OPEN,
        &[ptr, i64_ty, ptr],
        &[ptr],
    );
    declare(
        ctx,
        &module,
        runtime::VECTOR_PUBLISH,
        &[ptr, i64_ty, i64_ty, i64_ty],
        &[i64_ty],
    );
    declare(
        ctx,
        &module,
        runtime::VECTOR_GROW,
        &[ptr, i64_ty, i64_ty, i64_ty, i64_ty],
        &[ptr],
    );
    declare(
        ctx,
        &module,
        runtime::REPORT_INDEX,
        &[ptr, i64_ty, i64_ty],
        &[],
    );
    declare(
        ctx,
        &module,
        runtime::REPORT_ARRAY_INDEX,
        &[ptr, i64_ty, i64_ty, i64_ty],
        &[],
    );
    declare(
        ctx,
        &module,
        runtime::COLLECTION,
        &[ptr, i64_ty, ptr],
        &[i64_ty],
    );
    declare(
        ctx,
        &module,
        runtime::WORD_TABLE,
        &[ptr, i64_ty, ptr],
        &[ptr],
    );
    declare(
        ctx,
        &module,
        runtime::WORD_ENTRY,
        &[ptr, i64_ty, i64_ty, i64_ty],
        &[ptr],
    );
    declare(
        ctx,
        &module,
        runtime::PRINT,
        &[ptr, i64_ty, i64_ty],
        &[i64_ty],
    );
    declare(
        ctx,
        &module,
        runtime::REPORT_COMPARISON,
        &[ptr, i64_ty, i64_ty, i64_ty, i64_ty, i64_ty],
        &[],
    );
    let f64_ty = Type::float64(ctx);
    declare(
        ctx,
        &module,
        runtime::CHECK_CLOSE,
        &[ptr, f64_ty, f64_ty, f64_ty, f64_ty],
        &[i64_ty],
    );
    declare(
        ctx,
        &module,
        runtime::CHECK_ULPS,
        &[ptr, f64_ty, f64_ty, i64_ty],
        &[i64_ty],
    );
    let mut workers = 0;
    let (outputs, data, errors) = lower_body(ctx, &module, unit, source, entry_name, &mut workers)?;
    Ok(Executable {
        module,
        outputs,
        data,
        errors,
        workers,
    })
}

fn lower_body<'c>(
    ctx: &'c Context,
    module: &Module<'c>,
    unit: &Unit,
    source: &str,
    name: &str,
    count: &mut usize,
) -> Result<(Vec<Ty>, Data, Vec<Diagnostic>), Diagnostic> {
    let mut data = Data::default();
    for child in &unit.workers {
        let index = *count;
        *count += 1;
        let (outputs, body, errors) = lower_body(
            ctx,
            module,
            child,
            source,
            &runtime::workers::symbol(index),
            count,
        )?;
        let output = outputs.into_iter().next().expect("checked worker result");
        let image = serde_json::to_vec(&runtime::workers::Image {
            data: body,
            errors,
            output,
        })
        .map_err(Diagnostic::compiler)?;
        data.workers.push(runtime::workers::Worker {
            index,
            image: image.into(),
        });
    }
    let mut errors = Vec::new();
    for index in 0..unit.functions.len() {
        lower_function(
            ctx,
            module,
            unit,
            source,
            name,
            Some(index),
            (&mut data, &mut errors),
        )?;
    }
    let outputs = lower_function(
        ctx,
        module,
        unit,
        source,
        name,
        None,
        (&mut data, &mut errors),
    )?;
    Ok((outputs, data, errors))
}

fn lower_function<'c>(
    ctx: &'c Context,
    module: &Module<'c>,
    unit: &Unit,
    source: &str,
    prefix: &str,
    function: Option<usize>,
    (data, errors): (&mut Data, &mut Vec<Diagnostic>),
) -> Result<Vec<Ty>, Diagnostic> {
    let loc = Location::unknown(ctx);
    let i64_ty = IntegerType::new(ctx, 64).into();
    let ptr = llvm::r#type::pointer(ctx, 0);
    let ir = &unit.ctx;
    let body = function.map_or(&unit.entry, |index| &unit.functions[index]);
    let ir_entry = body.op.get_entry_block(ir);
    let mut parameters = vec![ptr, ptr];
    if function.is_some() {
        parameters.resize(2 + ir_entry.deref(ir).get_num_arguments(), i64_ty);
    }
    let region = Region::new();
    let entry = region.append_block(Block::new(&parameters, &vec![loc; parameters.len()]).unwrap());
    let result_ptr = entry.argument(1).unwrap().into();
    let mut builder = Builder {
        ctx,
        region: &region,
        block: entry,
        failure: None,
        frame: entry.argument(0).unwrap().into(),
        scratch: result_ptr,
        loc,
        pos: Position::START,
        source: source.into(),
        in_body: false,
        data,
        errors,
        may_grow_vectors: body.may_grow_vectors,
        function_prefix: prefix,
    };
    let types = typed_arena::Arena::new();
    let mut values = HashMap::<_, Operand>::new();
    let signature =
        TypedHandle::<pliron::builtin::types::FunctionType>::from_handle(body.op.get_type(ir), ir)
            .map_err(|e| Diagnostic::compiler(e.disp(ir)))?;
    let outputs = signature
        .deref(ir)
        .res_types()
        .iter()
        .map(|&ty| value_type(ty, ir).map_err(|e| Diagnostic::compiler(e.disp(ir))))
        .collect::<Result<Vec<_>, _>>()?;
    let cfg = body.op.get_region(ir);
    // The external ABI passes words in scratch. Internal calls pass SSA values
    // so recursive decoding and collection operations can reuse that buffer.
    let mut arguments = vec![];
    for (i, arg) in ir_entry.deref(ir).arguments().enumerate() {
        let ty = types
            .alloc(value_type(arg.get_type(ir), ir).map_err(|e| Diagnostic::compiler(e.disp(ir)))?);
        let bits = if function.is_some() {
            entry.argument(2 + i).unwrap().into()
        } else {
            builder.load(builder.word_slot(i), i64_ty)
        };
        arguments.push((arg, ty, bits));
    }
    for (arg, ty, bits) in arguments {
        let value = builder.decode_word(ty, bits);
        values.insert(arg, Operand { ty, value });
    }
    let mut blocks = HashMap::from([(ir_entry, entry)]);
    for block in cfg.deref(ir).iter(ir).skip(1) {
        let args = block
            .deref(ir)
            .arguments()
            .map(|arg| {
                let ty = types.alloc(
                    value_type(arg.get_type(ir), ir)
                        .map_err(|e| Diagnostic::compiler(e.disp(ir)))?,
                );
                Ok((arg, &*ty))
            })
            .collect::<Result<Vec<_>, Diagnostic>>()?;
        let native: Vec<_> = args.iter().map(|(_, ty)| builder.native_type(ty)).collect();
        let target = region.append_block(
            Block::new(&native, &vec![loc; native.len()]).map_err(Diagnostic::compiler)?,
        );
        for (i, (arg, ty)) in args.into_iter().enumerate() {
            values.insert(
                arg,
                Operand {
                    ty,
                    value: target.argument(i).unwrap().into(),
                },
            );
        }
        blocks.insert(block, target);
    }
    let mut index_columns = std::collections::HashSet::new();
    let mut word_tables = HashMap::new();
    for block in topological_order(ir, &cfg) {
        builder.block = blocks[&block];
        let mut word_slots = HashMap::new();
        for handle in block.deref(ir).iter(ir) {
            let op = handle.deref(ir);
            builder.in_body = !body.setup_ops.contains(&handle);
            if let Some((loc, file, pos)) = native_location(ctx, ir, &op.loc()) {
                builder.loc = loc;
                builder.source = file;
                builder.pos = pos;
            }
            let inputs = op
                .operands()
                .map(|operand| values[&operand])
                .collect::<Vec<_>>();
            if PlironOp::is_op::<JumpOp>(handle, ir) {
                let destination = blocks[&op.get_successor(0)];
                let forwarded: Vec<_> = inputs.iter().map(|v| v.value).collect();
                // SAFETY: all targets are attached to the function region, which outlives the branch.
                builder
                    .block
                    .append_operation(unsafe { cf::br(&destination, &forwarded, builder.loc) });
                continue;
            }
            if PlironOp::is_op::<CondOp>(handle, ir) {
                let yes = blocks[&op.get_successor(0)];
                let no = blocks[&op.get_successor(1)];
                // SAFETY: both verified targets remain attached to the same live function region.
                builder.block.append_operation(unsafe {
                    cf::cond_br(ctx, inputs[0].value, &yes, &no, &[], &[], builder.loc)
                });
                continue;
            }
            if PlironOp::is_op::<ReturnOp>(handle, ir) {
                let words: Vec<_> = inputs.iter().map(|&v| builder.bits(v)).collect();
                for (i, bits) in words.into_iter().enumerate() {
                    builder.block.append_operation(llvm::store(
                        ctx,
                        bits,
                        builder.word_slot(i),
                        builder.loc,
                        Default::default(),
                    ));
                }
                let success = builder.integer(0, 64);
                builder
                    .block
                    .append_operation(func::r#return(&[success], builder.loc));
                continue;
            }
            if PlironOp::is_op::<PanicOp>(handle, ir) {
                let message = builder.bits(inputs[0]);
                builder.collection_words(Kernel::Panic, &[message]);
                builder
                    .block
                    .append_operation(llvm::unreachable(builder.loc));
                continue;
            }
            let result = op.get_result(0);
            let ty = types.alloc(
                value_type(result.get_type(ir), ir)
                    .map_err(|e| Diagnostic::compiler(e.disp(ir)))?,
            );
            let value = if let Some(access) = body.word_maps.get(&handle) {
                match access.operation {
                    WordOp::New => {
                        let map = builder.collection_words(Kernel::NewWordMap, &[]);
                        let table = builder.open_word_table(map);
                        word_tables.insert(access.allocation, table);
                        map
                    }
                    WordOp::Read(pair) => {
                        let address = builder.word_entry(word_tables[&access.allocation], &inputs);
                        word_slots.insert(pair, address);
                        let bits = builder.load(address, i64_ty);
                        builder.decode_word(ty, bits)
                    }
                    WordOp::Write(pair) => {
                        let address = word_slots
                            .remove(&pair)
                            .expect("paired entry in this block");
                        let bits = builder.bits(inputs[2]);
                        builder.block.append_operation(llvm::store(
                            ctx,
                            bits,
                            address,
                            builder.loc,
                            Default::default(),
                        ));
                        inputs[0].value
                    }
                }
            } else if let Some(c) = PlironOp::get_op::<ConstantOp>(handle, ir) {
                builder.constant(&c.get_attr_literal(ir).expect("verified constant"))
            } else if let Some(apply) = PlironOp::get_op::<ApplyOp>(handle, ir) {
                let operator = apply.get_attr_operator(ir).expect("verified operator");
                if operator.needs_native_layout() {
                    return Err(Diagnostic::new(
                        "BackendError",
                        builder.pos,
                        "this borrowed layout requires the native Rust module backend",
                    ));
                }
                match &*operator {
                    Operator::Hash(HashOp::Entry(..) | HashOp::GetOrDefault)
                        if result.num_uses(ir) == 0 =>
                    {
                        continue;
                    }
                    Operator::Filled(_) | Operator::Repeat if apply.used_for_indices(ir) => {
                        index_columns.insert(result);
                        builder.indices(inputs.last().unwrap().value)
                    }
                    Operator::Indices if index_columns.contains(&op.get_operand(0)) => {
                        inputs[0].value
                    }
                    Operator::Index | Operator::SetElement
                        if let Some((item, len)) = inputs[0].ty.array_parts() =>
                    {
                        let slot = op
                            .get_operand(1)
                            .defining_op()
                            .and_then(|id| PlironOp::get_op::<ConstantOp>(id, ir))
                            .and_then(|c| c.get_attr_literal(ir))
                            .and_then(|literal| literal.array_slot(len));
                        builder.array_access(
                            &inputs,
                            item,
                            len,
                            slot,
                            body.proven_safe.contains(&handle),
                        )
                    }
                    Operator::Div | Operator::Rem if body.nonzero_divisors.contains(&handle) => {
                        builder.signed_division(
                            (*operator).clone(),
                            inputs[0].value,
                            inputs[1].value,
                        )
                    }
                    _ => builder.apply(
                        (*operator).clone(),
                        &inputs,
                        ty,
                        body.proven_safe.contains(&handle),
                    ),
                }
            } else {
                return Err(Diagnostic::new(
                    "CompilerError",
                    builder.pos,
                    format!(
                        "no CPU lowering for {}",
                        PlironOp::get_opid(handle, ir).disp(ir)
                    ),
                ));
            };
            values.insert(result, Operand { ty, value });
        }
    }
    let name = function.map_or_else(|| prefix.to_owned(), |id| format!("{prefix}_fn_{id}"));
    let attributes = if function.is_some() {
        vec![(
            Identifier::new(ctx, "sym_visibility"),
            StringAttribute::new(ctx, "private").into(),
        )]
    } else {
        vec![(
            Identifier::new(ctx, "llvm.emit_c_interface"),
            Attribute::unit(ctx),
        )]
    };
    module.body().append_operation(func::func(
        ctx,
        StringAttribute::new(ctx, &name),
        TypeAttribute::new(FunctionType::new(ctx, &parameters, &[i64_ty]).into()),
        region,
        &attributes,
        loc,
    ));
    Ok(outputs)
}
