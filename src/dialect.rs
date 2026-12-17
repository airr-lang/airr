mod compaction;
mod element_writes;
mod hash_entries;
pub(crate) mod tile;
mod word_maps;
pub use word_maps::{WordAccess, WordOp};

use crate::check::{Checked, Instruction, Terminator};
use crate::diagnostic::{Diagnostic, Position};
use crate::value::{ClosureType, Element, EnumType, Operator, RecordType, Ty, Value as AirValue};
#[cfg(feature = "mlir")]
use pliron::{
    builtin::op_interfaces::{OneRegionInterface, SingleBlockRegionInterface},
    combine::stream::position::SourcePosition, ident, linked_list::ContainsLinkedList, location::Source,
};
use pliron::{
    basic_block::BasicBlock,
    builtin::{
        op_interfaces::{
            IsTerminatorInterface, NOpdsInterface, NRegionsInterface, NResultsInterface,
            OneResultInterface,
            SymbolTableInterface,
        },
        ops::{FuncOp, ModuleOp},
        type_interfaces::FunctionTypeInterface,
        types::FunctionType,
    },
    common_traits::Verify,
    context::{Context, Ptr},
    derive::{pliron_op, pliron_type},
    identifier::Identifier,
    location::Location,
    op::{Op, verify_op},
    operation::Operation,
    printable::Printable,
    r#type::{TypeHandle, Typed, TypedHandle},
    value::Value,
    verify_err, verify_error,
};
#[cfg(feature = "mlir")]
use std::collections::HashSet;

pub(crate) struct Rewrites {
    pub instructions: std::collections::HashMap<usize, Instruction>,
    pub word_maps: std::collections::HashMap<usize, WordAccess>,
    pub map_lengths: std::collections::HashMap<usize, usize>,
}

impl Rewrites {
    pub fn analyze(program: &Checked) -> Self {
        let mut instructions = compaction::rewrites(program);
        element_writes::specialize(program, &mut instructions);
        let mut map_lengths = std::collections::HashMap::new();
        let word_maps = hash_entries::specialize(program, &mut instructions, &mut map_lengths);
        Self {
            instructions,
            word_maps,
            map_lengths,
        }
    }
}

#[pliron_type(name = "airr.scalar", format = "$0", generate_get = true)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct ScalarType(Ty);

impl Verify for ScalarType {
    fn verify(&self, _: &Context) -> pliron::result::Result<()> {
        if matches!(
            self.0,
            Ty::Vector(_)
                | Ty::Struct(_)
                | Ty::Closure(_)
                | Ty::Enum(_)
                | Ty::Errors(_)
                | Ty::Future(_)
        ) || self.0.has_inference()
        {
            return verify_err!(Location::Unknown, "expected a scalar type");
        }
        Ok(())
    }
}

#[pliron_type(
    name = "airr.vector",
    format = "$0",
    generate_get = true,
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct VectorType(Element);

#[pliron_type(
    name = "airr.struct",
    format = "$0",
    generate_get = true,
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct StructType(RecordType);

#[pliron_type(name = "airr.enum", format = "$0", generate_get = true)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct EnumIrType(EnumType);

impl Verify for EnumIrType {
    fn verify(&self, _: &Context) -> pliron::result::Result<()> {
        if self.0.0.arguments.iter().any(Ty::has_inference) {
            return verify_err!(Location::Unknown, "unresolved enum parameter");
        }
        Ok(())
    }
}

#[pliron_type(
    name = "airr.closure",
    format = "$0",
    generate_get = true,
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct ClosureIrType(ClosureType);

fn ir_type(ctx: &Context, ty: &Ty) -> TypeHandle {
    match ty {
        Ty::Vector(el) => VectorType::get(ctx, el.clone()).into(),
        Ty::Struct(record) => StructType::get(ctx, record.clone()).into(),
        Ty::Enum(e) => EnumIrType::get(ctx, e.clone()).into(),
        Ty::Closure(closure) => ClosureIrType::get(ctx, closure.clone()).into(),
        scalar => ScalarType::get(ctx, scalar.clone()).into(),
    }
}

pub fn value_type(handle: TypeHandle, ctx: &Context) -> pliron::result::Result<Ty> {
    let ty = handle.deref(ctx);
    if let Some(vector) = ty.downcast_ref::<VectorType>() {
        Ok(Ty::Vector(vector.0.clone()))
    } else if let Some(record) = ty.downcast_ref::<StructType>() {
        Ok(Ty::Struct(record.0.clone()))
    } else if let Some(e) = ty.downcast_ref::<EnumIrType>() {
        Ok(Ty::Enum(e.0.clone()))
    } else if let Some(closure) = ty.downcast_ref::<ClosureIrType>() {
        Ok(Ty::Closure(closure.0.clone()))
    } else {
        Ok(TypedHandle::<ScalarType>::from_handle(handle, ctx)?
            .deref(ctx)
            .0
            .clone())
    }
}

#[pliron_op(name = "airr.constant", format, interfaces = [NOpdsInterface<0>, OneResultInterface, NRegionsInterface<0>], attributes = (literal: AirValue))]
pub struct ConstantOp;

impl Verify for ConstantOp {
    fn verify(&self, ctx: &Context) -> pliron::result::Result<()> {
        let ty = value_type(self.get_result(ctx).get_type(ctx), ctx)?;
        if !self
            .get_attr_literal(ctx)
            .is_some_and(|value| value.ty() == ty && value.well_typed())
        {
            return verify_err!(self.loc(ctx), "constant has incorrect result type");
        }
        Ok(())
    }
}

#[pliron_op(name = "airr.apply", format, interfaces = [OneResultInterface, NRegionsInterface<0>], attributes = (operator: Operator))]
pub struct ApplyOp;

#[cfg(feature = "mlir")]
impl ApplyOp {
    // When only lengths and indices are observable, a filled column can
    // directly materialize its index sequence in its single allocation.
    pub fn used_for_indices(&self, ctx: &Context) -> bool {
        let mut indices = 0;
        let mut compacted = false;
        for use_site in self.get_result(ctx).uses(ctx) {
            let Some(user) = Operation::get_op::<ApplyOp>(use_site.user_op(), ctx) else {
                return false;
            };
            match user.get_attr_operator(ctx).as_deref() {
                Some(Operator::Indices) => {
                    indices += 1;
                    compacted |= user.get_result(ctx).uses(ctx).iter().any(|site| {
                        Operation::get_op::<ApplyOp>(site.user_op(), ctx).is_some_and(|op| {
                            op.get_attr_operator(ctx).as_deref() == Some(&Operator::EmptyPrefix)
                        })
                    });
                }
                Some(Operator::Length) => {}
                _ => return false,
            }
        }
        // Read-only ranges can share their backing. A compacted range needs
        // the independent allocation guaranteed by its producing operation.
        indices == 1 || (indices > 1 && !compacted)
    }
}

impl Verify for ApplyOp {
    fn verify(&self, ctx: &Context) -> pliron::result::Result<()> {
        let op = self.get_operation().deref(ctx);
        let inputs = op
            .operands()
            .map(|v| value_type(v.get_type(ctx), ctx))
            .collect::<Result<Vec<_>, _>>()?;
        let operator = self
            .get_attr_operator(ctx)
            .ok_or_else(|| verify_error!(self.loc(ctx), "missing operator"))?;
        if let Operator::Call(call) = &*operator {
            let name = function_name(call.index);
            let target = op
                .get_parent_op(ctx)
                .and_then(|f| f.deref(ctx).get_parent_op(ctx))
                .and_then(|m| Operation::get_op::<ModuleOp>(m, ctx))
                .and_then(|m| m.lookup(ctx, &name))
                .and_then(|f| Operation::get_op::<FuncOp>(f, ctx))
                .ok_or_else(|| verify_error!(self.loc(ctx), "unknown function {name}"))?;
            let signature = TypedHandle::<FunctionType>::from_handle(target.get_type(ctx), ctx)?;
            let signature = signature.deref(ctx);
            if !op
                .operands()
                .map(|v| v.get_type(ctx))
                .eq(signature.arg_types())
                || signature.res_types() != [op.get_type(0)]
            {
                return verify_err!(
                    self.loc(ctx),
                    "call does not match the definition of {name}"
                );
            }
        }
        let result = operator.result_type(&inputs);
        let ty = value_type(op.get_type(0), ctx)?;
        if result.as_ref() != Ok(&ty) {
            return verify_err!(
                self.loc(ctx),
                "invalid operator signature {:?} -> {:?}",
                inputs,
                ty
            );
        }
        Ok(())
    }
}

#[pliron_op(name = "airr.br", format, interfaces = [IsTerminatorInterface, NResultsInterface<0>, NRegionsInterface<0>])]
pub struct JumpOp;
impl Verify for JumpOp {
    fn verify(&self, ctx: &Context) -> pliron::result::Result<()> {
        let op = self.get_operation().deref(ctx);
        if op.get_num_successors() != 1
            || !op.operands().map(|v| v.get_type(ctx)).eq(op
                .get_successor(0)
                .deref(ctx)
                .arguments()
                .map(|v| v.get_type(ctx)))
        {
            return verify_err!(
                self.loc(ctx),
                "branch operands differ from destination arguments"
            );
        }
        Ok(())
    }
}

#[pliron_op(name = "airr.cond_br", format, interfaces = [IsTerminatorInterface, NOpdsInterface<1>, NResultsInterface<0>, NRegionsInterface<0>])]
pub struct CondOp;
impl Verify for CondOp {
    fn verify(&self, ctx: &Context) -> pliron::result::Result<()> {
        let op = self.get_operation().deref(ctx);
        if op.get_num_successors() != 2
            || value_type(op.get_operand(0).get_type(ctx), ctx)? != Ty::Bool
            || op
                .successors()
                .any(|b| b.deref(ctx).get_num_arguments() != 0)
        {
            return verify_err!(
                self.loc(ctx),
                "conditional branch requires bool and two argument-free destinations"
            );
        }
        Ok(())
    }
}

#[pliron_op(name = "airr.return", format, interfaces = [IsTerminatorInterface, NResultsInterface<0>, NRegionsInterface<0>])]
pub struct ReturnOp;

#[pliron_op(name = "airr.panic", format, interfaces = [IsTerminatorInterface, NOpdsInterface<1>, NResultsInterface<0>, NRegionsInterface<0>])]
pub struct PanicOp;

impl Verify for PanicOp {
    fn verify(&self, ctx: &Context) -> pliron::result::Result<()> {
        let op = self.get_operation().deref(ctx);
        if value_type(op.get_operand(0).get_type(ctx), ctx)? != Ty::String
            || op.get_num_successors() != 0
        {
            return verify_err!(self.loc(ctx), "panic requires a message and no successors");
        }
        Ok(())
    }
}

impl Verify for ReturnOp {
    fn verify(&self, ctx: &Context) -> pliron::result::Result<()> {
        let op = self.get_operation().deref(ctx);
        let function = op
            .get_parent_op(ctx)
            .and_then(|p| Operation::get_op::<FuncOp>(p, ctx))
            .ok_or_else(|| verify_error!(self.loc(ctx), "return outside function"))?;
        let signature = TypedHandle::<FunctionType>::from_handle(function.get_type(ctx), ctx)?;
        if !signature
            .deref(ctx)
            .res_types()
            .iter()
            .copied()
            .eq(op.operands().map(|v| v.get_type(ctx)))
        {
            return verify_err!(self.loc(ctx), "return type differs from function signature");
        }
        Ok(())
    }
}

fn create<O: Op>(
    ctx: &mut Context,
    results: Vec<TypeHandle>,
    operands: Vec<Value>,
    successors: Vec<Ptr<BasicBlock>>,
) -> O {
    O::from_operation(Operation::new(
        ctx,
        O::get_concrete_op_info(),
        results,
        operands,
        successors,
        0,
    ))
}

#[cfg(feature = "mlir")]
pub struct Unit {
    pub functions: Vec<Function>,
    pub workers: Vec<Unit>,
    pub ctx: Context,
    pub module: ModuleOp,
    pub entry: Function,
}

#[cfg(feature = "mlir")]
pub struct Function {
    pub op: FuncOp,
    pub setup_ops: HashSet<Ptr<Operation>>,
    pub proven_safe: HashSet<Ptr<Operation>>,
    pub nonzero_divisors: HashSet<Ptr<Operation>>,
    pub word_maps: std::collections::HashMap<Ptr<Operation>, WordAccess>,
    pub may_grow_vectors: bool,
}

#[cfg(feature = "mlir")]
fn location(source: Source, pos: Position) -> Location {
    Location::SrcPos {
        src: source,
        pos: SourcePosition {
            line: pos.line as i32,
            column: pos.column as i32,
        },
    }
}

#[cfg(feature = "mlir")]
fn step_location(ctx: &Context, step: &crate::check::Step) -> Location {
    let source = Source::new_from_file(ctx, step.source.as_ref());
    let mut loc = location(source, step.pos);
    let mut callers = vec![];
    let mut next = step.caller.as_deref();
    while let Some(call) = next {
        callers.push(location(
            Source::new_from_file(ctx, call.file.as_ref()),
            call.pos,
        ));
        next = call.parent.as_deref();
    }
    if let Some(parent) = callers
        .into_iter()
        .rev()
        .reduce(|caller, callee| Location::CallSite {
            callee: Box::new(callee),
            caller: Box::new(caller),
        })
    {
        loc = Location::CallSite {
            callee: Box::new(loc),
            caller: Box::new(parent),
        };
    }
    loc
}

fn function_name(index: usize) -> Identifier {
    Identifier::try_new(format!("airr_fn_{index}")).expect("generated function symbol")
}

#[cfg(feature = "mlir")]
impl Unit {
    pub fn build(program: &Checked, source: &str) -> Result<Self, Diagnostic> {
        let mut ctx = Context::new();
        let module = ModuleOp::new(&mut ctx, ident!("airr"));
        let entry = Function::build(&mut ctx, &module, ident!("entry"), program, source)?;
        let functions = program
            .functions
            .iter()
            .enumerate()
            .map(|(index, body)| {
                Function::build(&mut ctx, &module, function_name(index), body, source)
            })
            .collect::<Result<_, _>>()?;
        verify_op(&module, &ctx).map_err(|e| Diagnostic::compiler(e.disp(&ctx)))?;
        let workers = program
            .workers
            .iter()
            .map(|p| Self::build(p, source))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            functions,
            workers,
            ctx,
            module,
            entry,
        })
    }
}

#[cfg(feature = "mlir")]
impl Function {
    fn build(
        ctx: &mut Context,
        module: &ModuleOp,
        name: Identifier,
        program: &Checked,
        source: &str,
    ) -> Result<Self, Diagnostic> {
        let file = Source::new_from_file(ctx, source);
        let results = program
            .outputs
            .iter()
            .map(|&id| ir_type(ctx, &program.steps[id].ty))
            .collect();
        let inputs = program.blocks[0]
            .arguments
            .iter()
            .map(|&id| ir_type(ctx, &program.steps[id].ty))
            .collect();
        let signature = FunctionType::get(ctx, inputs, results);
        let entry = FuncOp::new(ctx, name, signature);
        module.append_operation(ctx, entry.get_operation(), 0);
        // A body which always raises has no incoming edge to its success
        // continuation. LLVM conversion only accepts reachable MLIR blocks.
        let mut reachable = vec![false; program.blocks.len()];
        let mut pending = vec![0];
        while let Some(i) = pending.pop() {
            if std::mem::replace(&mut reachable[i], true) {
                continue;
            }
            match program.blocks[i].end.as_ref().unwrap() {
                Terminator::Jump { to, .. } => pending.push(*to),
                Terminator::Branch { yes, no, .. } => pending.extend([*yes, *no]),
                Terminator::Return | Terminator::Panic(_) => {}
            }
        }
        let mut blocks = vec![Some(entry.get_entry_block(ctx))];
        for (i, block) in program.blocks.iter().enumerate().skip(1) {
            if !reachable[i] {
                blocks.push(None);
                continue;
            }
            let args = block
                .arguments
                .iter()
                .map(|&id| ir_type(ctx, &program.steps[id].ty))
                .collect();
            let b = BasicBlock::new(ctx, None, args);
            b.insert_at_back(entry.get_region(ctx), ctx);
            blocks.push(Some(b));
        }
        let mut setup_ops = HashSet::new();
        let mut proven_safe = HashSet::new();
        let mut nonzero_divisors = HashSet::new();
        let Rewrites {
            instructions: rewrites,
            word_maps: word_accesses,
            ..
        } = Rewrites::analyze(program);
        let mut word_maps = std::collections::HashMap::new();
        let mut may_grow_vectors = false;
        let mut values = Vec::with_capacity(program.steps.len());
        for (index, step) in program.steps.iter().enumerate() {
            if step.analysis_only || !reachable[step.block] {
                values.push(None);
                continue;
            }
            if matches!(step.ty, Ty::Future(_))
                || matches!(step.instruction, Instruction::Apply(Operator::Await, _))
            {
                return Err(Diagnostic::new(
                    "BackendError",
                    step.pos,
                    "async fn requires the Rust host backend",
                )
                .in_file(&step.source));
            }
            let block = blocks[step.block].unwrap();
            let ty = ir_type(ctx, &step.ty);
            let op = match rewrites.get(&index).unwrap_or(&step.instruction) {
                Instruction::RustCall(function, _) => {
                    return Err(Diagnostic::new("BackendError", step.pos,
                        format!("{} requires the Rust host backend; this program still needs the seed backend", function.display))
                        .in_file(&step.source));
                }
                Instruction::Alias(input) => {
                    values.push(values[*input]);
                    continue;
                }
                Instruction::BlockArgument(i) => {
                    values.push(Some(block.deref(ctx).get_argument(*i)));
                    continue;
                }
                Instruction::Literal(value) => {
                    let op = create::<ConstantOp>(ctx, vec![ty], vec![], vec![]);
                    op.set_attr_literal(ctx, value.clone());
                    op.get_operation()
                }
                Instruction::Apply(operator, args) => {
                    may_grow_vectors |= matches!(operator, Operator::Append | Operator::Call(_));
                    let args = args
                        .iter()
                        .map(|&i| values[i].expect("runtime operand"))
                        .collect();
                    let op = create::<ApplyOp>(ctx, vec![ty], args, vec![]);
                    op.set_attr_operator(ctx, operator.clone());
                    op.get_operation()
                }
            };
            let loc = step_location(ctx, step);
            op.deref_mut(ctx).set_loc(loc);
            op.insert_at_back(block, ctx);
            if let Some(&access) = word_accesses.get(&index) {
                word_maps.insert(op, access);
            }
            if step.proven_safe {
                proven_safe.insert(op);
            }
            if step.nonzero_divisor() {
                nonzero_divisors.insert(op);
            }
            if index < program.setup_steps {
                setup_ops.insert(op);
            }
            values.push(Some(op.deref(ctx).get_result(0)));
        }
        let operand = |i: &usize| values[*i].expect("runtime operand");
        for (i, block) in program
            .blocks
            .iter()
            .enumerate()
            .filter(|(i, _)| reachable[*i])
        {
            let terminator = match block.end.as_ref().expect("checked block terminator") {
                Terminator::Jump { to, args } => create::<JumpOp>(
                    ctx,
                    vec![],
                    args.iter().map(operand).collect(),
                    vec![blocks[*to].unwrap()],
                )
                .get_operation(),
                Terminator::Branch { condition, yes, no } => create::<CondOp>(
                    ctx,
                    vec![],
                    vec![operand(condition)],
                    vec![blocks[*yes].unwrap(), blocks[*no].unwrap()],
                )
                .get_operation(),
                Terminator::Return => create::<ReturnOp>(
                    ctx,
                    vec![],
                    program.outputs.iter().map(operand).collect(),
                    vec![],
                )
                .get_operation(),
                Terminator::Panic(message) => {
                    create::<PanicOp>(ctx, vec![], vec![operand(message)], vec![]).get_operation()
                }
            };
            if let Terminator::Panic(message) = block.end.as_ref().unwrap() {
                let step = &program.steps[*message];
                let loc = step_location(ctx, step);
                terminator.deref_mut(ctx).set_loc(loc);
                if *message < program.setup_steps {
                    setup_ops.insert(terminator);
                }
            } else if let Some(last) = blocks[i].unwrap().deref(ctx).get_tail() {
                let loc = last.deref(ctx).loc().clone();
                terminator.deref_mut(ctx).set_loc(loc);
            } else {
                terminator
                    .deref_mut(ctx)
                    .set_loc(location(file, Position::START));
            }
            terminator.insert_at_back(blocks[i].unwrap(), ctx);
        }
        Ok(Self {
            op: entry,
            setup_ops,
            proven_safe,
            nonzero_divisors,
            word_maps,
            may_grow_vectors,
        })
    }
}
