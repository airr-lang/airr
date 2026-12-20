//! Translate checked, pure constructor operations. Only the data content of
//! an owning box is visible to the logic. No runtime owner IDs are exported.
use crate::{
    check::{self, Checked, Instruction, Terminator},
    diagnostic::{Diagnostic, Position},
    modules::{FunctionId, Project},
    value::{EnumType, NatOp, Operator, Ty, Value},
};
use airr_proof_ir::{
    UnaryBody,
    UnaryConstructor::{self, Base, Step},
    UnaryTerm::{self, Closed, Open},
};
use anyhow::{Context, Result, bail, ensure};

mod equation;
mod generic;
mod iteration;
mod measured;
pub(crate) use measured::{binary_definition, measured};
pub(super) use measured::{tail_statements, verify_measure};
mod natural;
mod source_function;
pub(crate) use source_function::source_function;
pub(crate) use natural::recursion;
pub(crate) use iteration::count_loop;
mod list;
mod vector;
pub(super) use equation::{prove_application, open_equation, prove_indexed};

struct Family<'a> {
    path: String,
    layout: &'a EnumType,
    variants: [UnaryConstructor<'a>; 2],
    step: usize,
}

impl<'a> Family<'a> {
    fn new(project: &Project<'_>, layout: &'a EnumType) -> Result<Self> {
        let data = &layout.0;
        ensure!(
            data.arguments.is_empty() && data.variants.len() == 2,
            "expected a non-generic enum with one base and one recursive constructor"
        );
        let owner = project
            .modules
            .iter()
            .position(|m| m.identity == data.module)
            .context("missing defining module")?;
        let key = Ty::Enum(layout.clone()).box_key();
        let constructor = |i: usize| {
            let variant = &data.variants[i];
            let name = variant.name.as_str();
            match variant.fields.as_slice() {
                [] => Ok(Base(name)),
                [Ty::Nat]
                    if data.name == "Nat"
                        && project
                            .nat_layout(Position::START)
                            .is_ok_and(|n| n == *layout) =>
                {
                    Ok(Step(name))
                }
                [Ty::Struct(s)]
                    if s.is_box() && s.0.arguments.as_slice() == std::slice::from_ref(&key) =>
                {
                    Ok(Step(name))
                }
                _ => bail!(
                    "{name}: expected no fields or one strictly positive Box<{}> field",
                    data.name
                ),
            }
        };
        let variants = [constructor(0)?, constructor(1)?];
        let step = match variants {
            [Base(_), Step(_)] => 1,
            [Step(_), Base(_)] => 0,
            _ => bail!("expected one base and one recursive constructor"),
        };
        Ok(Self {
            path: project.proof_name(owner, &data.name),
            layout,
            variants,
            step,
        })
    }

    fn is_nat(&self) -> bool {
        matches!(
            self.layout.0.variants[self.step].fields.as_slice(),
            [Ty::Nat]
        )
    }

    #[cfg(feature = "compiler")]
    fn emit(&self, name: &str, body: UnaryBody) -> Result<String> {
        airr_proof_ir::emit_unary_definition(&self.path, self.variants, name, body)
    }

    fn closed(&self, mut value: &Value) -> Result<usize> {
        let mut count = 0;
        while let Value::Variant(layout, tag, fields) = value {
            ensure!(layout == self.layout, "different constructor family");
            if *tag != self.step {
                ensure!(fields.0.is_empty(), "unexpected base field");
                return Ok(count);
            }
            let [Value::Struct(s, payload)] = fields.0.as_slice() else {
                break;
            };
            let [next] = payload.0.as_slice() else { break };
            ensure!(s.is_box(), "expected an owning box");
            value = next;
            count += 1;
        }
        bail!("invalid recursive constant")
    }
}

fn error(
    project: &Project<'_>,
    owner: usize,
    pos: Position,
    name: &str,
    why: impl std::fmt::Display,
) -> Diagnostic {
    Diagnostic::new("ProofError", pos, format!("{name}: {why:#}"))
        .in_file(&project.modules[owner].source)
}

pub(crate) fn family(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<String, Diagnostic> {
    let module = &project.modules[owner];
    let decl = &module.file.enums[index];
    if let Some(cons) = decl.successor {
        let constructors = vector::constructors(decl, cons);
        return airr_proof_ir::emit_vector(&project.proof_name(owner, decl.name), constructors)
            .map_err(|e| error(project, owner, decl.pos, decl.name, e));
    }
    let arguments = match decl.parameters.as_slice() {
        [] => vec![],
        [param] => vec![Ty::type_parameter(param)],
        _ => {
            return Err(error(
                project,
                owner,
                decl.pos,
                decl.name,
                "expected at most one fixed type parameter",
            ));
        }
    };
    let layout = project
        .enum_type(owner, index, arguments, &mut vec![])
        .map_err(|e| e.in_file(&module.source))?;
    let export = if let [element] = layout.0.arguments.as_slice() {
        list_variants(&layout, element).and_then(|variants| {
            airr_proof_ir::emit_list(&project.proof_name(owner, decl.name), variants)
        })
    } else {
        Family::new(project, &layout)
            .and_then(|family| airr_proof_ir::emit_unary(&family.path, family.variants))
    };
    export.map_err(|e| error(project, owner, decl.pos, decl.name, e))
}

// Resolve an abstract element parameter before inspecting the fields. A
// specialization at a concrete type could hide a changed head or tail type.
fn list_variants<'a>(
    layout: &'a EnumType,
    element: &Ty,
) -> Result<[airr_proof_ir::ListConstructor<'a>; 2]> {
    use airr_proof_ir::ListConstructor::{Cons, Nil};
    let data = &layout.0;
    ensure!(data.variants.len() == 2, "expected two list constructors");
    let key = Ty::Enum(layout.clone()).box_key();
    let constructor = |i: usize| {
        let variant = &data.variants[i];
        let name = variant.name.as_str();
        match variant.fields.as_slice() {
            [] => Ok(Nil(name)),
            [head, Ty::Struct(s)]
                if head == element
                    && s.is_box()
                    && s.0.arguments.as_slice() == std::slice::from_ref(&key) =>
            {
                Ok(Cons(name))
            }
            _ => bail!(
                "{name}: expected no fields or ({element:?}, Box<{}<{element:?}>>)",
                data.name
            ),
        }
    };
    let variants = [constructor(0)?, constructor(1)?];
    ensure!(
        matches!(variants, [Nil(_), Cons(_)] | [Cons(_), Nil(_)]),
        "expected an empty constructor and a head/tail constructor"
    );
    Ok(variants)
}

#[cfg(feature = "compiler")]
pub(crate) fn constant(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<String, Diagnostic> {
    let decl = &project.modules[owner].file.constants[index];
    let (layout, body) = constant_body(project, owner, index)?;
    let name = project.proof_name(owner, decl.name);
    Family::new(project, &layout)
        .and_then(|family| family.emit(&name, body))
        .map_err(|e| error(project, owner, decl.pos, decl.name, e))
}

fn constant_body(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<(EnumType, UnaryBody), Diagnostic> {
    let decl = &project.modules[owner].file.constants[index];
    let value = check::constant_value(project, owner, index)?;
    if let Value::Nat(n) = &value {
        return Ok((
            project.nat_layout(decl.pos)?,
            UnaryBody::NatLiteral(n.as_str().into()),
        ));
    }
    let lower = || {
        let Value::Variant(layout, ..) = &value else {
            bail!("expected a data enum constant")
        };
        let family = Family::new(project, layout)?;
        Ok((layout.clone(), UnaryBody::Constant(family.closed(&value)?)))
    };
    lower().map_err(|e: anyhow::Error| error(project, owner, decl.pos, decl.name, e))
}

#[cfg(feature = "compiler")]
pub(crate) fn function(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<String, Diagnostic> {
    let f = &project.modules[owner].file.functions[index];
    if let Some(definition) = binary_definition(project, owner, f) {
        return definition
            .emit(&project.proof_name(owner, f.name), project.proof_options())
            .map_err(|why| error(project, owner, f.pos, f.name, why));
    }
    if f.is_indexed() {
        return vector::head(project, owner, f);
    }
    if f.is_generic() {
        return generic::emit(project, owner, index);
    }
    let (layout, body) = function_body(project, owner, index)?;
    let name = project.proof_name(owner, f.name);
    Family::new(project, &layout)
        .and_then(|family| family.emit(&name, body))
        .map_err(|e| error(project, owner, f.pos, f.name, e))
}

fn function_body(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<(EnumType, UnaryBody), Diagnostic> {
    let module = &project.modules[owner];
    let f = &module.file.functions[index];
    let invalid = || {
        error(
            project,
            owner,
            f.pos,
            f.name,
            "expected a proof fn or a pure unary function taking and returning the same data enum",
        )
    };
    let [param] = f.parameters.as_slice() else {
        return Err(invalid());
    };
    if f.is_generic()
        || f.is_async
        || f.const_only
        || f.allow_panic
        || param.mutable
        || param.reference
        || f.return_origins.is_reference()
        || f.raises.is_some()
        || f.infer_raises
    {
        return Err(invalid());
    }
    let input = project
        .resolve_type(owner, param.ty.as_ref().ok_or_else(invalid)?, f.pos, None)
        .map_err(|e| e.in_file(&module.source))?;
    let layout = match &input {
        Ty::Enum(layout) => layout.clone(),
        Ty::Nat => project.nat_layout(f.pos)?,
        _ => return Err(invalid()),
    };
    let family =
        Family::new(project, &layout).map_err(|e| error(project, owner, f.pos, f.name, e))?;
    if input == Ty::Nat && let Some(rec) = recursion(project, FunctionId::Free(owner, index)) {
        return Ok((layout, UnaryBody::Fold(rec.fold)));
    }
    let checked = check::typed_body(
        project,
        FunctionId::Free(owner, index),
        None,
        std::slice::from_ref(&input),
    )
    .map_err(|e| e.in_file(&module.source))?;
    if checked.steps[checked.outputs[0]].ty != input {
        return Err(invalid());
    }
    family
        .lower(&checked)
        .map(|body| (layout, body))
        .map_err(|e| error(project, owner, f.pos, f.name, e))
}

#[derive(Clone, Copy)]
enum Slot {
    Data(UnaryTerm),
    Boxed(UnaryTerm),
    Tag(i64),
    Flag(bool),
    Unit,
}

impl Family<'_> {
    // First keep the argument neutral, so e.g. succ(x) remains a constructor
    // application. Only inspecting its tag requires elimination. In that case
    // evaluate both constructor branches with an arbitrary predecessor.
    fn lower(&self, program: &Checked) -> Result<UnaryBody> {
        use Operator::*;
        let mut blocks = vec![vec![]; program.blocks.len()];
        for (id, step) in program.steps.iter().enumerate() {
            match &step.instruction {
                Instruction::BlockArgument(_) => continue,
                Instruction::Alias(_)
                | Instruction::Literal(Value::Bool(_) | Value::I64(_) | Value::Null) => {}
                Instruction::Apply(Variant(e, _), _) if e == self.layout => {}
                Instruction::Literal(Value::Nat(_))
                | Instruction::Apply(Nat(NatOp::Tag | NatOp::Succ | NatOp::Pred), _)
                    if self.is_nat() => {}
                Instruction::Apply(
                    BoxNew(_) | BoxTake(..) | BoxRead(_) | Owners(_) | Payload(..) | Eq
                    | Discriminant,
                    _,
                ) => {}
                _ => bail!(
                    "unsupported operation in data definition at {}:{}",
                    step.pos.line,
                    step.pos.column
                ),
            }
            blocks[step.block].push(id);
        }
        if let Some(term) = self.evaluate(program, &blocks, Open(0))? {
            return Ok(UnaryBody::Function(term));
        }
        let Some(Closed(base)) = self.evaluate(program, &blocks, Closed(0))? else {
            bail!("invalid base branch")
        };
        let step = self
            .evaluate(program, &blocks, Open(1))?
            .context("nested match on an unknown predecessor is not supported")?;
        Ok(UnaryBody::Cases { base, step })
    }

    fn evaluate(
        &self,
        p: &Checked,
        blocks: &[Vec<usize>],
        input: UnaryTerm,
    ) -> Result<Option<UnaryTerm>> {
        use Operator::*;
        use Slot::*;
        let mut slots = vec![Unit; p.steps.len()];
        let [arg] = p.blocks[0].arguments.as_slice() else {
            bail!("expected one data argument")
        };
        slots[*arg] = Data(input);
        let mut current = 0;
        let mut visited = vec![false; p.blocks.len()];
        loop {
            ensure!(
                !std::mem::replace(&mut visited[current], true),
                "loop in data definition"
            );
            for &id in &blocks[current] {
                slots[id] = match &p.steps[id].instruction {
                    Instruction::Alias(i) => slots[*i],
                    Instruction::Literal(Value::Bool(b)) => Flag(*b),
                    Instruction::Literal(Value::I64(i)) => Tag(*i),
                    Instruction::Literal(Value::Nat(n)) if n.as_str() == "0" => Data(Closed(0)),
                    Instruction::Literal(Value::Null) => Unit,
                    Instruction::Apply(op, args) => match (op, args.as_slice()) {
                        (Owners(_), _) => Unit,
                        (Variant(_, tag), []) if *tag != self.step => Data(Closed(0)),
                        (Variant(_, tag), [i]) if *tag == self.step => match slots[*i] {
                            Boxed(Open(n)) => Data(Open(n + 1)),
                            Boxed(Closed(n)) => Data(Closed(n + 1)),
                            _ => bail!("missing boxed predecessor"),
                        },
                        (BoxNew(_), [i]) if let Data(x) = slots[*i] => Boxed(x),
                        (BoxTake(..) | BoxRead(_), [i]) if let Boxed(x) = slots[*i] => Data(x),
                        (Nat(NatOp::Succ), [i]) => match slots[*i] {
                            Data(Open(n)) => Data(Open(n + 1)),
                            Data(Closed(n)) => Data(Closed(n + 1)),
                            _ => bail!("invalid successor"),
                        },
                        (Nat(NatOp::Pred), [i]) => match slots[*i] {
                            Data(Open(n)) if n > 0 => Data(Open(n - 1)),
                            Data(Closed(n)) if n > 0 => Data(Closed(n - 1)),
                            _ => bail!("invalid predecessor projection"),
                        },
                        (Discriminant | Nat(NatOp::Tag), [i]) => match slots[*i] {
                            Data(Open(0)) => return Ok(None),
                            Data(Closed(0)) => Tag((1 - self.step) as i64),
                            Data(_) => Tag(self.step as i64),
                            _ => bail!("invalid discriminant"),
                        },
                        (Eq, [i, j]) if let (Tag(x), Tag(y)) = (slots[*i], slots[*j]) => {
                            Flag(x == y)
                        }
                        (Payload(tag, 0), [i]) if *tag == self.step => match slots[*i] {
                            Data(Open(n)) if n > 0 => Boxed(Open(n - 1)),
                            Data(Closed(n)) if n > 0 => Boxed(Closed(n - 1)),
                            _ => bail!("invalid predecessor projection"),
                        },
                        _ => bail!("unsupported operation in data definition"),
                    },
                    _ => bail!("unsupported instruction in data definition"),
                };
            }
            match p.blocks[current].end.as_ref() {
                Some(Terminator::Return) => {
                    let Data(term) = slots[p.outputs[0]] else {
                        bail!("missing constructor result")
                    };
                    return Ok(Some(term));
                }
                Some(Terminator::Jump { to, args }) => {
                    for (&dst, &src) in p.blocks[*to].arguments.iter().zip(args) {
                        slots[dst] = slots[src];
                    }
                    current = *to;
                }
                Some(Terminator::Branch { condition, yes, no })
                    if let Flag(b) = slots[*condition] =>
                {
                    current = if b { *yes } else { *no };
                }
                _ => bail!("unsupported control flow in data definition"),
            }
        }
    }
}
