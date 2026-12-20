//! Execute a closed, checked script. Acyclic functions are already inlined.
//! Check every block before the first print, including untaken branches.
use super::{
    Budget, Checked, Comptime, Destination, Diagnostic, Execution, Instruction, Interpreter,
    Operator, Position, Step, Terminator, Ty, Value, containers, equal, index_steps,
    scalar_operator,
};
use std::fmt::{self, Write};

const MAX_STEPS: usize = 1_000_000;
const MAX_OUTPUT_BYTES: usize = 64 * 1024;

struct LimitedText<'a> {
    text: &'a mut String,
    limit: usize,
}

impl Write for LimitedText<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.text.len().saturating_add(s.len()) > self.limit {
            return Err(fmt::Error);
        }
        self.text.push_str(s);
        Ok(())
    }
}

fn validate_step(step: &Step, steps: &[Step]) -> Result<(), Diagnostic> {
    use Operator::*;
    let message = if !Destination::Script.accepts(&step.ty) {
        // Show the AirR type, without the internal layout of every field.
        format!(
            "The single-file interpreter does not support {:?}.",
            step.ty
        )
    } else {
        match &step.instruction {
            #[cfg(feature = "ts")]
            Instruction::TsCall(..) => "TypeScript calls require the TypeScript backend.".into(),
            Instruction::Literal(_) | Instruction::Alias(_) | Instruction::BlockArgument(_) => {
                return Ok(());
            }
            Instruction::Apply(op, args)
                if scalar_operator(op) && !matches!(step.ty, Ty::Vector(_))
                    || containers::supported(op, args, steps) =>
            {
                return Ok(());
            }
            Instruction::Apply(Index, args) if matches!(steps[args[1]].ty, Ty::Vector(_)) => {
                return Ok(());
            }
            Instruction::Apply(Index | SetElement, args)
                if steps[args[0]].ty.array_parts().is_some() =>
            {
                return Ok(());
            }
            Instruction::Apply(
                Construct(_)
                | Field(_)
                | Closure(_)
                | Capture(_)
                | Variant(..)
                | Discriminant
                | Payload(..)
                | CheckResult { .. }
                | Unwrap
                | CheckedInteger(..)
                | AddOverflows
                | SubOverflows
                | MulOverflows
                | CheckedI64
                | CheckedF64
                | AsF64
                | ParseIntParts
                | ParseUsizeParts
                | Owners(_)
                | Nat(_),
                _,
            ) => return Ok(()),
            Instruction::Apply(Print | Assert | AssertEq | AssertNe | Nchar | StringLen, _) => {
                return Ok(());
            }
            Instruction::Apply(Call(_), _) => "Recursive calls require the native compiler.".into(),
            Instruction::Apply(Format(_), _) => return Ok(()),
            Instruction::Apply(PrintFormatted(kind, _), _) if !kind.stderr() => return Ok(()),
            Instruction::Apply(PrintFormatted(kind, _), _) => format!(
                "{}! writes to stderr and requires the native compiler. Use println! here.",
                kind.name()
            ),
            Instruction::RustCall(f, _) => format!("{} requires the native compiler.", f.display),
            Instruction::Apply(_, _) => "This operation requires the native compiler.".into(),
        }
    };
    Err(Diagnostic::new("BackendError", step.pos, message).in_file(&step.source))
}

fn validate(program: &Checked) -> Result<(), Diagnostic> {
    if program.is_async || !program.workers.is_empty() {
        return Err(Diagnostic::new(
            "BackendError",
            Position::START,
            "async and parallel scripts require the native compiler",
        ));
    }
    // Diagnose the panic itself before its generated formatting instructions.
    for block in &program.blocks {
        if let Some(Terminator::Panic(id)) = block.end {
            let message = &program.steps[id];
            return Err(Diagnostic::new(
                "BackendError",
                message.pos,
                "panic! requires the native compiler",
            )
            .in_file(&message.source));
        }
    }
    program
        .steps
        .iter()
        .try_for_each(|step| validate_step(step, &program.steps))
}

pub(crate) fn interpret(program: &Checked, stdout: &mut String) -> Result<(), Diagnostic> {
    validate(program)?;
    let mut blocks = Vec::new();
    index_steps(&mut blocks, program.blocks.len(), &program.steps, 0);
    let mut interpreter = Interpreter {
        budget: Budget {
            script: true,
            ..Budget::new(Comptime {
                max_steps: MAX_STEPS,
                max_value_bytes: 4 * 1024 * 1024,
                ..Default::default()
            })
        },
        ..Default::default()
    };
    interpreter.plan_moves(program);
    interpreter.run(
        &program.steps,
        &program.blocks,
        &blocks,
        Execution::Script {
            stdout,
            setup_steps: program.setup_steps,
        },
    )?;
    Ok(())
}

pub(super) fn step_limit(step: Option<&Step>) -> Diagnostic {
    let pos = step.map_or(Position::START, |s| s.pos);
    let error = Diagnostic::new(
        "LimitError",
        pos,
        format!("script step limit exceeded ({MAX_STEPS})"),
    );
    match step {
        Some(step) => error.in_file(&step.source),
        None => error,
    }
}

impl Interpreter {
    pub(super) fn script_step(
        &mut self,
        id: usize,
        step: &Step,
        stdout: &mut String,
    ) -> Result<Value, Diagnostic> {
        use Operator::*;
        let error = |kind, why: String| Diagnostic::new(kind, step.pos, why).in_file(&step.source);
        if let Instruction::Apply(op, args) = &step.instruction {
            match (op, args.as_slice()) {
                (Print | PrintFormatted(..), _) => {
                    let start = stdout.len();
                    let mut out = LimitedText {
                        text: stdout,
                        limit: MAX_OUTPUT_BYTES,
                    };
                    let written = if let PrintFormatted(kind, plan) = op {
                        plan.write(&mut out, args.iter().map(|&i| &self.values[i]))
                            .and_then(|_| {
                                if kind.newline() {
                                    out.write_char('\n')
                                } else {
                                    Ok(())
                                }
                            })
                    } else {
                        writeln!(out, "{}", self.values[args[0]])
                    };
                    if written.is_err() {
                        stdout.truncate(start);
                        return Err(error("LimitError", "script output exceeds 64 KiB".into()));
                    }
                    return Ok(if *op == Print {
                        self.values[args[0]].clone()
                    } else {
                        Value::Null
                    });
                }
                (Format(plan), _) => {
                    let mut text = String::new();
                    let limit = self.budget.max_value_bytes;
                    let mut out = LimitedText {
                        text: &mut text,
                        limit,
                    };
                    plan.write(&mut out, args.iter().map(|&i| &self.values[i]))
                        .map_err(|_| {
                            error("LimitError", format!("script value exceeds {limit} bytes"))
                        })?;
                    return Ok(Value::String(text.into()));
                }
                (CheckResult { diagnostic }, &[arg]) => {
                    let Value::Variant(_, tag, fields) = &self.values[arg] else {
                        unreachable!("checked Result")
                    };
                    if *tag != 0 {
                        return Err(error(diagnostic.kind(), diagnostic.message(&fields.0[0])));
                    }
                    return Ok(Value::Null);
                }
                (Unwrap, &[arg]) => {
                    let Value::Variant(ty, tag, fields) = &self.values[arg] else {
                        unreachable!("checked Option or Result")
                    };
                    if *tag != 0 {
                        let message = if ty.0.name == "Result" {
                            "called Result::unwrap on Err"
                        } else {
                            "called Option::unwrap on None"
                        };
                        return Err(error("Panic", message.into()));
                    }
                    return Ok(fields.0[0].clone());
                }
                (Assert, &[arg]) => {
                    if self.values[arg] != Value::Bool(true) {
                        return Err(error(
                            "AssertionError",
                            "expected true, actual false".into(),
                        ));
                    }
                    return Ok(Value::Null);
                }
                (AssertEq | AssertNe, &[a, b]) => {
                    let (actual, expected) = (&self.values[a], &self.values[b]);
                    if equal(actual, expected) != (*op == AssertEq) {
                        let prefix = if *op == AssertEq {
                            ""
                        } else {
                            "a value different from "
                        };
                        let why = format!("expected {prefix}{expected}, actual {actual}");
                        return Err(error("AssertionError", why));
                    }
                    return Ok(Value::Null);
                }
                _ => {}
            }
        }
        self.step(id, step).map_err(|mut e| {
            if e.kind == "OverflowError" {
                e.message = match &step.instruction {
                    Instruction::Apply(Div | Rem, _) => "integer quotient outside i64 range",
                    Instruction::Apply(ShiftLeft | ShiftRight, _) => step.ty.shift_message(),
                    _ => step.ty.overflow_message(),
                }
                .into();
            }
            e
        })
    }
}
