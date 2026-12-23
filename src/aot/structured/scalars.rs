//! Scalar operations with a direct Rust equivalent.
use super::*;

impl Value {
    // Both unsuffixed and explicitly typed i64 literals have a canonical
    // spelling here. Never specialize a parameter from one checked call.
    pub(super) fn integer_literal(&self) -> Option<i64> {
        if self.local || self.fallible || self.ty != Ty::I64 {
            return None;
        }
        let digits = self.code.strip_suffix("i64")?;
        digits.strip_suffix('_').unwrap_or(digits).parse().ok()
    }
}

impl Operand<'_, '_> {
    // Both print statements and comparisons can borrow their string inputs.
    pub(super) fn display_input(self) -> Option<Value> {
        match self {
            Self::Text(s) => Some(Value::new(format!("{s:?}"), Ty::String)),
            Self::Alias(place, ty) => Some(place.read(ty)),
            Self::BorrowedStr {
                value,
                stable: true,
            } => Some(value),
            other => other.value(),
        }
    }
}

// Only use Rust's derived Debug when both equality and the printed form
// agree with AirR. User-defined comparisons require the checked instructions.
pub(super) fn native_debug(ty: &Ty) -> bool {
    match ty {
        Ty::I64 | Ty::Usize | Ty::U8 | Ty::Bool | Ty::String | Ty::Char | Ty::F64 => true,
        Ty::Vector(el) => native_vector(ty) && native_debug(&el.ty()),
        _ => {
            option_item(ty).is_some_and(native_debug)
                || ty.tuple_fields().is_some_and(|fields| {
                    (1..=12).contains(&fields.len()) && fields.iter().all(native_debug)
                })
        }
    }
}

impl Emitter<'_, '_> {
    pub(super) fn comparison_assertion(
        &self,
        op: &Operator,
        step: &Step,
        actual: Operand<'_, '_>,
        expected: Operand<'_, '_>,
    ) -> Option<Value> {
        if !matches!(&step.instruction, Instruction::Apply(checked, _) if checked == op) {
            return None;
        }
        let literal = matches!(expected, Operand::Text(_));
        let a = actual.display_input()?;
        let b = expected.display_input()?;
        if a.ty != b.ty {
            return None;
        }
        let (mismatch, text) = if *op == Operator::AssertEq {
            ("!=", "expected ")
        } else {
            ("==", "expected a value different from ")
        };
        let prefix = self.diagnostics.at(
            Diagnostic::new("AssertionError", step.pos, text),
            &step.artifact_source,
        );
        if a.ty == Ty::Null {
            let result = if *op == Operator::AssertNe {
                let message = format!("{prefix}NULL, actual NULL");
                format!("Err::<(), _>({message:?})?")
            } else {
                "()".into()
            };
            return Some(Value {
                code: format!("{{ let _ = ({}, {}); {result} }}", a.code, b.code),
                ty: Ty::Null,
                local: false,
                fallible: a.fallible || b.fallible || *op == Operator::AssertNe,
            });
        }
        let template = match &a.ty {
            Ty::RustNumber(_) | Ty::Nat => "{}",
            ty if native_debug(ty) => "{:?}",
            _ => return None,
        };
        // Evaluate both sides once, even on failure. Copy scalars before a
        // later argument may write to the same storage. Borrow owned values.
        let inputs = if rust_copy(&a.ty) {
            format!("({}, {})", a.code, b.code)
        } else if !literal && places::needs_snapshot(&a, &b) {
            format!("(&{}.clone(), &({}))", a.receiver(), b.code)
        } else {
            format!("(&({}), &({}))", a.code, b.code)
        };
        let code = format!(
            r#"{{ let (actual, expected) = {inputs}; if actual {mismatch} expected {{ return Err(format!("{{}}{template}, actual {template}", {prefix:?}, expected, actual).into()); }} }}"#
        );
        Some(Value {
            code,
            ty: Ty::Null,
            local: false,
            fallible: true,
        })
    }

    // Resolve the standard trait, including renamed imports. A user function
    // with the same spelling must still go through ordinary call lowering.
    pub(super) fn math_operator(&self, site: &SourceSite) -> Option<Operator> {
        match site.target {
            Some(Target::Builtin(ref op @ (Operator::Sqrt | Operator::AbsF64))) => Some(op.clone()),
            Some(Target::Item(item @ Item::TraitMethod(id, _))) => {
                let (path, op) = match self.project.trait_decl(id).name {
                    "Sqrt" => (["math", "Sqrt", "sqrt"], Operator::Sqrt),
                    "Abs" => (["math", "Abs", "abs"], Operator::AbsF64),
                    _ => return None,
                };
                (self.project.std_item(&path, Position::START).ok()? == item).then_some(op)
            }
            _ => None,
        }
    }

    pub(super) fn scalar_math(
        &self,
        op: Operator,
        arg: Value,
        frame: &Checked,
        site: &SourceSite,
    ) -> Option<Value> {
        let step = &frame.steps[site.value];
        let mut fallible = arg.fallible;
        let code = match (&op, &arg.ty) {
            (Operator::Sqrt, Ty::F64) => format!("{}.sqrt()", arg.receiver()),
            (Operator::AbsF64, Ty::F64) => format!("{}.abs()", arg.receiver()),
            (Operator::Sqrt, Ty::I64)
                if arg
                    .integer_literal()
                    .and_then(crate::host_std::exact_f64)
                    .is_some() =>
            {
                format!("({} as f64).sqrt()", arg.code)
            }
            (Operator::Sqrt, Ty::I64) => {
                let Instruction::Apply(Operator::Sqrt, inputs) = &step.instruction else {
                    return None;
                };
                let cast = &frame.steps[inputs[0]];
                if !matches!(
                    cast.instruction,
                    Instruction::Apply(Operator::CheckedF64, _)
                ) {
                    return None;
                }
                let message = self.diagnostic(
                    cast,
                    "PrecisionLossError",
                    "i64 cannot be represented exactly as f64",
                );
                fallible = true;
                format!(
                    "airr_host_std::exact_f64({}).ok_or({message})?.sqrt()",
                    arg.code
                )
            }
            (Operator::AbsF64, Ty::I64) => {
                // The standard signed implementation returns a typed error.
                // Reuse the checked negation's location, including in modules.
                let (ok, err) = result_items(&step.ty)?;
                if *ok != Ty::I64 || !self.project.is_overflow_error(err) {
                    return None;
                }
                let caller = step.caller.as_ref()?;
                let neg = frame.steps[..site.value].iter().rev().find(|s| {
                    s.overflow_guard.is_some()
                        && matches!(s.instruction, Instruction::Apply(Operator::Neg, _))
                        && s.caller
                            .as_ref()
                            .is_some_and(|c| std::rc::Rc::ptr_eq(c, caller))
                })?;
                let message = self.diagnostic(neg, "OverflowError", "result outside i64 range");
                let error = self.rust_type(err)?;
                format!("{}.checked_abs().ok_or({error}({message}))", arg.receiver())
            }
            _ => return None,
        };
        Some(Value {
            code,
            ty: step.ty.clone(),
            local: false,
            fallible,
        })
    }

    pub(super) fn fixed(
        &self,
        step: &Step,
        first: Value,
        second: Value,
        labels: &[Option<&str>],
    ) -> Option<Value> {
        let reversed = matches!(labels, [Some("digits"), _] | [_, Some("x")]);
        let (number, digits) = if reversed {
            (&second, &first)
        } else {
            (&first, &second)
        };
        if !number.ty.numeric() || digits.ty != Ty::I64 {
            return None;
        }
        // Only a literal precision can be removed from the evaluation order.
        // Integers stay exact even outside the range representable by f64.
        let code = if let Some(n) = digits.integer_literal().and_then(|n| u16::try_from(n).ok()) {
            let x = &number.code;
            match (&number.ty, n) {
                (Ty::I64, 0) => format!("{}.to_string()", number.receiver()),
                (Ty::I64, _) => format!(r#"format!("{{}}.{{:0<{n}}}", {x}, "")"#),
                _ => format!(r#"format!("{{:.{n}}}", {x})"#),
            }
        } else {
            // Both arguments run before the range check, in source order.
            let names = if reversed { "digits, x" } else { "x, digits" };
            let prefix = self.diagnostics.at(
                Diagnostic::new("ArgumentError", step.pos, ""),
                &step.artifact_source,
            );
            let text = if number.ty == Ty::I64 {
                r#"if digits == 0 { x.to_string() } else { format!("{x}.{:0<digits$}", "") }"#
            } else {
                r#"format!("{x:.digits$}")"#
            };
            let code = format!(
                r#"{{ let ({names}) = ({}, {}); let digits = airr_host_std::fixed_digits(digits).map_err(|e| format!("{{}}{{e}}", {prefix:?}))?; {text} }}"#,
                first.code, second.code
            );
            return Some(Value {
                code,
                ty: Ty::String,
                local: false,
                fallible: true,
            });
        };
        Some(Value {
            code,
            ty: Ty::String,
            local: false,
            fallible: number.fallible,
        })
    }
}
