//! Check claims against the typed body, including inlined calls and error arms.
//! Only values with known destruction behavior may cross a checked scope.
use super::{Compiler, Diagnostic, Operator, Ty};
use crate::check::{Instruction, Terminator};
use crate::parser::Function;
use crate::rust_crates::Guarantee;

fn known_storage(ty: &Ty, no_alloc: bool) -> bool {
    match ty {
        Ty::I64
        | Ty::Usize
        | Ty::U8
        | Ty::Bool
        | Ty::F64
        | Ty::Null
        | Ty::Char
        | Ty::RustNumber(_) => true,
        Ty::String => !no_alloc,
        Ty::Vector(element) => !no_alloc && known_storage(&element.ty(), false),
        Ty::Enum(e) => {
            e.0.variants
                .iter()
                .flat_map(|v| &v.fields)
                .all(|t| known_storage(t, no_alloc))
        }
        Ty::Struct(s)
            if (s.0.module != "<builtin>" || s.is_tuple())
                && s.rust_path().is_none()
                && s.opaque_path().is_none()
                && s.arena_element().is_none() =>
        {
            s.0.fields.iter().all(|f| known_storage(&f.ty, no_alloc))
        }
        _ => false,
    }
}

// These operators only touch their arguments. The caller separately checks
// result storage, implicit error construction and externally writable inputs.
pub(super) fn local(op: &Operator, no_alloc: bool) -> bool {
    use Operator::*;
    match op {
        Add | Sub | Mul | Div | Rem | Neg | Pos | Not | BitAnd | BitOr | BitXor | BitNot
        | LeadingZeros | TrailingZeros | ScalarCast(_)
        | CheckedInteger(..) | SaturatingInteger(_)
        | ShiftLeft | ShiftRight | Eq | Ne | Lt | Le | Gt | Ge | WrappingAdd | WrappingSub
        | WrappingMul | AddOverflows | SubOverflows | MulOverflows | CheckedI64 | CheckedF64
        | CheckedU8 | CheckedLength | AsF64 | IsNan | IsFinite | Sqrt | AbsF64 | FloatTotalCmp
        | Construct(_) | Field(_) | Variant(..) | Discriminant | Payload(..) | Length
        | StringLen | StringCmp | Index | SetElement | StoreElement => true,
        Vector | Append | Filled(_) | Repeat | Slice | SetRange | Format(_) | Paste0 | JoinText
        | BorrowStr | StartsWith | StringRange(_) | FormatFixed => !no_alloc,
        _ => false,
    }
}

impl Compiler<'_, '_> {
    pub(super) fn verify_effect_guarantees(
        &self,
        function: &Function<'_>,
        result: usize,
    ) -> Result<(), Diagnostic> {
        if function.pure && function.parameters.iter().any(|p| p.mutable) {
            return Err(Diagnostic::new(
                "EffectError",
                function.pos,
                "#[pure] cannot expose writable caller storage",
            ));
        }
        if function.no_alloc
            && function
                .parameters
                .iter()
                .zip(&self.blocks[0].arguments)
                .any(|(p, &id)| {
                    matches!(self.steps[id].ty, Ty::Vector(_)) && !p.reference && !p.mutable
                })
        {
            return Err(Diagnostic::new(
                "EffectError",
                function.pos,
                "#[no_alloc] requires a borrowed vector parameter",
            ));
        }
        let claim = if function.no_alloc {
            "#[no_alloc]"
        } else {
            "#[pure]"
        };
        if self
            .blocks
            .iter()
            .any(|b| matches!(b.end, Some(Terminator::Panic(id)) if !self.plan_messages.contains(&id)))
        {
            return Err(Diagnostic::new(
                "EffectError",
                function.pos,
                format!("{claim} cannot verify panic cleanup"),
            ));
        }
        if function.no_alloc {
            self.visit_effects(0, |kind, step| {
                Err(Diagnostic::new(
                    "EffectError",
                    step.pos,
                    format!("#[no_alloc] cannot rule out allocation on the {kind} path"),
                )
                .in_file(&step.source))
            })?;
        }
        for (id, step) in self.steps.iter().enumerate() {
            if step.analysis_only || self.plan_messages.contains(&id) {
                continue;
            }
            let fail = |reason: &str| {
                Diagnostic::new(
                    "EffectError",
                    step.pos,
                    format!("{}: {reason}", function.name),
                )
                .in_file(&step.source)
            };
            match &step.instruction {
                Instruction::Apply(
                    Operator::AddOverflows | Operator::SubOverflows | Operator::MulOverflows,
                    _,
                ) if function.no_alloc => {
                    return Err(fail(
                        "#[no_alloc] cannot rule out allocation on the OverflowError path",
                    ));
                }
                #[cfg(feature = "ts")]
                Instruction::TsCall(..) => {
                    return Err(fail(&format!("{claim} cannot verify a TypeScript call")));
                }
                Instruction::RustCall(f, _) => {
                    let effects = f.call_effects();
                    if function.pure && effects.pure != Guarantee::Verified {
                        return Err(fail("#[pure] requires a verified pure Rust call"));
                    }
                    if function.no_alloc && effects.no_alloc != Guarantee::Verified {
                        return Err(fail(
                            "#[no_alloc] requires an allocation-free Rust call including conversions",
                        ));
                    }
                    if effects.no_panic != Guarantee::Verified || f.callback.is_some() {
                        return Err(fail(&format!(
                            "{claim} cannot verify native callback or panic cleanup"
                        )));
                    }
                }
                Instruction::Apply(op, _) if !local(op, function.no_alloc) => {
                    return Err(fail(&format!("{claim} cannot verify operation {op:?}")));
                }
                _ => {}
            }
            // These are intermediate buffer versions or temporary element
            // reads. The storage pass must prove moves and borrowed loads
            // before a function can claim zero allocations.
            if function.no_alloc
                && (step.allocation_bound
                    || step.block == 0 && matches!(step.instruction, Instruction::BlockArgument(_)))
            {
                match (&step.ty, &step.instruction) {
                    (
                        Ty::Vector(e),
                        Instruction::BlockArgument(_)
                        | Instruction::Alias(_)
                        | Instruction::Apply(Operator::SetElement | Operator::StoreElement, _),
                    ) if crate::storage::borrowable_element(&e.ty()) => continue,
                    (ty, Instruction::Apply(Operator::Index, _))
                        if step.allocation_bound && crate::storage::borrowable_element(ty) =>
                    {
                        continue;
                    }
                    _ => {}
                }
            }
            if !known_storage(&step.ty, function.no_alloc) {
                return Err(fail(&format!(
                    "{claim} cannot verify storage or cleanup for {:?}",
                    step.ty
                )));
            }
        }
        // An element containing a String may only be accessed in place.
        // Returning a borrowed vector or an element by value can clone it.
        if function.no_alloc && !known_storage(&self.steps[result].ty, true) {
            return Err(Diagnostic::new(
                "EffectError",
                function.pos,
                "#[no_alloc] cannot verify storage for the returned value",
            ));
        }
        Ok(())
    }
}
