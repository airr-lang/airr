//! Strict scalar rewrites are attached to a verified function and source
//! operation. Retain the LHS once and delete only a checked primitive literal.
use super::*;
use crate::{
    cfg::{RewriteMode, VcMode},
    value::{RustNumber, Value as Literal},
};
use airr_proof_ir::vc::float::Format;

impl Emitter<'_, '_> {
    pub(super) fn float_identity(&self, nodes: &[(Expr<'_>, Position)], i: usize, ty: &Ty) -> bool {
        let cfg = &self.project.cfg;
        if !cfg.release()
            || cfg.rewrite_mode != RewriteMode::Search
            || cfg.validator.is_some()
            || cfg.vc == VcMode::Z3Only
            || i == 0
        {
            return false;
        }
        let (Expr::Binary(op), pos) = &nodes[i] else {
            return false;
        };
        if !matches!(
            op,
            Operator::Add | Operator::Sub | Operator::Mul | Operator::Div
        ) || !matches!(nodes[i - 1].0, Expr::Number { .. } | Expr::TypedNumber(_))
        {
            return false;
        }
        let format = match ty {
            Ty::F64 => Format::F64,
            Ty::RustNumber(RustNumber::F32) => Format::F32,
            _ => return false,
        };
        let Some((frame, site)) = self.site_in_frame(*pos) else {
            return false;
        };
        let step = &frame.steps[site.value];
        let Instruction::Apply(actual, args) = &step.instruction else {
            return false;
        };
        let [lhs, rhs] = args[..] else {
            return false;
        };
        if actual != op
            || step.ty != *ty
            || frame.steps[lhs].ty != *ty
            || frame.steps[rhs].ty != *ty
        {
            return false;
        }
        let bits = match (&frame.steps[rhs].instruction, format) {
            (Instruction::Literal(Literal::F32(raw)), Format::F32) => u64::from(*raw),
            (Instruction::Literal(Literal::F64(raw)), Format::F64) => *raw,
            _ => return false,
        };
        let accepted = self.caller.get().is_some_and(|caller| {
            self.project.contracts.borrow().float_identity(
                self.module,
                caller,
                *pos,
                format,
                op,
                format.rank(bits),
            )
        });
        if cfg.explain_rewrites {
            eprintln!(
                "rewrite mode=search float={} site={}:{} removed={} reason={}",
                format.name(),
                pos.line,
                pos.column,
                u8::from(accepted),
                if accepted {
                    "verified_identity"
                } else {
                    "strict_rounding"
                }
            );
        }
        accepted
    }
}
