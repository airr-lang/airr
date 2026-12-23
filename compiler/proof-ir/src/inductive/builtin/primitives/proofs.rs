//! The recursive equations refer to these proofs by name. Build them in
//! the same arena, before either kernel checking or source elaboration.
use super::*;
use primitive::proofs::{self, division, order, remainder};

pub(super) fn build(m: &mut Terms, layer: LibraryLayer) -> Result<()> {
    use LibraryLayer::*;
    if layer >= Logic {
        proofs::truth(m);
        logic::projections(m)?;
        m.signature("True.rec", 0, &["?motive", "t", "intro", "t"])?;
    }
    if layer >= Order {
        proofs::below(m);
        order::logic(m);
        order::transitive(m);
        remainder::alternatives(m);
        notation::greater_than(m)?;
        annotations::order(m)?;
        logic::build(m)?;
        m.signature("Eq.symm", 0, &["?α", "?a", "?b", "h"])?;
        m.signature("congrArg", 0, &["?α", "?β", "?a₁", "?a₂", "f", ARROW, "h"])?;
        m.signature(
            "Or.elim",
            0,
            &["?a", "?b", "?c", "h", "left", ARROW, "right", ARROW],
        )?;
        m.signature("Nat.le_refl", 0, &["n"])?;
        m.signature("Nat.le_succ_of_le", 0, &["?n", "?m", "h"])?;
        for name in ["Nat.le_trans", "Nat.lt_of_lt_of_le"] {
            m.signature(name, 0, &["?n", "?m", "?k", ARROW, ARROW])?;
        }
    }
    if layer >= Distributivity {
        logic::integers(m)?;
        division::cancel(m);
        integers::difference(m)?;
        order::constructor_equality(m);
        order::matching(m);
        order::comparison(m);
        remainder::equality(m);
        annotations::decisions(m)?;
        m.signature("Nat.ne_of_beq_eq_false", 0, &["?n", "?m", ARROW])?;
    }
    if layer >= Counting {
        remainder::branches(m);
        division::build(m);
        remainder::comparison(m);
        remainder::positive(m);
        annotations::comparison(m)?;
        logic::conditionals(m)?;
        m.signature("Nat.not_succ_le_zero", 0, &["n", ARROW])?;
        m.signature("Nat.le_of_lt_succ", 0, &["?m", "?n", ARROW])?;
        m.signature("Nat.not_lt_zero", 0, &["n"])?;
        m.signature("Nat.zero_lt_succ", 0, &["n"])?;
        m.signature(
            "Nat.eq_or_lt_of_le",
            0,
            &[
                "?n",
                &scoped("x", 3_439_784_135, 21),
                &scoped("x", 3_439_784_135, 22),
            ],
        )?;
    }
    if layer >= IntegerOrder {
        remainder::mod_bound(m);
        annotations::modulo(m)?;
        m.signature("Nat.modCore_lt", 0, &["?x", "?y", "hy"])?;
        m.signature("Nat.mod_lt", 0, &["x", "?y", "hy"])?;
    }
    Ok(())
}
