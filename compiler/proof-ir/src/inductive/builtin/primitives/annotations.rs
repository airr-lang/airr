//! Init binder annotations for the recursive decision proofs. Numeric
//! scopes distinguish the binders introduced by different pattern matches.
//! Only the frontend uses these annotations. They do not affect reduction.
use super::*;

pub(super) fn order(m: &mut Terms) -> Result<()> {
    let hidden = "?a._@._internal._hyg.0";
    let ih = "a_ih._@._internal._hyg.0";
    let ih_20 = &scoped("ih", 3_619_057_954, 20);
    let x_16 = &scoped("x", 2_514_409_987, 16);
    let x_17 = &scoped("x", 2_514_409_987, 17);
    m.signature(
        "Nat.le.below",
        0,
        &["?n", "?motive", ARROW, "t", hidden, "t"],
    )?;
    m.signature("Nat.le.below.refl", 0, &["?n", "?motive", ARROW, "t"])?;
    m.signature(
        "Nat.le.below.step",
        0,
        &["?n", "?motive", ARROW, "t", "?m", ARROW, ih_20, ih],
    )?;
    m.signature(
        "Nat.le.below.rec",
        0,
        &[
            "?n",
            "?motive",
            ARROW,
            "t",
            "?motive",
            hidden,
            "t",
            "t",
            "refl",
            "step",
            "?m",
            ARROW,
            ih_20,
            ih,
            &scoped("ih_ih", 3_619_057_954, 20),
            hidden,
            "?t",
            "t",
        ],
    )?;
    m.signature(
        "Eq.casesOn",
        0,
        &["?α", hidden, "?motive", ARROW, "t", hidden, "t", "refl"],
    )?;
    m.signature("rfl", 0, &["?α", "?a"])?;
    m.signature(
        "Eq.ndrec",
        0,
        &["?α", "?a", "?motive", ARROW, "m", "?b", "h"],
    )?;
    m.signature("cast", 0, &["?α", "?β", "h", "a"])?;
    m.signature("eq_of_heq", 0, &["?α", "?a", "?a'", "h"])?;
    m.signature("absurd", 0, &["?a", "?b", "h₁", "h₂"])?;
    m.signature(
        "Nat.le.brecOn",
        0,
        &[
            "?n",
            "?motive",
            ARROW,
            "t",
            hidden,
            "t",
            "F_1",
            ARROW,
            "t",
            &scoped("x", 3_619_057_954, 21),
        ],
    )?;
    m.signature(
        "Nat.le.below.casesOn",
        0,
        &[
            "?n", "?motive", ARROW, "t", "?motive", hidden, "t", "t", hidden, "?t", "t", "refl",
            "step", "?m", ARROW, ih_20, ih,
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.le_trans.match_1_10",
        0,
        &[
            "?n",
            "?m",
            "funType_1",
            "?k",
            x_16,
            x_17,
            "motive",
            &scoped("k", 2_514_409_987, 46),
            &prelude(2_514_409_987, 16, 35),
            &prelude(2_514_409_987, 17, 38),
            "below",
            "?k",
            x_17,
            x_16,
            &scoped("k", 2_514_409_987, 46),
            &prelude(2_514_409_987, 16, 35),
            &prelude(2_514_409_987, 17, 38),
            "below",
            "?k",
            x_17,
            x_16,
            "h_1",
            "h",
            "?k",
            x_17,
            x_16,
            "h_2",
            "h₁",
            &scoped("m", 2_514_409_987, 71),
            "h₂",
            ih_20,
            "?k",
            x_17,
            x_16,
            ih,
            x_16,
            "?k",
            x_17,
            x_16,
        ],
    )?;
    for path in ["Or.casesOn", "_private.Init.Prelude.0.Or.elim.match_1_1"] {
        m.signature(
            path,
            0,
            &["?a", "?b", "?motive", "t", "t", "inl", "h", "inr", "h"],
        )?;
    }
    m.signature("id", 1, &["?α", "a"])?;
    m.definition_body("id", &["?α", "a"])?;
    m.signature("Or.resolve_right", 0, &["?a", "?b", "h", "nb"])?;
    m.signature("GE.ge", 1, &["?α", "@self", ARROW, ARROW])?;
    m.definition_body(
        "GE.ge",
        &["?α", &scoped("@inst", 1_058_783_946, 3), "a", "b"],
    )?;
    Ok(())
}

pub(super) fn decisions(m: &mut Terms) -> Result<()> {
    let ih = "a_ih._@._internal._hyg.0";
    let x_10 = &scoped("x", 3_715_277_255, 10);
    let x_24 = &scoped("x", 3_170_508_661, 24);
    let x_25 = &scoped("x", 3_170_508_661, 25);
    let x_22 = &scoped("x", 2_965_355_525, 22);
    let x_17 = &scoped("x", 4_204_574_704, 17);
    let x_18 = &scoped("x", 4_204_574_704, 18);
    m.signature(
        "_private.Init.Prelude.0.noConfusion_of_Nat.aux._f",
        0,
        &[
            &scoped("x", 3_715_277_255, 13),
            "f",
            &scoped("x", 3_715_277_255, 13),
            x_10,
            x_10,
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.noConfusion_of_Nat.aux",
        0,
        &["a", x_10],
    )?;
    m.signature(
        "noConfusion_of_Nat",
        0,
        &["?α", "f", ARROW, "?a", "?b", "h", x_10],
    )?;
    m.signature("Bool.ctorIdx", 0, &[&scoped("x", 2_068_713_569, 3)])?;
    for path in ["Bool.noConfusionType", "Nat.noConfusionType"] {
        m.signature(path, 0, &["P", "t", "t"])?;
    }
    for path in ["Bool.noConfusion", "Nat.noConfusion"] {
        m.signature(path, 0, &["?P", "?t", "?t'", "eq"])?;
    }
    for path in [
        "_private.Init.Prelude.0.noConfusion_of_Nat.aux.match_1_1",
        "_private.Init.Prelude.0.Nat.zero_le.match_1_1",
        "_private.Init.Prelude.0.Nat.pred_le.match_1_1",
        "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_5",
    ] {
        m.signature(
            path,
            0,
            &[
                "motive",
                ARROW,
                &scoped("m", 3_672_051_305, 18),
                "h_1",
                "_",
                "succ",
                "n",
            ],
        )?;
    }
    for path in [
        "_private.Init.Prelude.0.Nat.le_of_ble_eq_true.match_1_1",
        "_private.Init.Prelude.0.Nat.ble_succ_eq_true.match_1_1",
    ] {
        m.signature(
            path,
            0,
            &[
                "motive",
                &scoped("n", 3_694_838_799, 27),
                &scoped("m", 3_694_838_799, 29),
                "h",
                &scoped("n", 3_694_838_799, 27),
                &scoped("m", 3_694_838_799, 29),
                "h",
                "h_1",
                &scoped("x", 3_694_838_799, 43),
                "h",
                "h_2",
                &scoped("n", 3_694_838_799, 59),
                &scoped("n", 3_694_838_799, 58),
                "h",
            ],
        )?;
    }
    for path in [
        "_private.Init.Prelude.0.Nat.ble_self_eq_true.match_1_1",
        "_private.Init.Prelude.0.Nat.not_succ_le_self.match_1_1",
    ] {
        m.signature(
            path,
            0,
            &[
                "motive",
                ARROW,
                &matcher("Data.Int.Basic", 3_241_868_368, 5, 16),
                "h_1",
                "_",
                "succ",
                "n",
            ],
        )?;
    }
    m.signature(
        "Nat.zero_le._f",
        0,
        &[
            &scoped("x", 800_929_555, 7),
            "f",
            &scoped("x", 800_929_555, 7),
        ],
    )?;
    for path in ["Nat.zero_le", "Nat.ble_self_eq_true"] {
        m.signature(path, 0, &["n"])?;
    }
    m.signature("Nat.succ_le_succ", 0, &["?n", "?m", ARROW])?;
    m.signature(
        "Nat.le_of_ble_eq_true._f",
        0,
        &["?n", "f", "?n", "?m", "h", "?m", "h"],
    )?;
    for path in [
        "Nat.le_of_ble_eq_true",
        "Nat.ble_eq_true_of_le",
        "Nat.not_le_of_not_ble_eq_true",
    ] {
        m.signature(path, 0, &["?n", "?m", "h"])?;
    }
    m.signature(
        "Nat.ble_self_eq_true._f",
        0,
        &[
            &scoped("x", 3_978_381_971, 11),
            "f",
            &scoped("x", 3_978_381_971, 11),
        ],
    )?;
    m.signature(
        "Nat.ble_succ_eq_true._f",
        0,
        &[
            &scoped("x", 3_170_508_661, 23),
            "f",
            &scoped("x", 3_170_508_661, 23),
            x_24,
            x_25,
            x_24,
            x_25,
        ],
    )?;
    m.signature("Nat.ble_succ_eq_true", 0, &["?n", x_24, x_25])?;
    for path in ["Nat.decLe._proof_1", "Nat.decEq._proof_1"] {
        m.signature(path, 0, &["n", "m"])?;
    }
    for path in [
        "_private.Init.Prelude.0.Nat.succ_le_succ.match_1_7",
        "_private.Init.Prelude.0.Nat.ble_eq_true_of_le.match_1_7",
    ] {
        m.signature(
            path,
            0,
            &[
                "?n",
                "funType_1",
                &prelude(3_439_784_135, 21, 50),
                &prelude(3_439_784_135, 22, 53),
                "motive",
                &scoped("m", 2_965_355_525, 39),
                &prelude(2_965_355_525, 22, 33),
                "below",
                "?m",
                x_22,
                &scoped("m", 2_965_355_525, 39),
                &prelude(2_965_355_525, 22, 33),
                "below",
                "?m",
                x_22,
                "h_1",
                "_",
                "?m",
                x_22,
                "h_2",
                &scoped("m", 2_965_355_525, 59),
                "h",
                &scoped("ih", 3_619_057_954, 20),
                "?m",
                x_22,
                ih,
                "?m",
                x_22,
            ],
        )?;
    }
    m.signature(
        "_private.Init.Prelude.0.Nat.eq_of_beq_eq_true.match_1_1",
        0,
        &[
            "motive",
            &prelude(4_204_574_704, 16, 43),
            &prelude(4_204_574_704, 17, 46),
            &prelude(4_204_574_704, 18, 49),
            &prelude(4_204_574_704, 16, 43),
            &prelude(4_204_574_704, 17, 46),
            &prelude(4_204_574_704, 18, 49),
            "h_1",
            &scoped("x", 4_204_574_704, 59),
            "h_2",
            &scoped("n", 4_204_574_704, 74),
            "h",
            "h_3",
            &scoped("n", 4_204_574_704, 90),
            "h",
            "h_4",
            "n",
            "m",
            "h",
        ],
    )?;
    m.signature(
        "Nat.eq_of_beq_eq_true._f",
        0,
        &[
            &scoped("x", 4_204_574_704, 16),
            "f",
            &scoped("x", 4_204_574_704, 16),
            x_17,
            x_18,
            x_17,
            x_18,
        ],
    )?;
    m.signature("Nat.eq_of_beq_eq_true", 0, &["?n", x_17, x_18])?;
    m.signature(
        "_private.Init.Prelude.0.Nat.ne_of_beq_eq_false.match_1_1",
        0,
        &[
            "motive",
            &prelude(2_553_121_238, 19, 54),
            &prelude(2_553_121_238, 20, 57),
            &prelude(2_553_121_238, 21, 60),
            &prelude(2_553_121_238, 22, 63),
            &prelude(2_553_121_238, 19, 54),
            &prelude(2_553_121_238, 20, 57),
            &prelude(2_553_121_238, 21, 60),
            &prelude(2_553_121_238, 22, 63),
            "h_1",
            "h₁",
            &scoped("x", 2_553_121_238, 75),
            "h_2",
            &scoped("n", 2_553_121_238, 95),
            &scoped("x", 2_553_121_238, 96),
            "h₂",
            "h_3",
            &scoped("n", 2_553_121_238, 116),
            &scoped("x", 2_553_121_238, 117),
            "h₂",
            "h_4",
            "n",
            "m",
            "h₁",
            "h₂",
        ],
    )?;
    m.signature(
        "Nat.ne_of_beq_eq_false._f",
        0,
        &[
            &scoped("x", 2_553_121_238, 19),
            "f",
            &scoped("x", 2_553_121_238, 19),
            &scoped("x", 2_553_121_238, 20),
            &scoped("x", 2_553_121_238, 21),
            &scoped("x", 2_553_121_238, 22),
            &scoped("x", 2_553_121_238, 20),
            &scoped("x", 2_553_121_238, 21),
            &scoped("x", 2_553_121_238, 22),
        ],
    )?;
    Ok(())
}

pub(super) fn comparison(m: &mut Terms) -> Result<()> {
    let x_47 = &prelude(3_439_784_135, 20, 47);
    let x_50 = &prelude(3_439_784_135, 21, 50);
    let x_53 = &prelude(3_439_784_135, 22, 53);
    for path in ["Decidable.isFalse", "Decidable.isTrue"] {
        m.signature(path, 0, &["?p", "h"])?;
    }
    m.signature(
        "Decidable.casesOn",
        0,
        &[
            "?p",
            "?motive",
            "t",
            "t",
            "intro",
            "decide",
            "reflects_decide",
        ],
    )?;
    m.signature(
        "Decidable.falseTrueCases",
        0,
        &["?p", "?motive", "t", "isFalse", "h", "isTrue", "h", "t"],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.pred_le_pred.match_1_1",
        0,
        &[
            "motive",
            x_47,
            x_50,
            x_53,
            &prelude(148_574_969, 18, 45),
            &prelude(148_574_969, 19, 48),
            &prelude(148_574_969, 20, 51),
            "h_1",
            &scoped("n", 148_574_969, 61),
            "h_2",
            &scoped("n", 148_574_969, 81),
            "h",
            "h_3",
            &scoped("n", 148_574_969, 105),
            &scoped("n", 148_574_969, 104),
            "h",
        ],
    )?;
    for path in [
        "Nat.le_succ",
        "Nat.not_succ_le_self",
        "Nat.lt_irrefl",
        "Nat.pred_le",
        "Nat.lt_add_one",
        "Nat.lt_succ_self",
    ] {
        m.signature(path, 0, &["n"])?;
    }
    for path in [
        "Nat.pred_le_pred",
        "Nat.le_of_succ_le_succ",
        "Nat.lt_succ_of_le",
    ] {
        m.signature(path, 0, &["?n", "?m", ARROW])?;
    }
    m.signature(
        "Nat.not_succ_le_self._f",
        0,
        &[
            &scoped("x", 2_359_205_665, 13),
            "f",
            &scoped("x", 2_359_205_665, 13),
        ],
    )?;
    for path in ["Nat.sub_le", "Nat.succ_sub_succ_eq_sub", "Nat.lt_or_ge"] {
        m.signature(path, 0, &["n", "m"])?;
    }
    m.signature(
        "_private.Init.Prelude.0.Nat.sub_lt.match_1_1",
        0,
        &[
            "motive",
            &prelude(1_051_260_008, 21, 56),
            &prelude(1_051_260_008, 22, 59),
            &prelude(1_051_260_008, 23, 62),
            &prelude(1_051_260_008, 24, 65),
            &prelude(1_051_260_008, 21, 56),
            &prelude(1_051_260_008, 22, 59),
            &prelude(1_051_260_008, 23, 62),
            &prelude(1_051_260_008, 24, 65),
            "h_1",
            &scoped("x", 1_051_260_008, 77),
            "h1",
            &scoped("x", 1_051_260_008, 76),
            "h_2",
            &scoped("n", 1_051_260_008, 100),
            &scoped("x", 1_051_260_008, 101),
            "h2",
            "h_3",
            "n",
            "m",
            &scoped("x", 1_051_260_008, 127),
            &scoped("x", 1_051_260_008, 126),
        ],
    )?;
    m.signature("Nat.sub_lt", 0, &["?n", "?m", ARROW, ARROW])?;
    m.signature(
        "And.casesOn",
        0,
        &["?a", "?b", "?motive", "t", "t", "intro", "left", "right"],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.div_rec_lemma.match_1_1",
        0,
        &[
            "?x",
            "?y",
            "motive",
            &prelude(1_457_300_556, 27, 34),
            &prelude(1_457_300_556, 27, 34),
            "h_1",
            "ypos",
            "ylex",
        ],
    )?;
    m.signature("Nat.div_rec_lemma", 0, &["?x", "?y", ARROW])?;
    m.signature(
        "Nat.div_rec_fuel_lemma",
        0,
        &["?x", "?y", "?fuel", "hy", "hle", "hfuel"],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_3",
        0,
        &[
            "n",
            "m",
            "motive",
            &scoped("x", 3_672_051_305, 40),
            &scoped("x", 3_672_051_305, 40),
            "h_1",
            "h",
            "h_2",
            "h",
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_1",
        0,
        &[
            "n",
            "m",
            "motive",
            &scoped("x", 3_672_051_305, 66),
            &scoped("x", 3_672_051_305, 66),
            "h_1",
            "h1",
            "h_2",
            "h1",
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_3",
        0,
        &[
            "motive",
            x_47,
            x_50,
            x_53,
            x_47,
            x_50,
            x_53,
            "h_1",
            &scoped("x", 3_439_784_135, 63),
            "h_2",
            &scoped("n", 3_439_784_135, 80),
            &scoped("x", 3_439_784_135, 81),
            "h_3",
            &scoped("n", 3_439_784_135, 103),
            "h",
            "h_4",
            "n",
            "m",
            "h",
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_1",
        0,
        &[
            "n",
            "m",
            "motive",
            &scoped("x", 3_439_784_135, 140),
            &scoped("x", 3_439_784_135, 140),
            "h_1",
            "h",
            "h_2",
            "h",
        ],
    )?;
    m.signature(
        "Nat.eq_or_lt_of_le._f",
        0,
        &[
            &scoped("x", 3_439_784_135, 20),
            "f",
            &scoped("x", 3_439_784_135, 20),
            &scoped("x", 3_439_784_135, 21),
            &scoped("x", 3_439_784_135, 22),
            &scoped("x", 3_439_784_135, 21),
            &scoped("x", 3_439_784_135, 22),
        ],
    )?;
    m.signature("Nat.lt_or_ge._f", 0, &["n", "m", "f", "m"])?;
    m.signature("Nat.lt_of_not_le", 0, &["?a", "?b", "h"])?;
    m.signature(
        "_private.Init.Data.Nat.Basic.0.Nat.zero_lt_of_ne_zero.match_1_1",
        0,
        &[
            "motive",
            "a._@.Init.Data.Nat.Basic.1980077370._hygCtx._hyg.25",
            "h",
            "a._@.Init.Data.Nat.Basic.1980077370._hygCtx._hyg.25",
            "h",
            "h_1",
            "h",
            "h_2",
            "a",
            "h",
        ],
    )?;
    m.signature("Nat.zero_lt_of_ne_zero", 0, &["?n", ARROW])?;
    Ok(())
}

pub(super) fn modulo(m: &mut Terms) -> Result<()> {
    m.signature(
        "_private.Init.Prelude.0.Nat.mod_lt.match_1_3",
        0,
        &[
            "motive",
            &prelude(4_149_619_381, 17, 44),
            &matcher("Data.Nat.Basic", 2_548_352_153, 20, 39),
            &matcher("Data.Nat.Basic", 2_548_352_153, 21, 42),
            &prelude(4_149_619_381, 17, 44),
            &prelude(4_149_619_381, 18, 47),
            &prelude(4_149_619_381, 19, 50),
            "h_1",
            &scoped("n", 4_149_619_381, 61),
            &scoped("x", 4_149_619_381, 62),
            "h_2",
            "n",
            "m",
            "hm",
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.mod_lt.match_1_1",
        0,
        &[
            "n",
            "m",
            "motive",
            &scoped("x", 4_149_619_381, 122),
            &scoped("x", 4_149_619_381, 122),
            "h_1",
            &scoped("reflects_decide", 4_149_619_381, 128),
            "h_2",
            "h",
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.modCore_lt.match_1_1",
        0,
        &[
            "?y",
            "motive",
            &scoped("x", 2_252_518_065, 37),
            &scoped("x", 2_252_518_065, 37),
            "h_1",
            &scoped("reflects_decide", 2_252_518_065, 43),
            "h_2",
            "h",
        ],
    )?;
    m.signature(
        "_private.Init.Prelude.0.Nat.modCoreGo_lt.match_1_1",
        0,
        &[
            "?y",
            "x",
            "motive",
            &scoped("x", 2_603_501_301, 71),
            &scoped("x", 2_603_501_301, 71),
            "h_1",
            &scoped("reflects_decide", 2_603_501_301, 77),
            "h_2",
            "h",
        ],
    )?;
    m.signature("Nat.modCoreGo_lt", 0, &["?fuel", "?y", "hy", "x", "hfuel"])?;
    Ok(())
}
