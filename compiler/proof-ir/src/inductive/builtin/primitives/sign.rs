//! Integer order is the nonnegativity of the difference. Only the
//! constructor case and the corresponding eliminator are needed by AirR.
use super::*;
use crate::primitive::{Family, decl, family, level, term};

pub(super) fn build(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3] = m.vars();
    let nat = term!(m, "Nat");
    let int = term!(m, "Int");
    let pos = term!(m, "Int.ofNat");
    let neg = term!(m, "Int.negSucc");
    let prop = term!(m,(sort 0));
    let a = term!(m,(sort (succ u)));
    family!(m, "Neg" [u] (1,0,false,false)
        (pi [a] a),
        rec [u_1]
        (pi [a (pi [("Neg" [u] v0)] (sort u_1))
            (pi [(pi [v1] v2)] (v1 ("Neg.mk" [u] v2 v0))) ("Neg" [u] v2)] (v2 v0)),
        "Neg.mk" 1 (pi [a (pi [v0] v1)] ("Neg" [u] v1)) => (fun [(pi [v2] v3)] (v1 v0)),
    );
    decl!(m, def "Neg.neg" [u] [a ("Neg" [u] v0)] (pi [v1] v2) => (proj "Neg" 0 v0));
    m.signature("Neg", 0, &["α"])?;
    m.signature("Neg.mk", 0, &["?α", "neg", "a"])?;
    m.signature(
        "Neg.rec",
        0,
        &["?α", "?motive", "t", "mk", "neg", ARROW, "t"],
    )?;
    m.signature("Neg.neg", 0, &["?α", "@self", ARROW])?;
    decl!(m, def "Int.instNegInt" [] [] ("Neg" [0] int) => ("Neg.mk" [0] int "Int.neg"));
    decl!(m, def "Int.sub" [] [int int] int => ("Int.add" v1 ("Int.neg" v0)));
    decl!(m, def "Int.instSub" [] [] ("Sub" [0] int) => ("Sub.mk" [0] int "Int.sub"));
    m.signature("Int.instNegInt", 4, &[])?;
    m.signature("Int.sub", 8, &["m", "n"])?;
    m.signature("Int.instSub", 9, &[])?;

    let nn = term!(m, "Int.NonNeg");
    let mk = term!(m, "Int.NonNeg.mk");
    family!(m, "Int.NonNeg" [] (0,1,false,false)
        (pi [int] prop),
        rec []
        (pi [(pi [int (nn v0)] prop) (pi [nat] (v1 (pos v0) (mk v0))) int (nn v0)] (v3 v1 v0)),
        "Int.NonNeg.mk" 1 (pi [nat] (nn (pos v0))) => (fun [nat] (v1 v0)),
    );
    m.signature("Int.NonNeg", 0, &[ARROW])?;
    m.signature("Int.NonNeg.mk", 0, &["n"])?;
    m.signature(
        "Int.NonNeg.rec",
        0,
        &["?motive", ARROW, "t", "mk", "n", &format!("?{ARROW}"), "t"],
    )?;
    let le = term!(m,("LE.le" [0] int "Int.instLEInt"));
    let one = term!(m,("Int.ofNat" {m.node(Expr::Nat("1".into()))}));
    decl!(m, def "Int.le" [] [int int] prop => (nn ("Int.sub" v0 v1)));
    decl!(m, def "Int.instLEInt" [] [] ("LE" [0] int) => ("LE.mk" [0] int "Int.le"));
    decl!(m, def "Int.lt" [] [int int] prop => (le ("Int.add" v1 one) v0));
    decl!(m, def "Int.instLTInt" [] [] ("LT" [0] int) => ("LT.mk" [0] int "Int.lt"));
    let x = matcher("Data.Int.Lemmas", 2_690_306_645, 25, 54);
    m.signature("Int.le", 10, &[&x, ARROW])?;
    m.signature("Int.instLEInt", 11, &[])?;
    m.signature("Int.lt", 12, &[&x, ARROW])?;
    m.signature("Int.instLTInt", 13, &[])?;

    let eq = term!(m,("Eq" [1] int));
    let ex = term!(m,("Exists" [1] nat));
    let diff = term!(m,("Int.add" v1 ("Int.neg" v2)));
    decl!(m, thm "AirR.Init.Int.extract" [] [int int (le v1 v0)]
        (ex (fun [nat] (eq ("Int.add" v2 ("Int.neg" v3)) (pos v0)))) =>
        ("Int.NonNeg.rec" (fun [int (nn v0)] (ex (fun [nat] (eq v2 (pos v0)))))
            (fun [nat] ("Exists.intro" [1] nat (fun [nat] (eq (pos v1) (pos v0))) v0
                ("Eq.refl" [1] int (pos v0)))) diff v0));
    decl!(m, thm "AirR.Init.Int.give" [] [int int nat (eq diff (pos v0))] (le v3 v2) =>
        ("Eq.ndrec" [0 1] int (pos v1) nn (mk v1) ("Int.sub" v2 v3)
            ("Eq.symm" [1] int ("Int.sub" v2 v3) (pos v1) v0)));
    m.signature("AirR.Init.Int.extract", 0, &["?a", "?b", "h", "n"])?;
    m.signature("AirR.Init.Int.give", 0, &["?a", "?b", "n", "h"])?;
    // For d = k + 1 and x = p - n, p + k*n = x + d*n is nonnegative.
    // Divide that natural number, then subtract n from the quotient.
    // The pair is Euclidean, even for a negative divisor. At zero the
    // total mathematical operations return 0 and x respectively.
    let zero = m.node(Expr::Nat("0".into()));
    decl!(m, def "AirR.Int.shifted" [] [int nat] nat =>
        ("Nat.add" ("AirR.Int.toNat" v1) ("Nat.mul" v0 ("AirR.Int.toNat" ("Int.neg" v1)))));
    decl!(m, def "AirR.Int.quotSucc" [] [int nat] int =>
        ("Int.sub" (pos ("Nat.div" ("AirR.Int.shifted" v1 v0) ("Nat.succ" v0)))
            (pos ("AirR.Int.toNat" ("Int.neg" v1)))));
    decl!(m, def "AirR.Int.remSucc" [] [int nat] int =>
        (pos ("Nat.mod" ("AirR.Int.shifted" v1 v0) ("Nat.succ" v0))));
    decl!(m, def "AirR.Int.ediv" [] [int int] int =>
        ("Int.casesOn" [1] (fun [int] int) v0
            (fun [nat] ("Nat.casesOn" [1] (fun [nat] int) v0 (pos zero) ("AirR.Int.quotSucc" v2)))
            (fun [nat] ("Int.neg" ("AirR.Int.quotSucc" v2 v0)))));
    decl!(m, def "AirR.Int.emod" [] [int int] int =>
        ("Int.casesOn" [1] (fun [int] int) v0
            (fun [nat] ("Nat.casesOn" [1] (fun [nat] int) v0 v2 ("AirR.Int.remSucc" v2)))
            ("AirR.Int.remSucc" v1)));
    let minus = term!(m,("Neg.neg" [0] int "Int.instNegInt"));
    decl!(m, thm "Int.nonneg_or_nonneg_neg" [] [int] ("Or" (nn v0) (nn (minus v0))) =>
        ("Int.rec" [0] (fun [int] ("Or" (nn v0) (nn (minus v0))))
            (fun [nat] ("Or.inl" (nn (pos v0)) (nn (minus (pos v0))) (mk v0)))
            (fun [nat] ("Or.inr" (nn (neg v0)) (nn (minus (neg v0))) (mk ("Nat.succ" v0))))
            v0));
    m.signature("Int.nonneg_or_nonneg_neg", 0, &["a"])
}
