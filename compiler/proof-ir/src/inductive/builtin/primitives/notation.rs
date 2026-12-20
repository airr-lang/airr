//! Expose the overloaded Init signatures while keeping the proof terms
//! elaborated by AirR. The kernel checks the resulting conversions.
use super::*;
use crate::primitive::{Family, decl, family, level, term};
use std::collections::HashMap;

pub(super) fn power(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let nat = term!(m, "Nat");
    let a = term!(m,(sort (succ u)));
    let b = term!(m,(sort (succ v)));
    family!(m, "NatPow" [u] (1,0,false,false)
        (pi [a] a),
        rec [u_1]
        (pi [a (pi [("NatPow" [u] v0)] (sort u_1))
            (pi [(pi [v1 nat] v3)] (v1 ("NatPow.mk" [u] v2 v0))) ("NatPow" [u] v2)] (v2 v0)),
        "NatPow.mk" 1 (pi [a (pi [v0 nat] v2)] ("NatPow" [u] v1)) =>
            (fun [(pi [v2 nat] v4)] (v1 v0)),
    );
    decl!(m, def "NatPow.pow" [u] [a ("NatPow" [u] v0)] (pi [v1 nat] v3) =>
        (proj "NatPow" 0 v0));
    family!(m, "Pow" [u v] (2,0,false,false)
        (pi [a b] (sort (Max (succ u) (succ v)))),
        rec [u_1]
        (pi [a b (pi [("Pow" [u v] v1 v0)] (sort u_1))
            (pi [(pi [v2 v2] v4)] (v1 ("Pow.mk" [u v] v3 v2 v0))) ("Pow" [u v] v3 v2)] (v2 v0)),
        "Pow.mk" 1 (pi [a b (pi [v1 v1] v3)] ("Pow" [u v] v2 v1)) =>
            (fun [(pi [v3 v3] v5)] (v1 v0)),
    );
    decl!(m, def "Pow.pow" [u v] [a b ("Pow" [u v] v1 v0)] (pi [v2 v2] v4) =>
        (proj "Pow" 0 v0));
    primitive::classes::heterogeneous(m, "Pow");
    decl!(m, def "instNatPowNat" [] [] ("NatPow" [0] nat) => ("NatPow.mk" [0] nat "Nat.pow"));
    decl!(m, def "instPowNat" [u_1] [(sort (succ u_1)) ("NatPow" [u_1] v0)]
        ("Pow" [u_1 0] v1 nat) => ("Pow.mk" [u_1 0] v1 nat ("NatPow.pow" [u_1] v1 v0)));
    decl!(m, def "instHPow" [u_1 u_2]
        [(sort (succ u_1)) (sort (succ u_2)) ("Pow" [u_1 u_2] v1 v0)]
        ("HPow" [u_1 u_2 u_1] v2 v1 v2) =>
        ("HPow.mk" [u_1 u_2 u_1] v2 v1 v2 ("Pow.pow" [u_1 u_2] v2 v1 v0)));
    m.signature("NatPow", 0, &["α"])?;
    m.signature("NatPow.mk", 0, &["?α", "pow", ARROW, ARROW])?;
    m.signature(
        "NatPow.rec",
        0,
        &["?α", "?motive", "t", "mk", "pow", ARROW, ARROW, "t"],
    )?;
    m.signature("NatPow.pow", 0, &["?α", "@self", ARROW, ARROW])?;
    m.signature("Pow", 0, &["α", "β"])?;
    m.signature("Pow.mk", 0, &["?α", "?β", "pow", ARROW, ARROW])?;
    m.signature(
        "Pow.rec",
        0,
        &["?α", "?β", "?motive", "t", "mk", "pow", ARROW, ARROW, "t"],
    )?;
    m.signature("Pow.pow", 0, &["?α", "?β", "@self", ARROW, ARROW])?;
    m.heterogeneous("Pow")?;
    m.signature("instNatPowNat", 1, &[])?;
    m.signature("instPowNat", 1, &["?α", &scoped("@inst", 3_231_272_351, 5)])?;
    m.signature(
        "instHPow",
        1,
        &["?α", "?β", &scoped("@inst", 3_805_852_345, 9)],
    )
}

pub(super) fn int_power(m: &mut Terms) -> Result<()> {
    decl!(m, def "Int.instNatPow" [] [] ("NatPow" [0] "Int") => ("NatPow.mk" [0] "Int" "Int.pow"));
    m.signature("Int.instNatPow", 10, &[])
}

pub(super) fn greater_than(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3] = m.vars();
    decl!(m, def "GT.gt" [u] [(sort (succ u)) ("LT" [u] v0) v1 v2] (sort 0) =>
        ("LT.lt" [u] v3 v2 v0 v1));
    m.signature("GT.gt", 1, &["?α", "@self", ARROW, ARROW])?;
    m.definition_body("GT.gt", &["?α", &scoped("@inst", 96_198_867, 3), "a", "b"])
}

fn positive_factor(m: &mut Terms) -> Result<()> {
    // The exported statement uses k > 0 for the final premise.
    let [_, v1] = m.vars();
    let nat = term!(m, "Nat");
    let zero = m.numeral(nat, "0");
    let gt = term!(m,("GT.gt" [0] nat "instLTNat" v1 zero));
    let name = m.path("Nat.mul_lt_mul_of_pos_left");
    let mut ty = m.0.declarations[&name].ty;
    let mut args = Vec::new();
    for _ in 0..5 {
        let Expr::Forall(b) = m.0.expr(ty) else {
            anyhow::bail!("expected a multiplication premise")
        };
        args.push(b.clone());
        ty = b.body;
    }
    args.last_mut().unwrap().domain = gt;
    for mut arg in args.into_iter().rev() {
        arg.body = ty;
        ty = m.node(Expr::Forall(arg));
    }
    m.0.declarations[&name].ty = ty;
    Ok(())
}

fn overloaded(m: &mut Terms, id: ExprId, mapped: &mut HashMap<ExprId, ExprId>) -> ExprId {
    if let Some(&replaced) = mapped.get(&id) {
        return replaced;
    }
    let mut expr = m.0.expr(id).clone();
    let out = match &expr {
        Expr::Const(n, _) => match m.0.display_name(*n).as_str() {
            "Int.neg" => term!(m,("Neg.neg" [0] "Int" "Int.instNegInt")),
            "Int.add" => {
                term!(m,("HAdd.hAdd" [0 0 0] "Int" "Int" "Int" ("instHAdd" [0] "Int" "Int.instAdd")))
            }
            "Int.mul" => {
                term!(m,("HMul.hMul" [0 0 0] "Int" "Int" "Int" ("instHMul" [0] "Int" "Int.instMul")))
            }
            "Int.pow" => term!(m,("HPow.hPow" [0 0 0] "Int" "Nat" "Int"
                    ("instHPow" [0 0] "Int" "Nat" ("instPowNat" [0] "Int" "Int.instNatPow")))),
            "Nat.add" => {
                term!(m,("HAdd.hAdd" [0 0 0] "Nat" "Nat" "Nat" ("instHAdd" [0] "Nat" "instAddNat")))
            }
            "Nat.mul" => {
                term!(m,("HMul.hMul" [0 0 0] "Nat" "Nat" "Nat" ("instHMul" [0] "Nat" "instMulNat")))
            }
            "Nat.div" => {
                term!(m,("HDiv.hDiv" [0 0 0] "Nat" "Nat" "Nat" ("instHDiv" [0] "Nat" "Nat.instDiv")))
            }
            "Nat.mod" => {
                term!(m,("HMod.hMod" [0 0 0] "Nat" "Nat" "Nat" ("instHMod" [0] "Nat" "Nat.instMod")))
            }
            "Nat.pow" => term!(m,("HPow.hPow" [0 0 0] "Nat" "Nat" "Nat"
                    ("instHPow" [0 0] "Nat" "Nat" ("instPowNat" [0] "Nat" "instNatPowNat")))),
            _ => id,
        },
        Expr::App(f, arg) if matches!(m.0.expr(*f),Expr::Const(n,_) if m.0.display_name(*n)=="Int.ofNat") =>
        {
            if matches!(m.0.expr(*arg), Expr::Nat(_)) {
                let x = *arg;
                term!(m,("OfNat.ofNat" [0] "Int" x ("instOfNat" x)))
            } else {
                // The two negative-product statements expose the positive
                // constructor itself, even though its payload is overloaded.
                let product = matches!(m.0.expr(*arg),Expr::App(l,_) if matches!(m.0.expr(*l), Expr::App(op,_) if matches!(m.0.expr(*op),Expr::Const(n,_) if m.0.display_name(*n)=="Nat.mul")));
                let cast = if product {
                    *f
                } else {
                    term!(m,("Nat.cast" [0] "Int" "instNatCastInt"))
                };
                let x = overloaded(m, *arg, mapped);
                m.app(cast, x)
            }
        }
        Expr::Nat(digits) => {
            let nat = term!(m, "Nat");
            m.numeral(nat, digits)
        }
        _ => {
            let mut changed = false;
            expr.remap_children(|e| {
                let new = overloaded(m, *e, mapped);
                changed |= *e != new;
                *e = new;
            });
            if changed { m.node(expr) } else { id }
        }
    };
    mapped.insert(id, out);
    out
}

pub(in crate::inductive::builtin) fn signatures(
    env: Pending,
    start: usize,
    layer: LibraryLayer,
) -> Result<Pending> {
    let mut m = Terms(env);
    let mut mapped = HashMap::new();
    for i in start..m.0.declarations.len() {
        let d = m.0.declarations.get_index(i).unwrap().1;
        let (name, ty) = (d.name, d.ty);
        let ty = overloaded(&mut m, ty, &mut mapped);
        m.0.declarations[&name].ty = ty;
    }
    if layer >= LibraryLayer::Distributivity {
        let nat = term!(m, "Nat");
        let zero = m.numeral(nat, "0");
        let [v0] = m.vars();
        let ty = term!(m,(pi [nat] ("Ne" [1] nat ("Nat.succ" v0) zero)));
        let name = m.path("Nat.succ_ne_zero");
        m.0.declarations[&name].ty = ty;
        m.signature("Nat.succ_ne_zero", 0, &["n"])?;
    }
    if layer >= LibraryLayer::IntegerOrder {
        m.signature("Int.pow_zero", 0, &["m"])?;
        m.signature("Int.pow_succ", 0, &["m", "n"])?;
        // AirR spells negation as an arrow to False. Keep Init's Not.
        let nat = term!(m, "Nat");
        let zero = m.numeral(nat, "0");
        let one = m.numeral(nat, "1");
        let two = m.numeral(nat, "2");
        let [v0] = m.vars();
        let r =
            term!(m,("HMod.hMod" [0 0 0] nat nat nat ("instHMod" [0] nat "Nat.instMod") v0 two));
        let ty = term!(m,(pi [nat] ("Iff" ("Not" ("Eq" [1] nat r zero)) ("Eq" [1] nat r one))));
        let name = m.path("Nat.mod_two_not_eq_zero");
        m.0.declarations[&name].ty = ty;
        m.signature("Nat.mod_two_not_eq_zero", 0, &["?n"])?;
        m.signature("Int.le_antisymm", 0, &["?a", "?b", "h₁", "h₂"])?;
        for name in ["Int.le_trans", "Int.mul_le_mul_of_nonneg_right"] {
            m.signature(name, 0, &["?a", "?b", "?c", "h₁", "h₂"])?;
        }
    }
    if layer >= LibraryLayer::Counting {
        m.signature("Nat.lt_of_le_of_lt", 0, &["?n", "?m", "?k", "h₁", ARROW])?;
        m.signature("Nat.skipAt_ne", 0, &["k", "i", ARROW])?;
        m.signature("Nat.skipAt_inj", 0, &["?k", "?i", "?j", "h"])?;
        m.signature(
            "Nat.skipAt_preimage",
            0,
            &["?k", "?j", "?n", "hk", "hj", "ne", ARROW, "i"],
        )?;
        positive_factor(&mut m)?;
    }
    if layer >= LibraryLayer::Naturals {
        m.signature("Nat.add_left_cancel", 0, &["?n", "?m", "?k", ARROW])?;
        m.signature("Nat.sum_from_zero_base", 0, &["f", "n"])?;
        m.signature("Nat.sum_from_zero_step", 0, &["f", "n", "k"])?;
    }
    Ok(m.0)
}
