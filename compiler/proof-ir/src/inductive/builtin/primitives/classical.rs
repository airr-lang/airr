//! The three standard dependencies have their ordinary kernel-checked
//! shapes. Assembling syntax does not authorize them for any caller.
use super::*;
use crate::{
    QuotKind,
    primitive::{Family, decl, family, level, term},
};

pub(super) fn build(m: &mut Terms) -> Result<()> {
    quotient(m)?;
    extensionality(m)?;
    sets(m)?;
    choice(m)?;
    excluded_middle(m)
}

fn primitive(
    m: &mut Terms,
    path: &str,
    levels: &[&str],
    ty: ExprId,
    kind: Kind,
    labels: &[&str],
) -> Result<()> {
    let name = m.path(path);
    m.insert(name, levels, ty, kind);
    m.signature(path, 0, labels)
}

const AXIOM: Kind = Kind::Axiom { is_unsafe: false };

fn quotient(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4] = m.vars();
    let sort = term!(m,(sort u));
    let prop = term!(m,(sort 0));
    let relation = term!(m,(pi [v0 v1] prop));
    let q = term!(m, ("Quot"[u]));
    let mk = term!(m, ("Quot.mk"[u]));
    let ty = term!(m,(pi [sort relation] sort));
    primitive(
        m,
        "Quot",
        &["u"],
        ty,
        Kind::Quotient(QuotKind::Type),
        &["?α", "r", ARROW, ARROW],
    )?;
    let ty = term!(m,(pi [sort relation v1] (q v2 v1)));
    primitive(
        m,
        "Quot.mk",
        &["u"],
        ty,
        Kind::Quotient(QuotKind::Ctor),
        &["?α", "r", ARROW, ARROW, "a"],
    )?;
    let ty = term!(m,(pi [sort relation (sort v) (pi [v2] v1)
        (pi [v3 v4 (v4 v1 v0)] ("Eq" [v] v4 (v3 v2) (v3 v1))) (q v4 v3)] v3));
    primitive(
        m,
        "Quot.lift",
        &["u", "v"],
        ty,
        Kind::Quotient(QuotKind::Lift),
        &[
            "?α", "?r", ARROW, ARROW, "?β", "f", "a", "a", "a", "b", "a", "a",
        ],
    )?;
    let ty = term!(m,(pi [sort relation v1 v2 (v2 v1 v0)]
        ("Eq" [u] (q v4 v3) (mk v4 v3 v2) (mk v4 v3 v1))));
    primitive(
        m,
        "Quot.sound",
        &["u"],
        ty,
        AXIOM,
        &["?α", "?r", ARROW, ARROW, "?a", "?b", ARROW],
    )?;
    let ty = term!(m,(pi [prop prop ("Iff" v1 v0)] ("Eq" [1] prop v2 v1)));
    primitive(m, "propext", &[], ty, AXIOM, &["?a", "?b", ARROW])
}

fn extensionality(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let sort = term!(m,(sort u));
    let family = term!(m,(pi [v0] (sort v)));
    let f = term!(m,(pi [v1] (v1 v0)));
    let g = term!(m,(pi [v2] (v2 v0)));
    let pointwise = term!(m,(pi [v3] ("Eq" [v] (v3 v0) (v2 v0) (v1 v0))));
    // Quotient functions by pointwise equality. Evaluation at x respects
    // this relation by its very definition.
    decl!(m, def "AirR.Init.Pointwise" [u v] [sort family f g] (sort 0) => pointwise);
    let rel = term!(m,("AirR.Init.Pointwise" [u v]));
    let quotient = term!(m,("Quot" [(IMax u v)] f (rel v1 v0)));
    decl!(m, def "AirR.Init.eval" [u v] [sort family quotient v2] (v2 v0) =>
        ("Quot.lift" [(IMax u v) v] (pi [v3] (v3 v0)) (rel v3 v2) (v2 v0)
            (fun [(pi [v3] (v3 v0))] (v0 v1))
            (fun [(pi [v3] (v3 v0)) (pi [v4] (v4 v0)) (rel v5 v4 v1 v0)] (v0 v3)) v1));

    // Evaluating the equal classes gives back f and g by reduction.
    let functions = term!(m,(pi [v4] (v4 v0)));
    let relation = term!(m,(rel v4 v3));
    let mk = term!(m,("Quot.mk" [(IMax u v)] functions relation));
    decl!(m, thm "funext" [u v] [sort family f g pointwise]
        ("Eq" [(IMax u v)] functions v2 v1) =>
        ("congrArg" [(IMax u v) (IMax u v)] ("Quot" [(IMax u v)] functions relation)
            functions (mk v2) (mk v1) ("AirR.Init.eval" [u v] v4 v3)
            ("Quot.sound" [(IMax u v)] functions relation v2 v1 v0)));
    m.signature(
        "funext",
        0,
        &["?α", "?β", ARROW, "?f", "x", "?g", "x", "h", "x", "x"],
    )
}

fn sets(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4] = m.vars();
    let a = term!(m,(sort (succ u)));
    let b = term!(m,(sort (succ v)));
    let out = term!(m,("outParam" [(succ (succ u))] a));
    let prop = term!(m,(sort 0));
    family!(m, "Membership" [u v] (2,0,false,false)
        (pi [out b] (sort (Max (succ u) (succ v)))),
        rec [u_1]
        (pi [a b (pi [("Membership" [u v] v1 v0)] (sort u_1))
            (pi [(pi [v1 v3] prop)] (v1 ("Membership.mk" [u v] v3 v2 v0))) ("Membership" [u v] v3 v2)] (v2 v0)),
        "Membership.mk" 1 (pi [out b (pi [v0 v2] prop)] ("Membership" [u v] v2 v1)) =>
            (fun [(pi [v2 v4] prop)] (v1 v0)),
    );
    decl!(m, def "Membership.mem" [u v] [out b ("Membership" [u v] v1 v0)] (pi [v1 v3] prop) =>
        (proj "Membership" 0 v0));
    let set = term!(m, ("Set"[u]));
    let field = term!(m, ("Set.Mem"[u]));
    decl!(m, def "Set.instMembership" [u] [a] ("Membership" [u u] v0 (set v0)) =>
        ("Membership.mk" [u u] v0 (set v0) (field v0)));
    m.signature("Membership", 0, &["α", "β"])?;
    m.signature("Membership.mk", 0, &["?α", "?γ", "mem", ARROW, ARROW])?;
    m.signature(
        "Membership.rec",
        0,
        &["?α", "?γ", "?motive", "t", "mk", "mem", ARROW, ARROW, "t"],
    )?;
    m.signature("Membership.mem", 0, &["?α", "?γ", "@self", ARROW, ARROW])?;
    m.signature("Set.instMembership", 1, &["?α"])?;

    let mem = term!(m,("Membership.mem" [u u] v3 (set v3) ("Set.instMembership" [u] v3)));
    let predicate = term!(m,(pi [v3] prop));
    decl!(m, thm "Set.ext" [u] [a (set v0) (set v1)
        (pi [v2] ("Iff" (mem v2 v0) (mem v1 v0)))]
        ("Eq" [(succ u)] (set v3) v2 v1) =>
        ("congrArg" [(succ u) (succ u)] predicate (set v3) (field v3 v2) (field v3 v1)
            ("Set.ofPred" [u] v3)
            ("funext" [(succ u) 1] v3 (fun [v3] prop) (field v3 v2) (field v3 v1)
                (fun [v3] ("propext" (field v4 v3 v0) (field v4 v2 v0) (v1 v0))))));
    m.signature("Set.ext", 0, &["?α", "?a", "?b", "h", "x"])
}

fn choice(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4] = m.vars();
    let sort = term!(m,(sort u));
    let prop = term!(m,(sort 0));
    family!(m, "Nonempty" [u] (1,0,false,false)
        (pi [sort] prop),
        rec []
        (pi [sort (pi [("Nonempty" [u] v0)] prop)
            (pi [v1] (v1 ("Nonempty.intro" [u] v2 v0))) ("Nonempty" [u] v2)] (v2 v0)),
        "Nonempty.intro" 1 (pi [sort v0] ("Nonempty" [u] v1)) => (fun [v2] (v1 v0)),
    );
    m.signature("Nonempty", 0, &["α"])?;
    m.signature("Nonempty.intro", 0, &["?α", "val"])?;
    m.signature(
        "Nonempty.rec",
        0,
        &["?α", "?motive", "t", "intro", "val", "t"],
    )?;
    let ty = term!(m,(pi [sort ("Nonempty" [u] v0)] v1));
    primitive(m, "Classical.choice", &["u"], ty, AXIOM, &["?α", ARROW])?;

    // Eliminate existence only into Nonempty, then choose a whole subtype
    // so the witness and its evidence always come from the same selection.
    let pred = term!(m,(pi [v0] prop));
    let exists = term!(m,("Exists" [u] v1 (fun [v1] (v1 v0))));
    let sub = term!(m,("Subtype" [u] v2 v1));
    decl!(m, def "Classical.indefiniteDescription" [u] [sort pred exists]
        ("Subtype" [u] v2 (fun [v2] (v2 v0))) =>
        ("Classical.choice" [(Max 1 u)] sub
            ("Exists.elim" [u] v2 v1 ("Nonempty" [(Max 1 u)] sub) v0
                (fun [v2 (v2 v0)]
                    ("Nonempty.intro" [(Max 1 u)] ("Subtype" [u] v4 v3)
                        ("Subtype.mk" [u] v4 v3 v1 v0))))));
    let selected = term!(m,("Classical.indefiniteDescription" [u] v2 v1 v0));
    decl!(m, def "Classical.choose" [u] [sort pred exists] v2 => ("Subtype.val" [u] v2 v1 selected));
    decl!(m, thm "Classical.choose_spec" [u] [sort pred exists]
        (v1 ("Classical.choose" [u] v2 v1 v0)) => ("Subtype.property" [u] v2 v1 selected));
    m.signature(
        "Classical.indefiniteDescription",
        1,
        &["?α", "p", ARROW, "h", "x", "x"],
    )?;
    m.signature("Classical.choose", 2, &["?α", "?p", ARROW, "h", "x"])?;
    m.signature("Classical.choose_spec", 0, &["?α", "?p", ARROW, "h", "x"])
}

// Diaconescu's argument on Bool. For each b select x satisfying x = b
// or P. If P holds both predicates are equal, hence so are their choices.
fn excluded_middle(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
    let prop = term!(m,(sort 0));
    let b = term!(m, "Bool");
    let t = term!(m, "Bool.true");
    let f = term!(m, "Bool.false");
    let eq = term!(m,("Eq" [1] b));
    let pred = term!(m,(pi [b] prop));
    let ex = term!(m,("Exists" [1] b));
    let choose = term!(m,("Classical.choose" [1] b));
    let refl = term!(m,("Eq.refl" [1] b));
    let alt = term!(m, "AirR.Init.alternative");
    let witness = term!(m, "AirR.Init.witness");
    let pick = term!(m, "AirR.Init.pick");
    let spec = term!(m, "AirR.Init.pick_spec");

    decl!(m, def "AirR.Init.alternative" [] [prop b b] prop => ("Or" (eq v0 v1) v2));
    decl!(m, thm "AirR.Init.witness" [] [prop b] (ex (alt v1 v0)) =>
        ("Exists.intro" [1] b (alt v1 v0) v0 ("Or.inl" (eq v0 v0) v1 (refl v0))));
    decl!(m, def "AirR.Init.pick" [] [prop b] b => (choose (alt v1 v0) (witness v1 v0)));
    decl!(m, thm "AirR.Init.pick_spec" [] [prop b] ("Or" (eq (pick v1 v0) v0) v1) =>
        ("Classical.choose_spec" [1] b (alt v1 v0) (witness v1 v0)));

    // Transport the predicate before introducing its inhabitance proof.
    decl!(m, thm "AirR.Init.choose_eq" [] [pred pred ("Eq" [1] pred v1 v0) (ex v2) (ex v2)]
        (eq (choose v4 v1) (choose v3 v0)) =>
        ("Eq.ndrec" [0 1] pred v4
            (fun [pred] (pi [(ex v0)] (eq (choose v6 v3) (choose v1 v0))))
            (fun [(ex v4)] (refl (choose v5 v2))) v3 v2 v0));

    let left = term!(m,(alt v2 t v0));
    let right = term!(m,(alt v2 f v0));
    let same = term!(m,("funext" [1 1] b (fun [b] prop) (alt v1 t) (alt v1 f)
        (fun [b] ("propext" left right
            ("Iff.intro" left right
                (fun [left] ("Or.inr" (eq v1 f) v3 v2))
                (fun [right] ("Or.inr" (eq v1 t) v3 v2)))))));
    decl!(m, thm "AirR.Init.collapse" [] [prop v0] (eq (pick v1 t) (pick v1 f)) =>
        ("AirR.Init.choose_eq" (alt v1 t) (alt v1 f) same (witness v1 t) (witness v1 f)));

    // If neither selection supplied P, equality would identify true with false.
    let different = term!(m,("Bool.rec" [1] (fun [b] (sort 0)) "False" (eq t t)));
    let lhs = term!(m,(pick v3 t));
    let rhs = term!(m,(pick v3 f));
    let bad = term!(m,("Eq.trans" [1] b t lhs f ("Eq.symm" [1] b lhs t v2)
        ("Eq.trans" [1] b lhs rhs f ("AirR.Init.collapse" v3 v0) v1)));
    let goal = term!(m,("Or" v0 ("Not" v0)));
    let next = term!(m,("Or" v1 ("Not" v1)));
    decl!(m, thm "Classical.em" [] [prop] goal =>
        ("Or.elim" (eq (pick v0 t) t) v0 goal (spec v0 t)
            (fun [(eq (pick v0 t) t)]
                ("Or.elim" (eq (pick v1 f) f) v1 next (spec v1 f)
                    (fun [(eq (pick v1 f) f)]
                        ("Or.inr" v2 ("Not" v2) (fun [v2]
                            ("Eq.ndrec" [0 1] b t different (refl t) f bad))))
                    ("Or.inl" v1 ("Not" v1))))
            ("Or.inl" v0 ("Not" v0))));
    m.signature("Classical.em", 0, &["p"])?;
    decl!(m, thm "Classical.byContradiction" [] [prop (pi [("Not" v0)] "False")] v1 =>
        ("Or.elim" v1 ("Not" v1) v1 ("Classical.em" v1) (fun [v1] v0)
            (fun [("Not" v1)] ("False.elim" [0] v2 (v1 v0)))));
    m.signature("Classical.byContradiction", 0, &["?p", "h", ARROW])
}
