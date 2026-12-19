mod operations;

use super::*;
use crate::primitive::{level, term};

#[derive(Clone, Copy)]
pub enum ListConstructor<'a> {
    Nil(&'a str),
    Cons(&'a str),
}

/// Generate D.{u} : Type u → Type u. The source name and variant order
/// are preserved. The sole fixed parameter is bound canonically as α.
pub fn emit_list(path: &str, variants: [ListConstructor<'_>; 2]) -> Result<String> {
    let mut b = Builder::new();
    list(&mut b, path, variants)?;
    b.finish(path, None)
}

pub(super) fn list(b: &mut Builder, path: &str, variants: [ListConstructor<'_>; 2]) -> Result<()> {
    use ListConstructor::*;
    let (nil, cons) = match variants {
        [Nil(_), Cons(_)] => (0, 1),
        [Cons(_), Nil(_)] => (1, 0),
        _ => anyhow::bail!("expected an empty constructor and a head/tail constructor"),
    };
    let root = NameId(0);
    let family = b.path(path)?;
    let labels = variants.map(|v| match v {
        Nil(s) | Cons(s) => s,
    });
    let ctors = b.constructors(family, labels)?;
    let rec = b.name(family, "rec");
    let u = b.name(root, "u");
    let motive_universe = b.name(root, "u_1");
    let level = b.level(Level::Param(u));
    let universe = b.level(Level::Succ(level));
    let result_level = b.level(Level::Param(motive_universe));
    let alpha = b.name(root, "α");
    let head = b.name(root, "head");
    let tail = b.name(root, "tail");
    let ih = b.name(root, "tail_ih");
    let motive = b.name(root, "motive");
    let t = b.name(root, "t");
    let minor_names = labels.map(|s| b.name(root, s));
    let v = [0, 1, 2, 3, 4, 5].map(|i| b.node(Expr::BVar(i)));
    let sort = b.node(Expr::Sort(universe));
    let ty = b.pi(alpha, sort, sort);
    let data = b.node(Expr::Const(family, Box::new([level])));
    let intro = ctors.map(|n| b.node(Expr::Const(n, Box::new([level]))));
    // lists[i] refers to the same D α under i more binders.
    let lists = [0, 1, 2, 3, 4].map(|i| b.apply(data, &[v[i]]));
    let mut ctor_types = [b.binder(alpha, sort, lists[0], BinderInfo::Implicit, false); 2];
    let with_tail = b.pi(tail, lists[1], lists[2]);
    let with_head = b.pi(head, v[0], with_tail);
    ctor_types[cons] = b.binder(alpha, sort, with_head, BinderInfo::Implicit, false);

    // Minor premises are in declaration order. The second premise sees
    // both the motive and the first premise in its context.
    let output = b.node(Expr::Sort(result_level));
    let motive_ty = b.pi(t, lists[0], output);
    let mut minors = [ty; 2];
    let empty = b.apply(intro[nil], &[v[nil + 1]]);
    minors[nil] = b.apply(v[nil], &[empty]);
    let hypothesis = b.apply(v[cons + 2], &[v[0]]);
    let cell = b.apply(intro[cons], &[v[cons + 4], v[2], v[1]]);
    let result = b.apply(v[cons + 3], &[cell]);
    let with_ih = b.pi(ih, hypothesis, result);
    let with_tail = b.pi(tail, lists[cons + 2], with_ih);
    minors[cons] = b.pi(head, v[cons + 1], with_tail);
    let result = b.apply(v[3], &[v[0]]);
    let mut rec_ty = b.pi(t, lists[3], result);
    for i in [1, 0] {
        rec_ty = b.pi(minor_names[i], minors[i], rec_ty);
    }
    rec_ty = b.binder(motive, motive_ty, rec_ty, BinderInfo::Implicit, false);
    rec_ty = b.binder(alpha, sort, rec_ty, BinderInfo::Implicit, false);

    // The recursive call consumes the original four arguments and the
    // tail. Only the cons branch receives the head and the recursive result.
    let recurse = b.node(Expr::Const(rec, Box::new([result_level, level])));
    let call = b.apply(recurse, &[v[5], v[4], v[3], v[2], v[0]]);
    let body = b.apply(v[3 - cons], &[v[1], v[0], call]);
    let with_tail = b.binder(tail, lists[4], body, BinderInfo::Default, true);
    let mut rhs = [v[1 - nil]; 2];
    rhs[cons] = b.binder(head, v[3], with_tail, BinderInfo::Default, true);
    let rules = std::array::from_fn(|i| {
        let mut body = rhs[i];
        for j in [1, 0] {
            body = b.binder(minor_names[j], minors[j], body, BinderInfo::Default, true);
        }
        body = b.binder(motive, motive_ty, body, BinderInfo::Default, true);
        body = b.binder(alpha, sort, body, BinderInfo::Default, true);
        Rule {
            ctor: ctors[i],
            num_fields: if i == cons { 2 } else { 0 },
            rhs: body,
        }
    });
    b.group(Signature {
        family,
        rec,
        universes: vec![u],
        num_params: 1,
        num_indices: 0,
        is_rec: true,
        k: false,
        ty,
        ctor_types,
        motive_universe: Some(motive_universe),
        rec_ty,
        rules,
    })
}

// Define only the operations named by the claim. Each is a fold over the
// checked List recursor, with one implicit type per universe parameter.
impl Builder {
    fn list_definition(
        &mut self,
        name: NameId,
        parameters: &[(&str, &str)],
        mut ty: ExprId,
        mut value: ExprId,
    ) -> Result<()> {
        let levels: Vec<_> = parameters
            .iter()
            .map(|(_, u)| self.name(NameId(0), u))
            .collect();
        for ((key, _), &u) in parameters.iter().zip(&levels).rev() {
            let key = self.name(NameId(0), key);
            let level = self.level(Level::Param(u));
            let sort = self.level(Level::Succ(level));
            let domain = self.node(Expr::Sort(sort));
            ty = self.binder(key, domain, ty, BinderInfo::Implicit, false);
            value = self.binder(key, domain, value, BinderInfo::Implicit, true);
        }
        self.declare(
            name,
            levels,
            ty,
            Kind::Definition {
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
                all: vec![name],
            },
        )
    }

    pub(super) fn list_length(&mut self) -> Result<()> {
        let name = self.path("List.length")?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let (ty, value) = self.with_terms(|m| {
            let [v0, v1, v2] = m.vars();
            let list = term!(m, ("List"[u]));
            let ty = term!(m, (pi [(list v0)] "Nat"));
            // α, xs. Count each cons by taking the successor of the tail length.
            let zero = m.node(Expr::Nat("0".into()));
            let value = term!(m, (fun [(list v0)]
                ("List.rec" [1 u] v1 (fun [(list v1)] "Nat") zero
                    (fun [v1 (list v2) "Nat"] ("Nat.succ" v0)) v0)));
            (ty, value)
        });
        self.list_definition(name, &[("α", "u")], ty, value)
    }

    pub(super) fn list_append(&mut self) -> Result<()> {
        let name = self.path("List.append")?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let (ty, value) = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4, v5] = m.vars();
            let list = term!(m, ("List"[u]));
            let ty = term!(m, (pi [(list v0) (list v1)] (list v2)));
            // α, xs, ys. Fold xs onto ys, preserving the order of the heads.
            let value = term!(m, (fun [(list v0) (list v1)]
                ("List.rec" [(succ u) u] v2 (fun [(list v2)] (list v3)) v0
                    (fun [v2 (list v3) (list v4)] ("List.cons" [u] v5 v2 v0)) v1)));
            (ty, value)
        });
        self.list_definition(name, &[("α", "u")], ty, value)
    }

    pub(super) fn list_map(&mut self) -> Result<()> {
        let name = self.path("List.map")?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        // Preserve the same function-domain marker as a source fn(A) -> B.
        let marker = self.name(NameId(0), crate::frontend::ProofPath::FUNCTION);
        let a = self.var(1);
        let f = self.pi(marker, a, a);
        let (ty, value) = self.with_terms(|m| {
            let [v0, _, v2, v3, v4, v5] = m.vars();
            let input = term!(m, ("List"[u]));
            let output = term!(m, ("List"[v]));
            let ty = term!(m, (pi [f (input v2)] (output v2)));
            // α, β, f, xs. The folded tail is already a List β.
            let value = term!(m, (fun [f (input v2)]
                ("List.rec" [(succ v) u] v3 (fun [(input v3)] (output v3))
                    ("List.nil" [v] v2)
                    (fun [v3 (input v4) (output v4)] ("List.cons" [v] v5 (v4 v2) v0)) v0)));
            (ty, value)
        });
        self.list_definition(name, &[("α", "u"), ("β", "v")], ty, value)
    }
}
