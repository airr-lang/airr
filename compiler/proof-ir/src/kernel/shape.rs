use super::{Expr, ExprId, Level, NameId, Pending};
// Match only the fixed depth of a schema, independently of the size and
// numbering of the imported DAG. Binder names and display hints are erased.
#[derive(Clone)]
pub(super) enum Shape {
    Field(super::structure::FieldTemplate),
    Var(u64),
    Prop,
    Type,
    TypeAt(NameId),
    Family(NameId, Vec<NameId>),
    // A container's last universe is the element universe of the
    // recursive family, possibly a compound level such as max u v.
    Container(NameId, Vec<NameId>, super::LevelId, Vec<(NameId, NameId)>),
    Data(NameId),
    AtOne(NameId),
    Successors(NameId, usize, Box<Shape>),
    Sort(NameId),
    Const(NameId, NameId),
    Rec(NameId, NameId, NameId),
    App(Box<Shape>, Box<Shape>),
    Pi(Box<Shape>, Box<Shape>),
    Lam(Box<Shape>, Box<Shape>),
}

impl Shape {
    pub(super) fn apply(self, args: impl IntoIterator<Item = Self>) -> Self {
        args.into_iter()
            .fold(self, |f, arg| Self::App(Box::new(f), Box::new(arg)))
    }

    pub(super) fn matches(&self, env: &Pending, id: ExprId) -> bool {
        match (self, env.expr(id)) {
            (Self::Field(template), _) => template.matches(env, id),
            (Self::Var(n), Expr::BVar(i)) => n == i,
            (Self::Prop, Expr::Sort(l)) => matches!(env.level(*l), Level::Zero),
            (Self::Type, Expr::Sort(l)) => {
                matches!(env.level(*l), Level::Succ(u) if matches!(env.level(*u), Level::Zero))
            }
            (Self::TypeAt(u), Expr::Sort(l)) => {
                matches!(env.level(*l), Level::Succ(v) if matches!(env.level(*v), Level::Param(n) if n == u))
            }
            (Self::Family(n, us), Expr::Const(m, args)) => {
                n == m
                    && us.len() == args.len()
                    && args
                        .iter()
                        .zip(us)
                        .all(|(&l, u)| matches!(env.level(l),Level::Param(p) if p==u))
            }
            (Self::Container(n, prefix, element, rename), Expr::Const(m, args)) => {
                n == m
                    && args.len() == prefix.len() + 1
                    && args
                        .iter()
                        .zip(prefix)
                        .all(|(&l, u)| matches!(env.level(l), Level::Param(p) if p == u))
                    && super::structure::FieldTemplate::levels_match(
                        env,
                        env,
                        vec![(*element, args[prefix.len()])],
                        rename,
                        0,
                    )
            }
            (Self::Data(n), Expr::Const(m, args)) => n == m && args.is_empty(),
            (Self::AtOne(n), Expr::Const(m, args)) => {
                n == m
                    && matches!(args.as_ref(),[u] if matches!(env.level(*u),Level::Succ(v) if matches!(env.level(*v),Level::Zero)))
            }
            (Self::Successors(succ, count, base), _) => {
                let mut tail = id;
                for _ in 0..*count {
                    let Expr::App(f, x) = *env.expr(tail) else {
                        return false;
                    };
                    if !Self::Data(*succ).matches(env, f) {
                        return false;
                    }
                    tail = x;
                }
                base.matches(env, tail)
            }
            (Self::Sort(u), Expr::Sort(l)) => matches!(env.level(*l), Level::Param(n) if n == u),
            (Self::Const(n, u), Expr::Const(m, args)) => {
                n == m
                    && matches!(args.as_ref(), [l] if matches!(env.level(*l), Level::Param(n) if n == u))
            }
            (Self::Rec(n, v, u), Expr::Const(m, args)) => {
                n == m
                    && matches!(args.as_ref(), [a, b]
                    if matches!(env.level(*a), Level::Param(p) if p == v)
                    && matches!(env.level(*b), Level::Param(p) if p == u))
            }
            (Self::App(f, x), Expr::App(g, y)) => f.matches(env, *g) && x.matches(env, *y),
            (Self::Pi(a, b), Expr::Forall(t)) | (Self::Lam(a, b), Expr::Lam(t)) => {
                a.matches(env, t.domain) && b.matches(env, t.body)
            }
            _ => false,
        }
    }
}

pub(super) fn bind(
    params: &[Shape],
    body: Shape,
    binder: fn(Box<Shape>, Box<Shape>) -> Shape,
) -> Shape {
    params.iter().rev().fold(body, |body, param| {
        binder(Box::new(param.clone()), Box::new(body))
    })
}
