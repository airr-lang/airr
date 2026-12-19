//! Constructors for unverified declarations. The frontend and the kernel's
//! reference model instantiate the same arithmetic equations in separate
//! arenas. No declarations, checked results or permissions cross that boundary.
use crate::{
    Binder, BinderInfo, Declaration, Expr, ExprId, Group, Hints, Kind, Level, LevelId, Name,
    NameId, Pending, Rule, Safety,
};

pub(crate) struct Terms(pub(crate) Pending);

// The term macros call these constructors thousands of times during one
// initialization. Inlining the arena writes duplicates them at every
// call site, particularly in the Wasm build.
impl Terms {
    #[inline(never)]
    pub(crate) fn path(&mut self, path: &str) -> NameId {
        path.split('.').fold(NameId(0), |pre, part| {
            let name = match part.parse() {
                Ok(i) => Name::Num(pre, i),
                Err(_) => Name::Str(pre, part.into()),
            };
            NameId(self.0.names.insert_full(name).0)
        })
    }

    #[inline(never)]
    pub(crate) fn level(&mut self, level: Level) -> LevelId {
        let levels = &mut self.0.levels;
        if let Some(i) = levels.iter().position(|u| u == &level) {
            return LevelId(i);
        }
        let id = LevelId(levels.len());
        levels.push(level);
        id
    }

    #[inline(never)]
    pub(crate) fn node(&mut self, expr: Expr) -> ExprId {
        let id = ExprId(self.0.exprs.len());
        self.0.exprs.push(expr);
        id
    }

    pub(crate) fn vars<const N: usize>(&mut self) -> [ExprId; N] {
        std::array::from_fn(|i| self.node(Expr::BVar(i as u64)))
    }

    #[inline(never)]
    pub(crate) fn constant(&mut self, path: &str, levels: &[LevelId]) -> ExprId {
        let name = self.path(path);
        self.node(Expr::Const(name, levels.into()))
    }

    #[inline(never)]
    pub(crate) fn app(&mut self, f: ExprId, x: ExprId) -> ExprId {
        self.node(Expr::App(f, x))
    }

    pub(crate) fn numeral(&mut self, nat: ExprId, digits: &str) -> ExprId {
        let n = self.node(Expr::Nat(digits.into()));
        let inst = self.constant("instOfNatNat", &[]);
        let instance = self.app(inst, n);
        let of_nat = self.constant("OfNat.ofNat", &[LevelId(0)]);
        let head = self.app(of_nat, nat);
        let head = self.app(head, n);
        self.app(head, instance)
    }

    #[inline(never)]
    pub(crate) fn bind(
        &mut self,
        args: &[ExprId],
        body: ExprId,
        wrap: fn(Binder) -> Expr,
    ) -> ExprId {
        args.iter().rev().fold(body, |body, &domain| {
            self.node(wrap(Binder {
                name: NameId(0),
                info: BinderInfo::Default,
                domain,
                body,
            }))
        })
    }

    pub(crate) fn insert(&mut self, name: NameId, levels: &[&str], ty: ExprId, kind: Kind) {
        let level_params = levels.iter().map(|u| self.path(u)).collect();
        let d = Declaration {
            line: 0,
            name,
            level_params,
            ty,
            kind,
        };
        assert!(self.0.declarations.insert(name, d).is_none());
    }

    pub(crate) fn declare(
        &mut self,
        path: &str,
        levels: &[&str],
        args: &[ExprId],
        result: ExprId,
        body: ExprId,
        theorem: bool,
    ) {
        let name = self.path(path);
        let ty = self.bind(args, result, Expr::Forall);
        let value = self.bind(args, body, Expr::Lam);
        let all = vec![name];
        let kind = if theorem {
            Kind::Theorem { value, all }
        } else {
            Kind::Definition {
                value,
                all,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            }
        };
        self.insert(name, levels, ty, kind);
    }

    // Each family here has one type and one recursor. Its parameters,
    // motive and minor premises also bind the front of every rule.
    pub(crate) fn family(
        &mut self,
        family: Family,
        ty: ExprId,
        rec_ty: ExprId,
        branches: &[(&str, u64, ExprId, ExprId)],
    ) {
        let Family {
            path,
            levels,
            num_params,
            num_indices,
            is_rec,
            k,
            motive,
        } = family;
        let name = self.path(path);
        let rec = self.path(&format!("{path}.rec"));
        let ctors: Vec<_> = branches.iter().map(|(path, ..)| self.path(path)).collect();
        self.insert(
            name,
            levels,
            ty,
            Kind::Inductive {
                num_params,
                num_indices,
                num_nested: 0,
                is_rec,
                is_reflexive: false,
                is_unsafe: false,
                all: vec![name],
                ctors: ctors.clone(),
            },
        );
        let mut prefix = vec![];
        let mut tail = rec_ty;
        for _ in 0..num_params as usize + 1 + branches.len() {
            let Expr::Forall(binder) = self.0.expr(tail) else {
                unreachable!()
            };
            prefix.push(binder.domain);
            tail = binder.body;
        }
        let mut rules = vec![];
        for (index, &(_, num_fields, ctor_ty, body)) in branches.iter().enumerate() {
            let ctor = ctors[index];
            self.insert(
                ctor,
                levels,
                ctor_ty,
                Kind::Constructor {
                    induct: name,
                    index: index as u64,
                    num_params,
                    num_fields,
                    is_unsafe: false,
                },
            );
            let rhs = self.bind(&prefix, body, Expr::Lam);
            rules.push(Rule {
                ctor,
                num_fields,
                rhs,
            });
        }
        let rec_levels: Vec<_> = motive.into_iter().chain(levels.iter().copied()).collect();
        self.insert(
            rec,
            &rec_levels,
            rec_ty,
            Kind::Recursor {
                num_params,
                num_indices,
                num_motives: 1,
                num_minors: rules.len() as u64,
                k,
                is_unsafe: false,
                all: vec![name],
                rules,
            },
        );
        self.0.groups.push(Group {
            types: vec![name],
            ctors,
            recs: vec![rec],
        });
    }
}

pub(crate) struct Family<'a> {
    pub(crate) path: &'a str,
    pub(crate) levels: &'a [&'a str],
    pub(crate) num_params: u64,
    pub(crate) num_indices: u64,
    pub(crate) is_rec: bool,
    pub(crate) k: bool,
    pub(crate) motive: Option<&'a str>,
}

// Kernel term notation. v0 is the innermost binder. In ("C" [u v] x y)
// the brackets instantiate universe parameters. (fun [A B] t) and
// (pi [A B] t) bind successive domains, so B can already refer to A.
// These macros expand to ordinary arena operations. No parser runs at
// startup, and references resolve against the caller's own arena.
macro_rules! level {
    ($m:ident, 0) => {
        LevelId(0)
    };
    ($m:ident, 1) => {
        $m.level(Level::Succ(LevelId(0)))
    };
    ($m:ident, $u:ident) => {{
        let n = $m.path(stringify!($u));
        $m.level(Level::Param(n))
    }};
    ($m:ident, (succ $l:tt)) => {{
        let l = level!($m, $l);
        $m.level(Level::Succ(l))
    }};
    ($m:ident, ($op:ident $l:tt $r:tt)) => {{
        let l = level!($m, $l);
        let r = level!($m, $r);
        $m.level(Level::$op(l, r))
    }};
}

macro_rules! term {
    ($m:ident, {$e:expr}) => { $e };
    ($m:ident, (sort $l:tt)) => {{
        let l = level!($m, $l);
        $m.node(Expr::Sort(l))
    }};
    ($m:ident, (pi [$($dom:tt)*] $body:tt)) => {{
        let domains = [$(term!($m, $dom)),*];
        let body = term!($m, $body);
        $m.bind(&domains, body, Expr::Forall)
    }};
    ($m:ident, (fun [$($dom:tt)*] $body:tt)) => {{
        let domains = [$(term!($m, $dom)),*];
        let body = term!($m, $body);
        $m.bind(&domains, body, Expr::Lam)
    }};
    ($m:ident, (let $ty:tt $value:tt $body:tt)) => {{
        let ty = term!($m, $ty);
        let value = term!($m, $value);
        let body = term!($m, $body);
        $m.node(Expr::Let { name: NameId(0), ty, value, body })
    }};
    ($m:ident, (proj $name:tt $index:literal $x:tt)) => {{
        let type_name = $m.path($name);
        let value = term!($m, $x);
        $m.node(Expr::Proj {type_name, index: $index, value})
    }};
    ($m:ident, ($name:tt [$($u:tt)*] $($arg:tt)*)) => {{
        let levels = [$(level!($m, $u)),*];
        let head = $m.constant($name, &levels);
        $(
            let arg = term!($m, $arg);
            let head = $m.app(head, arg);
        )*
        head
    }};
    ($m:ident, ($f:tt $($arg:tt)+)) => {{
        let head = term!($m, $f);
        $(
            let arg = term!($m, $arg);
            let head = $m.app(head, arg);
        )+
        head
    }};
    ($m:ident, $s:literal) => { $m.constant($s, &[]) };
    ($m:ident, $x:ident) => { $x };
}

macro_rules! decl {
    ($m:ident, $kind:ident $name:tt [$($u:ident)*] [$($dom:tt)*] $ty:tt => $body:tt) => {{
        let domains = [$(term!($m, $dom)),*];
        let ty = term!($m, $ty);
        let body = term!($m, $body);
        $m.declare($name, &[$(stringify!($u)),*], &domains, ty, body, decl!($kind));
    }};
    (def) => { false };
    (thm) => { true };
}

macro_rules! family {
    ($m:ident, $name:tt [$($u:ident)*] ($params:literal, $indices:literal, $rec:literal, $k:literal)
        $ty:tt, rec [$($r:ident)?] $rt:tt, $($ctor:tt $fields:literal $ct:tt => $rhs:tt),* $(,)?) => {{
        let family = Family {
            path: $name, levels: &[$(stringify!($u)),*],
            num_params: $params, num_indices: $indices, is_rec: $rec, k: $k,
            motive: None$(.or(Some(stringify!($r))))?,
        };
        let ty = term!($m, $ty);
        let rec_ty = term!($m, $rt);
        let branches = [$(($ctor, $fields, term!($m, $ct), term!($m, $rhs))),*];
        $m.family(family, ty, rec_ty, &branches);
    }};
}

pub(crate) use {decl, family, level, term};
pub(crate) mod arithmetic;
pub(crate) mod classes;
pub(crate) mod decisions;
pub(crate) mod division;
pub(crate) mod proofs;
