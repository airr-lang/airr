//! Elaborate the AirR proofs, then specialize their higher-order arguments
//! to the actual operations. These are ordinary pending declarations. Never
//! cache a check result, a program goal or a candidate proof here.
use crate::{
    Binder, BinderInfo, Declaration, Expr, ExprId, Hints, Kind, Level, LevelId, Name, NameId,
    Pending, ProofSource, Safety, parse_proof_decl,
};
use anyhow::{Context, Result, ensure};
use std::cell::RefCell;
use std::sync::OnceLock;

fn compile(sources: &[&str]) -> Result<Pending> {
    let mut items = Vec::new();
    for mut text in sources.iter().copied() {
        let tokens: Vec<_> = std::iter::from_fn(|| {
            if text.is_empty() {
                return None;
            }
            let start = text;
            let kind = airr_lexer::next_kind(&mut text);
            Some((kind, &start[..start.len() - text.len()]))
        })
        .filter(|(kind, _)| !matches!(kind, airr_lexer::Kind::Skip | airr_lexer::Kind::Newline))
        .collect();
        let mut rest = &tokens[..];
        while !rest.is_empty() {
            let item = parse_proof_decl(rest.iter().copied()).map_err(|e| {
                anyhow::anyhow!("contract near {:?}: {}", rest.get(e.token), e.message)
            })?;
            let ProofSource::Claim(claim) = item.proof else {
                anyhow::bail!("expected a contract proof in {}", item.proof.name())
            };
            let name = match claim.name {
                "same" | "join" => format!("Sequence.{}", claim.name),
                _ => claim.name.to_owned(),
            };
            items.push((name, claim));
            rest = &rest[item.consumed..];
        }
    }
    Pending::claims(&items)
}

mod count;
mod prefix;
mod range;
pub(super) use range::instantiate;

type Cache = OnceLock<Result<Pending, String>>;

pub(super) fn fingerprint(env: &Pending, roots: &[&str]) -> Result<String> {
    let graph = env.graph();
    let mut bytes = b"airr-contracts-v2".to_vec();
    for &name in roots {
        let node = graph
            .find(name)
            .with_context(|| format!("missing contract {name}"))?;
        bytes.extend(node.transitive);
    }
    Ok(super::digest(&bytes))
}

pub(super) fn check(env: &Pending, roots: &[&str]) -> Result<()> {
    let mut lib = env.library(Default::default());
    for &name in roots {
        let checked = lib.check_named(name, true)?;
        let report = checked.axiom_report();
        ensure!(report.allowed.is_empty() && report.used.is_some_and(|a| a.is_empty()));
    }
    Ok(())
}

fn cached(
    cache: &'static Cache,
    init: impl FnOnce() -> Result<Pending>,
) -> Result<&'static Pending> {
    cache
        .get_or_init(|| init().map_err(|e| format!("{e:#}")))
        .as_ref()
        .map_err(|e| anyhow::anyhow!("{e}"))
}

// Only the variable targets get a private arena. Prefix proofs are read-only.
pub(super) fn fresh(env: &Pending) -> Pending {
    Pending {
        metadata: env.metadata.clone(),
        names: env.names.clone(),
        levels: env.levels.clone(),
        exprs: env.exprs.clone(),
        declarations: env.declarations.clone(),
        groups: env.groups.clone(),
        group_index: Default::default(),
        dependency_index: None,
    }
}

/// Pending declarations for pointwise balances and finite multiplicities.
pub fn counts() -> Result<&'static Pending> {
    static CACHE: Cache = OnceLock::new();
    cached(&CACHE, || sequence(false))
}

/// Pending declarations for prefix accesses and the frame theorem.
pub fn frame() -> Result<&'static Pending> {
    static CACHE: Cache = OnceLock::new();
    cached(&CACHE, || sequence(true))
}

fn sequence(frame: bool) -> Result<Pending> {
    let mut sources = vec![include_str!("Count.airr")];
    if frame {
        sources.push(include_str!("Prefix.airr"));
    }
    let mut b = Builder::new(compile(&sources)?);
    count::declare(&mut b)?;
    if frame {
        prefix::declare(&mut b)?;
        b.finish(&super::prefix::ROOTS)
    } else {
        b.finish(&[
            "Sequence.same",
            "Sequence.join",
            "Sequence.unchanged",
            "Sequence.parallel",
            "Sequence.crossed",
            "Sequence.permute",
        ])
    }
}

/// Pending declarations for the two range rules, including exact halving.
pub fn costs() -> Result<&'static Pending> {
    static CACHE: Cache = OnceLock::new();
    cached(&CACHE, || {
        let mut b = Builder::new(compile(&[include_str!("RangeCost.airr")])?);
        range::declare(&mut b)?;
        b.finish(&["RangeCost.exactRange", "RangeCost.upperRange"])
    })
}

// Named locals let the same term appear under different binders. Resolve
// indices only when closing the declaration, including each binder domain.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Var(&'static str),
    Global(&'static str),
    Sort(u8),
    Num(usize),
    Node(usize),
}
use Term::{Global, Num, Var};
const N: Term = Global("Nat");
const TYPE: Term = Term::Sort(1);
const PROP: Term = Term::Sort(0);
const A: Term = Var("α");
const DEC: Term = Var("dec");
type Param = (Term, Term);

enum Op {
    Constant(&'static str, &'static [u8]),
    Apply(Term, Vec<Term>),
    Bind(bool, Vec<Param>, Term),
}

struct Builder {
    env: Pending,
    ops: RefCell<Vec<Op>>,
}

impl Builder {
    // Keep only the contract dependencies. In particular a candidate cannot
    // refer to an unrelated theorem from the elaborator's math library.
    fn finish(self, roots: &[&str]) -> Result<Pending> {
        let names = roots
            .iter()
            .map(|name| {
                self.env
                    .find(name)
                    .map(|d| d.name)
                    .with_context(|| format!("missing contract {name}"))
            })
            .collect::<Result<Vec<_>>>()?;
        let deps = self.env.graph().required(names);
        self.env.selected(&deps)
    }

    fn new(env: Pending) -> Self {
        Self {
            env,
            ops: Default::default(),
        }
    }

    fn node(&self, op: Op) -> Term {
        let mut ops = self.ops.borrow_mut();
        let id = ops.len();
        ops.push(op);
        Term::Node(id)
    }

    fn app(&self, f: Term, args: &[Term]) -> Term {
        self.node(Op::Apply(f, args.into()))
    }
    fn call(&self, name: &'static str, args: &[Term]) -> Term {
        self.app(Global(name), args)
    }
    fn poly(&self, name: &'static str, levels: &'static [u8], args: &[Term]) -> Term {
        self.app(self.node(Op::Constant(name, levels)), args)
    }

    fn pi(&self, args: &[Param], body: Term) -> Term {
        self.node(Op::Bind(false, args.into(), body))
    }
    fn lam(&self, args: &[Param], body: Term) -> Term {
        self.node(Op::Bind(true, args.into(), body))
    }
    fn arrow(&self, domain: Term, body: Term) -> Term {
        self.pi(&[(Var("_"), domain)], body)
    }
    fn eq(&self, t: Term, x: Term, y: Term) -> Term {
        self.poly("Eq", &[1], &[t, x, y])
    }
    fn refl(&self, t: Term, x: Term) -> Term {
        self.poly("Eq.refl", &[1], &[t, x])
    }
    fn symm(&self, t: Term, x: Term, y: Term, h: Term) -> Term {
        self.poly("Eq.symm", &[1], &[t, x, y, h])
    }
    fn lt(&self, a: Term, b: Term) -> Term {
        self.call("Nat.lt", &[a, b])
    }
    fn le(&self, a: Term, b: Term) -> Term {
        self.call("Nat.le", &[a, b])
    }
    fn add(&self, a: Term, b: Term) -> Term {
        self.call("Nat.add", &[a, b])
    }
    fn succ(&self, a: Term) -> Term {
        self.call("Nat.succ", &[a])
    }

    fn def(&mut self, name: &str, args: &[Param], ty: Term, value: Term) -> Result<()> {
        self.declare(name, args, ty, value, false)
    }
    fn thm(&mut self, name: &str, args: &[Param], ty: Term, value: Term) -> Result<()> {
        self.declare(name, args, ty, value, true)
    }

    fn declare(
        &mut self,
        path: &str,
        args: &[Param],
        ty: Term,
        value: Term,
        theorem: bool,
    ) -> Result<()> {
        let ty = self.pi(args, ty);
        let value = self.lam(args, value);
        let mut scope = vec![];
        let mut close = |term| {
            lower(&mut self.env, self.ops.get_mut(), &mut scope, term)
                .with_context(|| format!("closing {path}"))
        };
        let ty = close(ty)?;
        let value = close(value)?;
        let name = path
            .split('.')
            .fold(NameId(0), |n, s| intern(&mut self.env, n, s));
        ensure!(
            !self.env.declarations.contains_key(&name),
            "duplicate declaration {path}"
        );
        let all = vec![name];
        let kind = if theorem {
            Kind::Theorem { value, all }
        } else {
            Kind::Definition {
                value,
                all,
                hints: Hints::Regular(1),
                safety: Safety::Safe,
            }
        };
        self.env.declarations.insert(
            name,
            Declaration {
                name,
                ty,
                kind,
                level_params: vec![],
                line: 1,
            },
        );
        Ok(())
    }
}

fn intern(env: &mut Pending, parent: NameId, label: &str) -> NameId {
    NameId(env.names.insert_full(Name::Str(parent, label.into())).0)
}

fn push(env: &mut Pending, expr: Expr) -> ExprId {
    let id = ExprId(env.exprs.len());
    env.exprs.push(expr);
    id
}

fn lower(env: &mut Pending, ops: &[Op], scope: &mut Vec<Term>, term: Term) -> Result<ExprId> {
    let level = |n| match n {
        0 => LevelId(0),
        1 => LevelId(
            env.levels
                .iter()
                .position(|u| *u == Level::Succ(LevelId(0)))
                .expect("Type"),
        ),
        _ => unreachable!(),
    };
    let constant = |name: &str, levels: &[u8]| -> Result<Expr> {
        let d = env
            .find(name)
            .with_context(|| format!("missing contract dependency {name}"))?;
        ensure!(
            d.level_params.len() == levels.len(),
            "universe arity for {name}"
        );
        Ok(Expr::Const(
            d.name,
            levels.iter().copied().map(level).collect(),
        ))
    };
    let expr = match term {
        Var(label) => {
            let i = scope
                .iter()
                .rev()
                .position(|x| *x == term)
                .with_context(|| format!("unbound contract variable {label}"))?;
            Expr::BVar(i as u64)
        }
        Global(name) => constant(name, &[])?,
        Term::Num(n) => Expr::Nat(n.to_string().into()),
        Term::Sort(n) => Expr::Sort(level(n)),
        Term::Node(index) => match &ops[index] {
            Op::Constant(name, levels) => constant(name, levels)?,
            Op::Apply(f, args) => {
                let mut head = lower(env, ops, scope, *f)?;
                for &arg in args {
                    let x = lower(env, ops, scope, arg)?;
                    head = push(env, Expr::App(head, x));
                }
                return Ok(head);
            }
            Op::Bind(lambda, params, body) => {
                let mut binders = vec![];
                for &(x, ty) in params {
                    let Var(label) = x else {
                        anyhow::bail!("expected local binder")
                    };
                    ensure!(
                        label == "_" || !scope.contains(&x),
                        "shadowed contract variable {label}"
                    );
                    let domain = lower(env, ops, scope, ty)?;
                    let name = intern(env, NameId(0), label);
                    let info = match x {
                        A => BinderInfo::Implicit,
                        DEC => BinderInfo::InstImplicit,
                        _ => BinderInfo::Default,
                    };
                    binders.push((domain, name, info));
                    scope.push(x);
                }
                let mut result = lower(env, ops, scope, *body)?;
                for (domain, name, info) in binders.into_iter().rev() {
                    scope.pop();
                    let b = Binder {
                        name,
                        domain,
                        info,
                        body: result,
                    };
                    result = push(
                        env,
                        if *lambda {
                            Expr::Lam(b)
                        } else {
                            Expr::Forall(b)
                        },
                    );
                }
                return Ok(result);
            }
        },
    };
    Ok(push(env, expr))
}
