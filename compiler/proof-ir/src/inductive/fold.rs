//! Polymorphic definitions by elimination of a list. A recursive result
//! is always the recursor's hypothesis, never a self-referencing constant.
use super::*;
use BinderInfo::{Default, Implicit};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DataSort {
    Element,
    List,
    Natural,
}

#[derive(Clone, Copy)]
pub enum ListBody {
    Head {
        list_first: bool,
    },
    Tail,
    /// An open term counts successors over the recursive result.
    Count {
        base: usize,
        step: UnaryTerm,
    },
}

impl ListBody {
    pub fn output(self) -> DataSort {
        match self {
            Self::Head { .. } => DataSort::Element,
            Self::Tail => DataSort::List,
            Self::Count { .. } => DataSort::Natural,
        }
    }

    pub fn inputs(self) -> &'static [DataSort] {
        use DataSort::*;
        match self {
            Self::Head { list_first: true } => &[List, Element],
            Self::Head { list_first: false } => &[Element, List],
            _ => &[List],
        }
    }
}

#[derive(Default)]
pub struct ListEnvironment<'a> {
    pub list: Option<(&'a str, [ListConstructor<'a>; 2])>,
    pub natural: Option<(&'a str, [UnaryConstructor<'a>; 2])>,
}

pub enum GenericSymbol {
    Local(usize),
    /// Canonical declaration name and number of explicit arguments.
    Global(String, usize),
}

pub struct GenericEquation<'a> {
    pub name: &'a str,
    pub parameter: &'a str,
    pub binders: Vec<(&'a str, DataSort)>,
    pub output: DataSort,
    pub lhs: Vec<GenericSymbol>,
    pub rhs: Vec<GenericSymbol>,
}

struct Types {
    u: NameId,
    level: LevelId,
    universe: LevelId,
    one: LevelId,
    list: Option<ExprId>,
    natural: Option<ExprId>,
}

impl ListEnvironment<'_> {
    fn build(&self, b: &mut Builder) -> Result<Types> {
        if let Some((path, variants)) = self.natural {
            unary(b, path, variants, [])?;
        }
        if let Some((path, variants)) = self.list {
            list::list(b, path, variants)?;
        }
        let u = b.name(NameId(0), "u");
        let level = b.level(Level::Param(u));
        let universe = b.level(Level::Succ(level));
        let one = b.level(Level::Succ(LevelId(0)));
        let list = if let Some((path, _)) = self.list {
            let name = b.path(path)?;
            Some(b.node(Expr::Const(name, Box::new([level]))))
        } else {
            None
        };
        let natural = if let Some((path, _)) = self.natural {
            let name = b.path(path)?;
            Some(b.node(Expr::Const(name, Box::new([]))))
        } else {
            None
        };
        Ok(Types {
            u,
            level,
            universe,
            one,
            list,
            natural,
        })
    }

    pub fn emit_definition(&self, name: &str, body: ListBody) -> Result<String> {
        let mut b = Builder::new();
        let types = self.build(&mut b)?;
        self.define(&mut b, &types, name, body)?;
        b.finish(self.list.context("missing list")?.0, Some(name))
    }

    pub fn open<'a>(
        &self,
        eq: &GenericEquation<'_>,
        definitions: impl IntoIterator<Item = (&'a str, ListBody)>,
        refl: Option<&[GenericSymbol]>,
    ) -> Result<(Goal, Option<Term>)> {
        let mut b = Builder::new();
        let types = self.build(&mut b)?;
        for (path, body) in definitions {
            self.define(&mut b, &types, path, body)?;
        }
        let alpha = b.name(NameId(0), eq.parameter);
        let sort = b.node(Expr::Sort(types.universe));
        let mut binders = vec![(alpha, sort, Implicit)];
        for (depth, &(name, domain)) in eq.binders.iter().enumerate() {
            let name = b.name(NameId(0), name);
            binders.push((name, types.domain(&mut b, domain, depth)?, Default));
        }
        let depth = eq.binders.len();
        let result = types.domain(&mut b, eq.output, depth)?;
        let level = types.sort(eq.output);
        let lhs = types.expression(&mut b, &eq.lhs, depth)?;
        let rhs = types.expression(&mut b, &eq.rhs, depth)?;
        let explicit = refl
            .map(|term| types.expression(&mut b, term, depth))
            .transpose()?;
        b.equation(
            eq.name,
            vec![types.u],
            binders,
            (result, level),
            [lhs, rhs],
            explicit,
        )
    }

    fn define(&self, b: &mut Builder, types: &Types, path: &str, body: ListBody) -> Result<()> {
        let (family, variants) = self.list.context("missing list")?;
        let family = b.path(family)?;
        let nil = variants
            .iter()
            .position(|v| matches!(v, ListConstructor::Nil(_)))
            .context("missing nil")?;
        let [alpha, xs, fallback, head, tail, ih, t] =
            ["α", "xs", "fallback", "head", "tail", "tail_ih", "t"].map(|s| b.name(NameId(0), s));
        let mut binders = vec![(alpha, b.node(Expr::Sort(types.universe)), Implicit)];
        let inputs = body.inputs();
        for (i, &input) in inputs.iter().enumerate() {
            let label = if input == DataSort::List {
                xs
            } else {
                fallback
            };
            binders.push((label, types.domain(b, input, i)?, Default));
        }
        let depth = inputs.len();
        let element = types.domain(b, DataSort::Element, depth)?;
        let list = types.domain(b, DataSort::List, depth)?;
        let major = b.node(Expr::BVar(u64::from(matches!(
            body,
            ListBody::Head { list_first: true }
        ))));
        let mut ty = types.domain(b, body.output(), depth)?;
        let result = types.domain(b, body.output(), depth + 1)?;
        let motive = b.binder(t, list, result, Default, true);
        let (empty, cell) = match body {
            ListBody::Head { list_first } => (
                b.node(Expr::BVar(u64::from(!list_first))),
                b.node(Expr::BVar(2)),
            ),
            ListBody::Tail => {
                let ctor = b
                    .groups
                    .iter()
                    .find(|g| g.types == [family])
                    .context("missing list")?
                    .ctors[nil];
                let ctor = b.node(Expr::Const(ctor, Box::new([types.level])));
                (b.apply(ctor, &[element]), b.node(Expr::BVar(1)))
            }
            ListBody::Count { base, step } => {
                let (path, ctors) = self.natural.context("missing natural numbers")?;
                let data = b.path(path)?;
                let [zero, succ] = match ctors {
                    [UnaryConstructor::Base(z), UnaryConstructor::Step(s)]
                    | [UnaryConstructor::Step(s), UnaryConstructor::Base(z)] => [z, s],
                    _ => anyhow::bail!("invalid unary family"),
                }
                .map(|label| {
                    let name = b.name(data, label);
                    b.node(Expr::Const(name, Box::new([])))
                });
                let recursive = b.node(Expr::BVar(0));
                (
                    b.chain(UnaryTerm::Closed(base), zero, succ, recursive)?,
                    b.chain(step, zero, succ, recursive)?,
                )
            }
        };
        // At the last binder the context is α, inputs, head, tail, ih.
        let ih_ty = types.domain(b, body.output(), depth + 2)?;
        let tail_ty = types.domain(b, DataSort::List, depth + 1)?;
        let cell = b.binder(ih, ih_ty, cell, Default, true);
        let cell = b.binder(tail, tail_ty, cell, Default, true);
        let cell = b.binder(head, element, cell, Default, true);
        let mut cases = [cell; 2];
        cases[nil] = empty;
        let rec = b.name(family, "rec");
        let rec = b.node(Expr::Const(
            rec,
            Box::new([types.sort(body.output()), types.level]),
        ));
        let mut value = b.apply(rec, &[element, motive, cases[0], cases[1], major]);
        for (label, domain, info) in binders.into_iter().rev() {
            ty = b.binder(label, domain, ty, info, false);
            value = b.binder(label, domain, value, info, true);
        }
        let name = b.path(path)?;
        b.declare(
            name,
            vec![types.u],
            ty,
            Kind::Definition {
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
                all: vec![name],
            },
        )
    }
}

impl Types {
    fn sort(&self, data: DataSort) -> LevelId {
        if data == DataSort::Natural {
            self.one
        } else {
            self.universe
        }
    }

    // depth counts the binders introduced after the element type.
    fn domain(&self, b: &mut Builder, data: DataSort, depth: usize) -> Result<ExprId> {
        if data == DataSort::Natural {
            return self.natural.context("missing natural number type");
        }
        let element = b.node(Expr::BVar(depth as u64));
        Ok(match data {
            DataSort::List => b.apply(self.list.context("missing list type")?, &[element]),
            _ => element,
        })
    }

    fn expression(&self, b: &mut Builder, terms: &[GenericSymbol], depth: usize) -> Result<ExprId> {
        let element = self.domain(b, DataSort::Element, depth)?;
        let mut stack = Vec::new();
        for term in terms.iter().rev() {
            ensure!(
                b.exprs.len() < kernel::TERM_LIMIT,
                "proof term limit exceeded"
            );
            let value = match term {
                GenericSymbol::Local(i) => {
                    ensure!(*i < depth, "unbound data parameter");
                    b.node(Expr::BVar((depth - 1 - i) as u64))
                }
                GenericSymbol::Global(path, arity) => {
                    let name = b.path(path)?;
                    let decl = b
                        .declarations
                        .get(&name)
                        .with_context(|| format!("unknown data declaration {path}"))?;
                    let mut f = if decl.level_params.is_empty() {
                        b.node(Expr::Const(name, Box::new([])))
                    } else {
                        let head = b.node(Expr::Const(name, Box::new([self.level])));
                        b.apply(head, &[element])
                    };
                    for _ in 0..*arity {
                        f = b.node(Expr::App(f, stack.pop().context("missing argument")?));
                    }
                    f
                }
            };
            stack.push(value);
        }
        ensure!(stack.len() == 1, "expected one data expression");
        Ok(stack[0])
    }
}
