//! Closed statements over a single data family. The host resolves every
//! qualified name and checks the referenced AirR bodies before this step.
use super::*;

pub enum UnarySymbol {
    /// Index in source parameter order.
    Local(usize),
    Global(String),
    Numeral(Box<str>),
}

/// Each side lists applications from the outermost function to the leaf.
pub struct UnaryEquation<'a> {
    pub name: &'a str,
    pub binders: Vec<&'a str>,
    pub lhs: Vec<UnarySymbol>,
    pub rhs: Vec<UnarySymbol>,
}

impl UnaryEquation<'_> {
    /// Only explicit Eq::refl has a candidate here. A strategy receives the
    /// inspected goal without access to any preconstructed proof.
    pub fn open<'a>(
        &self,
        path: &str,
        variants: [UnaryConstructor<'_>; 2],
        definitions: impl IntoIterator<Item = (&'a str, UnaryBody)>,
        refl: Option<&[UnarySymbol]>,
    ) -> Result<(Goal, Option<Term>)> {
        let mut b = Builder::new();
        let ids = unary(&mut b, path, variants, definitions)?;
        let data = ids.data;
        let lhs = b.expression(&self.lhs, self.binders.len())?;
        let rhs = b.expression(&self.rhs, self.binders.len())?;
        let binders = self
            .binders
            .iter()
            .map(|label| (b.name(NameId(0), label), data, BinderInfo::Default))
            .collect();
        let explicit = refl
            .map(|term| b.expression(term, self.binders.len()))
            .transpose()?;
        b.equation(
            self.name,
            vec![],
            binders,
            (data, LevelId(1)),
            [lhs, rhs],
            explicit,
        )
    }
}

impl Builder {
    pub(super) fn equation(
        self,
        path: &str,
        levels: Vec<NameId>,
        binders: Vec<(NameId, ExprId, BinderInfo)>,
        carrier: (ExprId, LevelId),
        sides: [ExprId; 2],
        explicit: Option<ExprId>,
    ) -> Result<(Goal, Option<Term>)> {
        self.equation_with_policy(
            path,
            levels,
            binders,
            carrier,
            sides,
            explicit,
            AxiomPolicy::AirrStrict,
        )
    }

    pub(super) fn equation_with_policy(
        mut self,
        path: &str,
        levels: Vec<NameId>,
        binders: Vec<(NameId, ExprId, BinderInfo)>,
        (data, level): (ExprId, LevelId),
        [lhs, rhs]: [ExprId; 2],
        explicit: Option<ExprId>,
        options: impl Into<ProofOptions>,
    ) -> Result<(Goal, Option<Term>)> {
        let b = &mut self;
        let (eq, intro) = b.equality()?;
        let eq = b.node(Expr::Const(eq, Box::new([level])));
        let mut ty = b.apply(eq, &[data, lhs, rhs]);
        for (binder, domain, info) in binders.into_iter().rev() {
            ty = b.binder(binder, domain, ty, info, false);
        }
        let candidate = explicit.map(|x| {
            let ctor = b.node(Expr::Const(intro, Box::new([level])));
            b.apply(ctor, &[data, x])
        });
        self.open_theorem_with_policy(path, levels, ty, candidate, options)
    }

    pub(super) fn open_theorem(
        self,
        path: &str,
        levels: Vec<NameId>,
        ty: ExprId,
        candidate: Option<ExprId>,
    ) -> Result<(Goal, Option<Term>)> {
        self.open_theorem_with_policy(path, levels, ty, candidate, AxiomPolicy::AirrStrict)
    }

    pub(super) fn open_theorem_with_policy(
        mut self,
        path: &str,
        levels: Vec<NameId>,
        ty: ExprId,
        candidate: Option<ExprId>,
        options: impl Into<ProofOptions>,
    ) -> Result<(Goal, Option<Term>)> {
        let name = self.path(path)?;
        // into_goal inspects only the type. The placeholder is replaced
        // before any candidate is checked or exported.
        self.declare(
            name,
            levels,
            ty,
            Kind::Theorem {
                value: ty,
                all: vec![name],
            },
        )?;
        let goal = self.pending().into_goal_with_policy(path, options)?;
        let term = candidate.map(|id| goal.term(id));
        Ok((goal, term))
    }
}

impl Builder {
    fn expression(&mut self, chain: &[UnarySymbol], depth: usize) -> Result<ExprId> {
        let mut arg = None;
        for symbol in chain.iter().rev() {
            ensure!(
                self.exprs.len() < kernel::TERM_LIMIT,
                "proof term limit exceeded"
            );
            let f = match symbol {
                UnarySymbol::Numeral(n) => self.nat_literal(n)?,
                UnarySymbol::Local(i) => {
                    ensure!(*i < depth, "unbound data parameter");
                    self.node(Expr::BVar((depth - 1 - i) as u64))
                }
                UnarySymbol::Global(path) => {
                    let name = self.path(path)?;
                    ensure!(
                        self.declarations.contains_key(&name),
                        "unknown data declaration {path}"
                    );
                    self.node(Expr::Const(name, Box::new([])))
                }
            };
            arg = Some(match arg {
                None => f,
                Some(x) => self.node(Expr::App(f, x)),
            });
        }
        arg.context("empty data expression")
    }

    // Build the full polymorphic equality family. Its schema and computation
    // rule go through the same independent checks as an imported declaration.
    pub(super) fn equality(&mut self) -> Result<(NameId, NameId)> {
        use BinderInfo::{Default, Implicit};
        let root = NameId(0);
        let family = self.name(root, "Eq");
        let ctor = self.name(family, "refl");
        let rec = self.name(family, "rec");
        let [u, m, alpha, arg, motive, minor, h] =
            ["u_1", "u", "α", "a", "motive", "refl", "t"].map(|s| self.name(root, s));
        let anonymous = self.hygienic_binder("a");
        let level = self.level(Level::Param(u));
        let output = self.level(Level::Param(m));
        let sort = self.node(Expr::Sort(level));
        let target = self.node(Expr::Sort(output));
        let prop = self.node(Expr::Sort(LevelId(0)));
        let v = [0, 1, 2, 3, 4].map(|i| self.node(Expr::BVar(i)));
        let eq = self.node(Expr::Const(family, Box::new([level])));
        let refl = self.node(Expr::Const(ctor, Box::new([level])));
        let ty = self.pi(anonymous, v[1], prop);
        let ty = self.pi(anonymous, v[0], ty);
        let ty = self.binder(alpha, sort, ty, Implicit, false);
        let intro = self.apply(eq, &[v[1], v[0], v[0]]);
        let intro = self.pi(arg, v[0], intro);
        let intro = self.binder(alpha, sort, intro, Implicit, false);

        // A, a, motive : (b : A) → Eq A a b → Sort m,
        // minor : motive a (refl A a), b, h : Eq A a b ⊢ motive b h
        let evidence = self.apply(eq, &[v[2], v[1], v[0]]);
        let result = self.pi(h, evidence, target);
        let motive_ty = self.pi(anonymous, v[1], result);
        let same = self.apply(refl, &[v[2], v[1]]);
        let minor_ty = self.apply(v[0], &[v[1], same]);
        let major_ty = self.apply(eq, &[v[4], v[3], v[0]]);
        let result = self.apply(v[3], &[v[1], v[0]]);
        let result = self.pi(h, major_ty, result);
        let mut rec_ty = self.binder(anonymous, v[3], result, Implicit, false);
        let mut rhs = v[0];
        for (name, domain, info) in [
            (minor, minor_ty, Default),
            (motive, motive_ty, Implicit),
            (anonymous, v[0], Implicit),
            (alpha, sort, Implicit),
        ] {
            rec_ty = self.binder(name, domain, rec_ty, info, false);
            let visibility = if name == alpha { Implicit } else { Default };
            rhs = self.binder(name, domain, rhs, visibility, true);
        }
        self.group(Signature {
            family,
            rec,
            universes: vec![u],
            num_params: 2,
            num_indices: 1,
            is_rec: false,
            k: true,
            ty,
            ctor_types: [intro],
            motive_universe: Some(m),
            rec_ty,
            rules: [Rule {
                ctor,
                num_fields: 0,
                rhs,
            }],
        })?;
        Ok((family, ctor))
    }
}
