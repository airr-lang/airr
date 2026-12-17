//! The first source fragment for imported theorems specializes data to Nat
//! and unary functions to Nat -> Nat. Use the actual implicit telescope and
//! leave all checking of the resulting applications to the kernel.
use super::*;
use anyhow::bail;
use std::collections::{HashMap, HashSet};

pub enum Symbol {
    Local(usize, usize),
    Global(String, usize),
    Numeral(String),
    Add,
    Mul,
}

pub struct Application<'a> {
    pub name: &'a str,
    /// In source order, true for a unary function parameter.
    pub parameters: Vec<(&'a str, bool)>,
    pub lhs: Vec<Symbol>,
    /// With no right side, the left side is itself a proposition.
    pub rhs: Option<Vec<Symbol>>,
    pub proof: Vec<Symbol>,
}

impl Application<'_> {
    // The head of the evidence is the theorem. All other globals are data
    // or proposition definitions checked in its package.
    fn symbols(&self) -> impl Iterator<Item = &Symbol> {
        self.proof
            .iter()
            .chain(&self.lhs)
            .chain(self.rhs.iter().flatten())
    }
}

impl Pending {
    pub(crate) fn complete_groups(&self, deps: &mut HashSet<NameId>) {
        for group in self.groups() {
            if group.members().any(|id| deps.contains(id)) {
                deps.extend(group.members());
            }
        }
    }

    /// Build in a private copy of just the selected closure. The original
    /// environment cannot see the caller's new theorem or any added types.
    pub fn prove_application(&self, app: &Application<'_>) -> Result<Solution> {
        self.prove_application_with_policy(app, AxiomPolicy::AirrStrict)
    }

    pub fn prove_application_with_policy(
        &self,
        app: &Application<'_>,
        options: impl Into<ProofOptions>,
    ) -> Result<Solution> {
        let Some(Symbol::Global(theorem, _)) = app.proof.first() else {
            bail!("expected an imported theorem");
        };
        let options = options.into();
        let mut checker = options.checker(self);
        let checked = checker
            .check_named(theorem, true)
            .map_err(|e| AxiomReport::via(app.name, e))?;
        let root = self.find(theorem).context("missing theorem")?;
        let mut deps: HashSet<_> = checked.dependencies().map(|d| d.name).collect();
        for sym in app.symbols().skip(1) {
            if let Symbol::Global(path, _) = sym {
                let def = checker
                    .check_definition(path)
                    .map_err(|e| AxiomReport::via(app.name, e))?;
                deps.insert(self.find(path).context("missing definition")?.name);
                deps.extend(def.dependencies().map(|d| d.name));
            }
        }
        drop(checker);
        self.complete_groups(&mut deps);
        let text = self.export(root.name, root.value().context("missing proof")?, &deps)?;
        let env = Pending::read(text.as_bytes())?;
        env.apply_nat(app, options)
    }

    fn apply_nat(self, app: &Application<'_>, options: ProofOptions) -> Result<Solution> {
        let equality = if app.rhs.is_some() {
            let eq = self.check_inductive("Eq")?;
            ensure!(
                eq.ctors.len() == 1
                    && self.find("Eq.refl").is_some_and(|d| eq.ctors == [d.name])
                    && self.find("Eq.rec").is_some_and(|d| eq.recs == [d.name]),
                "expected the standard Eq group"
            );
            Some(eq.types[0])
        } else {
            None
        };
        let natural = if let Some(d) = self.find("Nat") {
            let g = self.check_inductive("Nat")?;
            let zero = self.find("Nat.zero").context("missing Nat.zero")?;
            let succ = self.find("Nat.succ").context("missing Nat.succ")?;
            ensure!(
                g.ctors == [zero.name, succ.name]
                    && self.find("Nat.rec").is_some_and(|r| g.recs == [r.name])
                    && matches!(
                        d.kind,
                        Kind::Inductive {
                            num_params: 0,
                            num_indices: 0,
                            ..
                        }
                    )
                    && matches!(zero.kind, Kind::Constructor { num_fields: 0, .. }),
                "expected the standard Nat group"
            );
            Some([d.name, zero.name, succ.name])
        } else {
            None
        };
        let mut globals = HashMap::new();
        let (mut needs_add, mut needs_mul) = (false, false);
        for s in app.symbols() {
            needs_add |= matches!(s, Symbol::Add | Symbol::Mul);
            needs_mul |= matches!(s, Symbol::Mul);
            if let Symbol::Global(path, _) = s {
                let d = self
                    .find(path)
                    .with_context(|| format!("unknown declaration {path}"))?;
                let mut ty = d.ty;
                let mut implicit = Vec::new();
                while let Expr::Forall(b) = self.expr(ty) {
                    if b.info == BinderInfo::Default {
                        break;
                    }
                    ensure!(
                        b.info != BinderInfo::InstImplicit,
                        "{path} requires a type class instance"
                    );
                    implicit.push(match self.expr(b.domain) {
                        Expr::Sort(_) => false,
                        Expr::Forall(pi) if matches!(self.expr(pi.body), Expr::Sort(_)) => true,
                        _ => bail!(
                            "cannot infer implicit parameter {} of {path}",
                            self.display_name(b.name)
                        ),
                    });
                    ty = b.body;
                }
                globals.insert(path.as_str(), (d.name, d.level_params.len(), implicit));
            }
        }
        // A selected theorem may not depend on either operation. Use Lean's
        // definitions only after matching the full standard templates, and
        // build missing operations from the checked Nat recursor.
        let existing = |op| -> Result<Option<NameId>> {
            let Some(d) = self.find(op) else {
                return Ok(None);
            };
            ensure!(
                kernel::standard_nat_operation(&self, op),
                "expected standard {op}"
            );
            Ok(Some(d.name))
        };
        let add = if needs_add {
            existing("Nat.add")?
        } else {
            None
        };
        let mul = if needs_mul {
            existing("Nat.mul")?
        } else {
            None
        };
        let mut b = Builder::from(self);
        let ids = match natural {
            Some(names) => {
                let [data, zero, succ] = names.map(|n| b.node(Expr::Const(n, Box::new([]))));
                UnaryIds { data, zero, succ }
            }
            None => unary(&mut b, "Nat", NAT_CONSTRUCTORS, [])?,
        };
        let nat = ids.data;
        let one = b.level(Level::Succ(LevelId(0)));
        let mut operation = |name, add| match name {
            Some(n) => Ok(b.node(Expr::Const(n, Box::new([])))),
            None => b.nat_operation(ids, one, add),
        };
        let add = needs_add.then(|| operation(add, None)).transpose()?;
        let mul = needs_mul.then(|| operation(mul, add)).transpose()?;
        let arrow = b.pi(NameId(0), nat, nat);
        let family = b.binder(NameId(0), nat, nat, BinderInfo::Default, true);
        let mut expression = |symbols: &[Symbol]| -> Result<ExprId> {
            let mut stack = vec![];
            for s in symbols.iter().rev() {
                let (mut f, n) = match s {
                    Symbol::Local(i, n) => {
                        ensure!(*i < app.parameters.len(), "unbound local");
                        (
                            b.node(Expr::BVar((app.parameters.len() - 1 - i) as u64)),
                            *n,
                        )
                    }
                    Symbol::Global(path, n) => {
                        let (name, levels, implicit) = &globals[path.as_str()];
                        let mut term = b.node(Expr::Const(*name, vec![one; *levels].into()));
                        for &dependent in implicit {
                            term = b.node(Expr::App(term, if dependent { family } else { nat }));
                        }
                        (term, *n)
                    }
                    Symbol::Numeral(s) => (b.nat_literal(s)?, 0),
                    Symbol::Add => (add.context("missing Nat.add")?, 2),
                    Symbol::Mul => (mul.context("missing Nat.mul")?, 2),
                };
                for _ in 0..n {
                    f = b.node(Expr::App(f, stack.pop().context("missing argument")?));
                }
                ensure!(
                    b.exprs.len() < kernel::TERM_LIMIT,
                    "proof term limit exceeded"
                );
                stack.push(f);
            }
            ensure!(stack.len() == 1, "invalid application");
            Ok(stack[0])
        };
        let lhs = expression(&app.lhs)?;
        let rhs = app.rhs.as_deref().map(&mut expression).transpose()?;
        let proof = expression(&app.proof)?;
        let mut ty = if let Some(rhs) = rhs {
            let head = b.node(Expr::Const(
                equality.context("missing Eq")?,
                Box::new([one]),
            ));
            b.apply(head, &[nat, lhs, rhs])
        } else {
            lhs
        };
        for &(name, function) in app.parameters.iter().rev() {
            let name = b.name(NameId(0), name);
            ty = b.pi(name, if function { arrow } else { nat }, ty);
        }
        let (goal, term) =
            b.open_theorem_with_policy(app.name, vec![], ty, Some(proof), options)?;
        goal.solve(&term.context("missing proof application")?)
    }
}
