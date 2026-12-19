//! Binary Nat arithmetic and recursion. A recursive argument is encoded
//! together with its bound so it cannot diverge from the proof.
use super::*;
mod equation;

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub enum NatDefinition {
    Fold(NatFold),
    Tail(NatTail),
    Binary {
        parameters: [String; 2],
        body: Vec<NatTerm>,
    },
}

impl NatDefinition {
    pub fn arity(&self) -> usize {
        match self {
            Self::Fold(_) => 1,
            Self::Tail(_) | Self::Binary { .. } => 2,
        }
    }
}

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub struct NatTail {
    pub parameters: [String; 2],
    pub measure_first: bool,
    pub base: Vec<NatTerm>,
    pub next: Vec<NatTerm>,
    /// The new measure is zero or the remainder of this expression by the old measure.
    pub dividend: Option<Vec<NatTerm>>,
}

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub enum NatTerm {
    Measure,
    Other,
    Literal(String),
    Add,
    Mul,
    Sub,
    Rem,
}

impl NatTail {
    pub fn check(&self, name: &str, options: ProofOptions) -> Result<AxiomReport> {
        NatDefinition::Tail(self.clone()).check(name, options)
    }

    pub fn emit(&self, name: &str, options: ProofOptions) -> Result<String> {
        NatDefinition::Tail(self.clone()).emit(name, options)
    }
}

impl NatDefinition {
    fn environment(self, name: &str, options: ProofOptions) -> Result<Pending> {
        Pending::with_nat_definitions(
            &[],
            &std::collections::BTreeMap::from([(name.to_owned(), self)]),
            None,
            options,
            None,
            |_, _, _| Ok(None),
            |_, _, _| anyhow::bail!("unexpected proof step in a Nat definition"),
            |_, _, _| {},
        )
    }

    pub fn check(self, name: &str, options: ProofOptions) -> Result<AxiomReport> {
        let env = self.environment(name, options.clone())?;
        let checked = options.checker(&env).check_definition(name)?;
        Ok(checked.axiom_report())
    }

    pub fn emit(self, name: &str, options: ProofOptions) -> Result<String> {
        let env = self.environment(name, options.clone())?;
        let checked = options.checker(&env).check_definition(name)?;
        let mut deps = checked.dependencies().map(|d| d.name).collect();
        env.complete_groups(&mut deps);
        let root = env.find(name).context("missing Nat definition")?;
        let out = env.export(root.name, root.value().context("missing Nat body")?, &deps)?;
        let fresh = Pending::read(out.as_bytes())?;
        ensure!(
            options
                .checker(&fresh)
                .check_definition(name)?
                .axiom_report()
                == checked.axiom_report(),
            "export changed dependencies of {name}"
        );
        Ok(out)
    }
}

impl Builder {
    fn nat_call(&mut self, path: &str, levels: &[LevelId], args: &[ExprId]) -> Result<ExprId> {
        let name = self.path(path)?;
        ensure!(
            self.declarations.contains_key(&name),
            "missing {path} for Nat recursion"
        );
        let head = self.node(Expr::Const(name, levels.into()));
        Ok(self.apply(head, args))
    }

    fn nat_body(&mut self, terms: &[NatTerm], measure: ExprId, other: ExprId) -> Result<ExprId> {
        let mut stack = Vec::new();
        for op in terms {
            let item = match op {
                NatTerm::Measure => measure,
                NatTerm::Other => other,
                NatTerm::Literal(digits) => self.nat_literal(digits)?,
                _ => {
                    let path = match op {
                        NatTerm::Add => "Nat.add",
                        NatTerm::Mul => "Nat.mul",
                        NatTerm::Sub => "Nat.sub",
                        NatTerm::Rem => "Nat.mod",
                        _ => unreachable!(),
                    };
                    let right = stack.pop().context("missing right operand")?;
                    let left = stack.pop().context("missing left operand")?;
                    self.nat_call(path, &[], &[left, right])?
                }
            };
            stack.push(item);
        }
        ensure!(stack.len() == 1, "invalid Nat expression");
        Ok(stack[0])
    }

    pub(super) fn nat_binary(
        &mut self,
        name: NameId,
        parameters: &[String; 2],
        terms: &[NatTerm],
        nat: UnaryIds,
    ) -> Result<()> {
        let [left, right] = [1, 0].map(|i| self.node(Expr::BVar(i)));
        let body = self.nat_body(terms, left, right)?;
        self.declare_binary(name, parameters, body, nat)
    }

    pub(super) fn nat_tail(
        &mut self,
        name: NameId,
        tail: &NatTail,
        nat: UnaryIds,
        one: LevelId,
    ) -> Result<()> {
        let [v0, v1, v2, v3] = [0, 1, 2, 3].map(|i| self.node(Expr::BVar(i)));
        let [n, x, k, rec, h] = ["n", "x", "k", "rec", "h"].map(|s| self.name(NameId(0), s));
        let lambda =
            |b: &mut Self, key, ty, body| b.binder(key, ty, body, BinderInfo::Default, true);
        let result = self.pi(x, nat.data, nat.data);
        let motive = lambda(self, n, nat.data, result);
        let identity = lambda(self, n, nat.data, v0);
        // rec : (k : Nat) → k < n → Nat → Nat
        let lt = self.order_relation(nat.data, true)?;
        let less = self.apply(lt, &[v0, v1]);
        let arrow = self.pi(h, less, result);
        let rec_type = self.pi(k, nat.data, arrow);

        // Inside fun n rec x, the measure is index 2. Both branches of
        // dite introduce a proof, bringing the measure to index 3.
        let test = self.nat_call("Eq", &[one], &[nat.data, v2, nat.zero])?;
        let decision = self.nat_call("Nat.decEq", &[], &[v2, nat.zero])?;
        let nonzero = self.nat_call("Not", &[], &[test])?;
        let base = self.nat_body(&tail.base, v3, v1)?;
        let next = self.nat_body(&tail.next, v3, v1)?;
        let positive = self.nat_call("Nat.pos_of_ne_zero", &[], &[v3, v0])?;
        let (measure, proof) = if let Some(dividend) = &tail.dividend {
            let a = self.nat_body(dividend, v3, v1)?;
            let remainder = self.nat_call("Nat.mod", &[], &[a, v3])?;
            let bound = self.nat_call("Nat.mod_lt", &[], &[a, v3, positive])?;
            (remainder, bound)
        } else {
            (nat.zero, positive)
        };
        let recur = self.apply(v2, &[measure, proof, next]);
        let yes = lambda(self, h, test, base);
        let no = lambda(self, h, nonzero, recur);
        let body = self.nat_call("dite", &[one], &[nat.data, test, decision, yes, no])?;
        let step = lambda(self, x, nat.data, body);
        let step = lambda(self, rec, rec_type, step);
        let step = lambda(self, n, nat.data, step);
        let (measure, other) = if tail.measure_first {
            (v1, v0)
        } else {
            (v0, v1)
        };
        let fix = self.nat_call(
            "WellFounded.Nat.fix",
            &[one, one],
            &[nat.data, motive, identity, step, measure, other],
        )?;
        self.declare_binary(name, &tail.parameters, fix, nat)?;
        self.tail_equation(name, tail, nat, [motive, identity, step])
    }

    fn declare_binary(
        &mut self,
        name: NameId,
        parameters: &[String; 2],
        body: ExprId,
        nat: UnaryIds,
    ) -> Result<()> {
        let [a, b] = parameters.each_ref().map(|s| self.name(NameId(0), s));
        let body = self.binder(b, nat.data, body, BinderInfo::Default, true);
        let value = self.binder(a, nat.data, body, BinderInfo::Default, true);
        let codomain = self.pi(b, nat.data, nat.data);
        let ty = self.pi(a, nat.data, codomain);
        self.declare(
            name,
            vec![],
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
