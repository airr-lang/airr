//! Associativity, commutativity and identities are fields of an instance.
//! Use the homogeneous operation projected from that same instance.
use super::*;

#[derive(Clone, Copy)]
enum Law {
    Assoc,
    Comm,
    Left,
    Right,
}

struct Algebra {
    class: &'static str,
    operation: &'static str,
    parents: &'static [(&'static str, &'static str)],
    laws: &'static [(&'static str, Law)],
}

impl Algebra {
    fn new(name: &str) -> Option<Self> {
        use Law::*;
        let (class, operation, parents, laws): (_, _, &[_], &[_]) = match name {
            "Semigroup" => (
                "Semigroup",
                "Mul.mul",
                &[("toMul", "Mul")],
                &[("mul_assoc", Assoc)],
            ),
            "AddSemigroup" => (
                "AddSemigroup",
                "Add.add",
                &[("toAdd", "Add")],
                &[("add_assoc", Assoc)],
            ),
            "CommMagma" => (
                "CommMagma",
                "Mul.mul",
                &[("toMul", "Mul")],
                &[("mul_comm", Comm)],
            ),
            "AddCommMagma" => (
                "AddCommMagma",
                "Add.add",
                &[("toAdd", "Add")],
                &[("add_comm", Comm)],
            ),
            "CommSemigroup" => (
                "CommSemigroup",
                "Mul.mul",
                &[("toSemigroup", "Semigroup")],
                &[("mul_comm", Comm)],
            ),
            "AddCommSemigroup" => (
                "AddCommSemigroup",
                "Add.add",
                &[("toAddSemigroup", "AddSemigroup")],
                &[("add_comm", Comm)],
            ),
            "MulOneClass" => (
                "MulOneClass",
                "Mul.mul",
                &[("toOne", "One"), ("toMul", "Mul")],
                &[("one_mul", Left), ("mul_one", Right)],
            ),
            "AddZeroClass" => (
                "AddZeroClass",
                "Add.add",
                &[("toZero", "Zero"), ("toAdd", "Add")],
                &[("zero_add", Left), ("add_zero", Right)],
            ),
            _ => return None,
        };
        Some(Self {
            class,
            operation,
            parents,
            laws,
        })
    }

    // In a constructor or recursor minor the earlier fields are locals.
    // In the result of a projection they must be obtained through self.
    fn law(&self, b: &mut Builder, level: LevelId, i: usize, extra: Option<usize>) -> ExprId {
        let kind = self.laws[i].1;
        let preceding = self.parents.len() + i;
        let carrier = extra.map_or(1, |n| n + preceding);
        let n = match kind {
            Law::Assoc => 3,
            Law::Comm => 2,
            _ => 1,
        };
        let args = ["a", "b", "c"]
            .into_iter()
            .take(n)
            .enumerate()
            .map(|(j, name)| (name, b.var(carrier + j), Default))
            .collect::<Vec<_>>();
        let ty = b.var(carrier + n);
        let parent = |b: &mut Builder, j: usize| {
            if extra.is_some() {
                b.var(n + preceding - 1 - j)
            } else {
                let inst = b.var(n);
                let path = format!("{}.{}", self.class, self.parents[j].0);
                b.call(&path, &[level], &[ty, inst])
            }
        };
        let j = self.parents.len() - 1;
        let mut op = parent(b, j);
        // The commutative semigroup stores a semigroup and one additional
        // law. Both laws use the semigroup's operation.
        if let Some(path) = match self.parents[j].1 {
            "Semigroup" => Some("Semigroup.toMul"),
            "AddSemigroup" => Some("AddSemigroup.toAdd"),
            _ => None,
        } {
            op = b.call(path, &[level], &[ty, op]);
        }
        let combine = |b: &mut Builder, x, y| b.call(self.operation, &[level], &[ty, op, x, y]);
        let x = b.var(n - 1);
        let (lhs, rhs) = match kind {
            Law::Assoc => {
                let y = b.var(1);
                let z = b.var(0);
                let xy = combine(b, x, y);
                let yz = combine(b, y, z);
                (combine(b, xy, z), combine(b, x, yz))
            }
            Law::Comm => {
                let y = b.var(0);
                (combine(b, x, y), combine(b, y, x))
            }
            Law::Left | Law::Right => {
                let unit = parent(b, 0);
                let path = if self.operation == "Mul.mul" {
                    "One.one"
                } else {
                    "Zero.zero"
                };
                let e = b.call(path, &[level], &[ty, unit]);
                let lhs = if matches!(kind, Law::Left) {
                    combine(b, e, x)
                } else {
                    combine(b, x, e)
                };
                (lhs, x)
            }
        };
        let sort = b.level(Level::Succ(level));
        let eq = b.call("Eq", &[sort], &[ty, lhs, rhs]);
        b.telescope(&args, eq, false)
    }
}

impl Builder {
    // Follow the same parent fields as the law declarations. A second
    // witness for one operation requires an explicit projection.
    pub(in crate::inductive) fn bind_algebra_operators(
        &mut self,
        class: &str,
        carrier: usize,
        instance: Vec<ProofPath>,
    ) -> Result<()> {
        let project = |field: &str, arity| {
            let mut terms = vec![ProofPath {
                text: format!("{class}::{field}"),
                arity,
                token: instance[0].token,
            }];
            terms.extend_from_slice(&instance);
            terms
        };
        let (symbol, field, arity) = match class {
            "AddCommMonoid" | "AddCommGroup" | "SubtractionCommMonoid" => {
                let parent = match class {
                    "AddCommMonoid" => "AddMonoid",
                    "AddCommGroup" => "AddGroup",
                    _ => "SubtractionMonoid",
                };
                return self.bind_algebra_operators(
                    parent,
                    carrier,
                    project(&format!("to{parent}"), 1),
                );
            }
            "CommMonoid" => {
                return self.bind_algebra_operators("Monoid", carrier, project("toMonoid", 1));
            }
            "DivisionCommMonoid" => {
                return self.bind_algebra_operators(
                    "DivisionMonoid",
                    carrier,
                    project("toDivisionMonoid", 1),
                );
            }
            "CommGroup" => {
                return self.bind_algebra_operators("Group", carrier, project("toGroup", 1));
            }
            "Group" | "DivisionMonoid" | "DivInvOneMonoid" => {
                return self.bind_algebra_operators(
                    "DivInvMonoid",
                    carrier,
                    project("toDivInvMonoid", 1),
                );
            }
            "DivInvMonoid" => {
                self.bind_algebra_operators("Monoid", carrier, project("toMonoid", 1))?;
                self.bind_algebra_operators("Inv", carrier, project("toInv", 1))?;
                return self.bind_algebra_operators("Div", carrier, project("toDiv", 1));
            }
            "InvolutiveInv" | "InvOneClass" => {
                if class == "InvOneClass" {
                    self.bind_algebra_operators("One", carrier, project("toOne", 1))?;
                }
                return self.bind_algebra_operators("Inv", carrier, project("toInv", 1));
            }
            "Inv" => ("inv", "inv", 2),
            "Div" => ("/", "div", 3),
            "AddGroup" | "SubtractionMonoid" | "SubNegZeroMonoid" => {
                return self.bind_algebra_operators(
                    "SubNegMonoid",
                    carrier,
                    project("toSubNegMonoid", 1),
                );
            }
            "SubNegMonoid" => {
                self.bind_algebra_operators("AddMonoid", carrier, project("toAddMonoid", 1))?;
                self.bind_algebra_operators("Neg", carrier, project("toNeg", 1))?;
                return self.bind_algebra_operators("Sub", carrier, project("toSub", 1));
            }
            "AddMonoid" => {
                self.bind_algebra_operators("Zero", carrier, project("toZero", 1))?;
                return self.bind_algebra_operators("Add", carrier, project("toAdd", 1));
            }
            "InvolutiveNeg" | "NegZeroClass" => {
                if class == "NegZeroClass" {
                    self.bind_algebra_operators("Zero", carrier, project("toZero", 1))?;
                }
                return self.bind_algebra_operators("Neg", carrier, project("toNeg", 1));
            }
            "Neg" => ("#neg", "neg", 2),
            "Sub" => ("-", "sub", 3),
            "NSMul" | "ZSMul" | "ZPow" => return Ok(()),
            "Monoid" => {
                self.bind_algebra_operators("Mul", carrier, project("toMul", 1))?;
                self.bind_algebra_operators("One", carrier, project("toOne", 1))?;
                return self.bind_algebra_operators("NPow", carrier, project("toNPow", 1));
            }
            "NPow" => ("#pow", "npow", 3),
            "MulAction" => {
                return self.bind_algebra_operators(
                    "SemigroupAction",
                    carrier,
                    project("toSemigroupAction", 1),
                );
            }
            "SemigroupAction" => {
                return self.bind_algebra_operators("SMul", carrier, project("toSMul", 1));
            }
            "SMul" => ("#smul", "smul", 3),
            "Mul" => ("*", "mul", 3),
            "Add" => ("+", "add", 3),
            "One" => ("1", "one", 1),
            "Zero" => ("0", "zero", 1),
            _ => {
                let spec = Algebra::new(class).context("unsupported algebra instance")?;
                for &(field, parent) in spec.parents {
                    self.bind_algebra_operators(parent, carrier, project(field, 1))?;
                }
                return Ok(());
            }
        };
        self.native_operators
            .entry(symbol)
            .or_default()
            .entry(carrier)
            .and_modify(|prefix| *prefix = None)
            .or_insert_with(|| Some(project(field, arity)));
        Ok(())
    }

    pub(in crate::inductive) fn algebra_family(&mut self, class: &str) -> Result<()> {
        let name = self.path(class)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        if matches!(
            class,
            "Monoid"
                | "NPow"
                | "NSMul"
                | "ZSMul"
                | "ZPow"
                | "DivInvMonoid"
                | "DivInvOneMonoid"
                | "InvolutiveInv"
                | "InvOneClass"
                | "DivisionMonoid"
                | "CommMonoid"
                | "DivisionCommMonoid"
                | "Group"
                | "CommGroup"
                | "AddMonoid"
                | "SubNegMonoid"
                | "NegZeroClass"
                | "SubNegZeroMonoid"
                | "AddGroup"
                | "AddCommMonoid"
                | "AddCommGroup"
                | "SubtractionCommMonoid"
                | "SubtractionMonoid"
                | "InvolutiveNeg"
        ) {
            return self.monoid_family(class);
        }
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let params = [("α", ty, Default)];
        // Bare proofs need only a single field, without loading the
        // arithmetic library. Reuse its Add/Mul declarations when present.
        if let Some((field, arity)) = match class {
            "Div" => Some(("div", 2)),
            "Inv" => Some(("inv", 1)),
            "Sub" => Some(("sub", 2)),
            "Neg" => Some(("neg", 1)),
            "Mul" => Some(("mul", 2)),
            "Add" => Some(("add", 2)),
            "One" => Some(("one", 0)),
            "Zero" => Some(("zero", 0)),
            _ => None,
        } {
            let domain = |b: &mut Self, offset| {
                let mut out = b.var(offset + arity);
                for i in (0..arity).rev() {
                    let a = b.var(offset + i);
                    out = b.arrow_type(a, out);
                }
                out
            };
            self.family(class, &[u], &params, ty, Some("u_1"), ["mk"], |b, _, n| {
                vec![(field, domain(b, n), Default)]
            })?;
            let result = domain(self, 1);
            return self.projection(class, field, &[u], &params, result, 0, InstImplicit);
        }
        let spec = Algebra::new(class).context("unsupported algebra instance")?;
        for &(_, parent) in spec.parents {
            self.algebra_family(parent)?;
        }
        self.family(
            class,
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                let mut fields = Vec::new();
                for &(field, parent) in spec.parents {
                    let a = b.var(extra + fields.len());
                    fields.push((field, b.call(parent, &[level], &[a]), InstImplicit));
                }
                for (i, &(field, _)) in spec.laws.iter().enumerate() {
                    fields.push((field, spec.law(b, level, i, Some(extra)), Default));
                }
                fields
            },
        )?;
        let a = self.var(1);
        for (i, &(field, parent)) in spec.parents.iter().enumerate() {
            let result = self.call(parent, &[level], &[a]);
            self.projection(class, field, &[u], &params, result, i as u64, InstImplicit)?;
        }
        for (i, &(field, _)) in spec.laws.iter().enumerate() {
            let result = spec.law(self, level, i, None);
            self.projection(
                class,
                field,
                &[u],
                &params,
                result,
                (spec.parents.len() + i) as u64,
                InstImplicit,
            )?;
        }
        // Both parents must share the operation stored in the semigroup.
        if matches!(class, "CommSemigroup" | "AddCommSemigroup") {
            let (magma, op_field) = if class == "CommSemigroup" {
                ("CommMagma", "toMul")
            } else {
                ("AddCommMagma", "toAdd")
            };
            self.algebra_family(magma)?;
            let inst = self.var(0);
            let major = self.call(class, &[level], &[inst]);
            let (field, semigroup) = spec.parents[0];
            let group = self.call(&format!("{class}.{field}"), &[level], &[a, inst]);
            let op = self.call(&format!("{semigroup}.{op_field}"), &[level], &[a, group]);
            let comm = self.call(&format!("{class}.{}", spec.laws[0].0), &[level], &[a, inst]);
            let result = self.call(magma, &[level], &[a]);
            let value = self.call(&format!("{magma}.mk"), &[level], &[a, op, comm]);
            self.define(
                &format!("{class}.to{magma}"),
                &[u],
                &[("G", ty, Implicit), ("self", major, InstImplicit)],
                result,
                value,
                Hints::Abbrev,
            )?;
        }
        Ok(())
    }
}
