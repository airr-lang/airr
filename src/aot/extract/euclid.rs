//! Translate a checked Euclidean equation, independently of the name of
//! the function or the encoding of well-founded recursion in its body.
use super::{Expr, ExprId, Pending, Ty, check};
use crate::value::{NatOp, Operator, Value};
use anyhow::{Result, ensure};
use check::{Instruction, Terminator};

#[derive(Clone, Copy)]
pub(super) struct Euclid {
    // Position of the argument tested against zero in f(x,y).
    divisor: usize,
}

// Match an exact constant applied to N arguments. Do not compare printed
// names, which can conflate a dotted string with several name components.
fn app<const N: usize>(env: &Pending, mut id: ExprId, name: &str) -> Option<[ExprId; N]> {
    let mut args = [id; N];
    for slot in args.iter_mut().rev() {
        let Expr::App(f, a) = env.expr(id) else {
            return None;
        };
        *slot = *a;
        id = *f;
    }
    let Expr::Const(c, _) = env.expr(id) else {
        return None;
    };
    (*c == env.find(name)?.name).then_some(args)
}

impl Euclid {
    // Nat.mod_lt fixes the meaning of %, its typeclass instances, Eq,
    // ite, Nat and zero. The Decidable instance is outside that closure.
    // These are transitive content hashes from Lean 4.37.0-rc2 Init.
    // Kernel checks of the equation and decrease theorem are still required.
    pub(super) fn check_primitives(env: &Pending, equivalence: bool) -> Result<()> {
        let graph = env.graph();
        let primitives = [
            (
                "Nat.mod_lt",
                "739290a3bf6d794e47d144414b44a75a5252ae22dbd2d4ca45e862ddd90ff52a",
            ),
            (
                "instDecidableEqNat",
                "8190a882f71d403cef5e86a397344afbb6243f37147954e497ba60ac4dd12bb1",
            ),
        ];
        // The two constructors in examples/proof/Euclid.lean fix the execution
        // relation independently of any candidate equivalence theorem.
        let model = [
            (
                "Euclid.Runs",
                "917cd459e76a40a36639f31e55e46cffddeff96ddbb41d528ae96f3938ecd4b0",
            ),
            (
                "Iff",
                "414f4135af898b242d416c2110b4417ef056da6187e6694f6068c7cd2bb966c6",
            ),
        ];
        for (root, expected) in primitives
            .into_iter()
            .chain(model.into_iter().filter(|_| equivalence))
        {
            ensure!(
                graph.find(root).is_some_and(|node| {
                    node.transitive
                        .iter()
                        .map(|b| format!("{b:02x}"))
                        .collect::<String>()
                        == expected
                }),
                "unexpected Lean primitive dependency closure for {root}"
            );
        }
        Ok(())
    }

    pub(super) fn from_lean(env: &Pending, entry: &str, equation: &str) -> Option<Self> {
        let nat = |id| app::<0>(env, id, "Nat").is_some();
        let var = |id, i| matches!(env.expr(id), Expr::BVar(n) if *n == i);
        let zero = |id| {
            let [ty, n, instance] = app(env, id, "OfNat.ofNat")?;
            let [k] = app(env, instance, "instOfNatNat")?;
            (nat(ty)
                && [n, k]
                    .iter()
                    .all(|&d| matches!(env.expr(d), Expr::Nat(s) if &**s == "0")))
            .then_some(())
        };
        let mut signature = env.find(entry)?.ty;
        let mut statement = env.find(equation)?.ty;
        for _ in 0..2 {
            let (Expr::Forall(f), Expr::Forall(t)) = (env.expr(signature), env.expr(statement))
            else {
                return None;
            };
            if !nat(f.domain) || !nat(t.domain) {
                return None;
            }
            (signature, statement) = (f.body, t.body);
        }
        let [ty, lhs, rhs] = app(env, statement, "Eq")?;
        let [x, y] = app(env, lhs, entry)?;
        let [out, test, dec, base, recurse] = app(env, rhs, "ite")?;
        let [test_ty, m, z] = app(env, test, "Eq")?;
        let [d, dz] = app(env, dec, "instDecidableEqNat")?;
        if ![signature, ty, out, test_ty].into_iter().all(nat) || !var(x, 1) || !var(y, 0) {
            return None;
        }
        zero(z)?;
        zero(dz)?;
        let divisor = if var(m, 1) { 0 } else { 1 };
        let args: [_; 2] = app(env, recurse, entry)?;
        let [a, b, c, instance, n, den] = app(env, args[divisor], "HMod.hMod")?;
        let [t, modulo] = app(env, instance, "instHMod")?;
        app::<0>(env, modulo, "Nat.instMod")?;
        if ![a, b, c, t].into_iter().all(nat)
            || ![m, d, den, args[1 - divisor]]
                .into_iter()
                .all(|v| var(v, (1 - divisor) as u64))
            || ![base, n].into_iter().all(|v| var(v, divisor as u64))
        {
            return None;
        }
        Some(Self { divisor })
    }

    pub(super) fn equivalence(self, env: &Pending, entry: &str, proof: &str) -> Option<()> {
        let mut ty = env.find(proof)?.ty;
        for _ in 0..3 {
            let Expr::Forall(binder) = env.expr(ty) else {
                return None;
            };
            app::<0>(env, binder.domain, "Nat")?;
            ty = binder.body;
        }
        let [runs, eq] = app(env, ty, "Iff")?;
        let [m, n, r] = app(env, runs, "Euclid.Runs")?;
        let [nat, result, call] = app(env, eq, "Eq")?;
        app::<0>(env, nat, "Nat")?;
        let args: [_; 2] = app(env, call, entry)?;
        let var = |id, i| matches!(env.expr(id), Expr::BVar(k) if *k == i);
        (var(m, 2)
            && var(n, 1)
            && var(r, 0)
            && var(result, 0)
            && var(args[self.divisor], 2)
            && var(args[1 - self.divisor], 1))
        .then_some(())
    }

    pub(super) fn source(self, name: &str) -> String {
        let args = ["x", "y"];
        let (m, n) = (args[self.divisor], args[1 - self.divisor]);
        format!(
            "pub fn {name}(x: Nat, y: Nat) -> Nat {{
    m := {m}
    n := {n}
    while (m != 0) {{
        r := n % m
        n = m
        m = r
    }}
    n
}}\n"
        )
    }

    // At the loop head, f applied to the current pair equals the original
    // result. The equation proves both the exit value and preservation
    // by the back edge. Nat.mod_lt gives strict descent when m != 0.
    pub(super) fn matches(self, p: &check::Checked) -> bool {
        let [start, head, body, exit] = &p.blocks[..] else {
            return false;
        };
        let ([x, y], [m, n]) = (&start.arguments[..], &head.arguments[..]) else {
            return false;
        };
        let Some(Terminator::Jump { to: 1, args: init }) = &start.end else {
            return false;
        };
        let Some(Terminator::Branch {
            condition,
            yes: 2,
            no: 3,
        }) = head.end
        else {
            return false;
        };
        let Some(Terminator::Jump { to: 1, args: next }) = &body.end else {
            return false;
        };
        let [r, old_m] = &next[..] else { return false };
        let args = [*x, *y];
        if init != &[args[self.divisor], args[1 - self.divisor]]
            || old_m != m
            || !matches!(exit.end, Some(Terminator::Return))
            || p.outputs != [*n]
            || !body.arguments.is_empty()
            || !exit.arguments.is_empty()
        {
            return false;
        }
        let Instruction::Apply(Operator::Nat(NatOp::Ne), test) = &p.steps[condition].instruction
        else {
            return false;
        };
        let [tested, zero] = &test[..] else {
            return false;
        };
        if tested != m
            || !matches!(&p.steps[*zero].instruction, Instruction::Literal(Value::Nat(v)) if v.as_str() == "0")
            || !matches!(&p.steps[*r].instruction, Instruction::Apply(Operator::Nat(NatOp::Rem), pair) if pair == &[*n,*m])
        {
            return false;
        }
        p.steps
            .iter()
            .enumerate()
            .all(|(i, s)| match &s.instruction {
                Instruction::BlockArgument(slot) => {
                    s.ty == Ty::Nat && p.blocks[s.block].arguments.get(*slot) == Some(&i)
                }
                Instruction::Literal(Value::Null) => true,
                _ => (s.block == 1 && (i == condition || i == *zero)) || (s.block == 2 && i == *r),
            })
    }
}
