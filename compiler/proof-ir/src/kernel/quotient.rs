//! Lean's four quotient primitives. In particular Quot.sound is an axiom,
//! not a primitive, and goes through the usual declaration policy.
use super::{
    shape::{Shape, bind},
    *,
};
use crate::QuotKind;
use Shape::*;

fn primitive(env: &Pending, name: &str, kind: QuotKind) -> Result<NameId> {
    let d = env
        .find(name)
        .with_context(|| format!("missing quotient primitive {name}"))?;
    ensure!(
        matches!(&d.kind, Kind::Quotient(k) if k == &kind),
        "invalid quotient primitive {name}"
    );
    Ok(d.name)
}

impl Session<'_, '_> {
    pub(super) fn quotient(
        &mut self,
        d: &Declaration,
        args: &[i64],
        kind: &QuotKind,
    ) -> Result<i64> {
        let env = self.env;
        let family = primitive(env, "Quot", QuotKind::Type)?;
        let (&u, rest) = d
            .level_params
            .split_first()
            .context("missing quotient universe")?;
        let mut params = vec![Sort(u), bind(&[Var(0), Var(1)], Prop, Pi)];
        let q = Const(family, u);
        let (name, result) = match kind {
            QuotKind::Type => ("Quot", Sort(u)),
            QuotKind::Ctor => {
                params.push(Var(1));
                ("Quot.mk", q.apply([Var(2), Var(1)]))
            }
            QuotKind::Lift => {
                let [v] = rest else {
                    bail!("invalid quotient lift universes")
                };
                ensure!(u != *v, "duplicate quotient universe");
                let eq = env.find("Eq").context("missing quotient equality")?.name;
                let (group, schema) = env.checked_group(eq)?;
                ensure!(
                    matches!(schema, Schema::Equality) && group.types == [eq],
                    "invalid quotient equality"
                );
                // f : A → B, h : ∀ a b, r a b → f a = f b
                let respects = bind(
                    &[Var(3), Var(4), Var(4).apply([Var(1), Var(0)])],
                    Const(eq, *v).apply([Var(4), Var(3).apply([Var(2)]), Var(3).apply([Var(1)])]),
                    Pi,
                );
                params.extend([
                    Sort(*v),
                    bind(&[Var(2)], Var(1), Pi),
                    respects,
                    q.apply([Var(4), Var(3)]),
                ]);
                ("Quot.lift", Var(3))
            }
            QuotKind::Ind => {
                let mk = primitive(env, "Quot.mk", QuotKind::Ctor)?;
                params.extend([
                    bind(&[q.clone().apply([Var(1), Var(0)])], Prop, Pi),
                    bind(
                        &[Var(2)],
                        Var(1).apply([Const(mk, u).apply([Var(3), Var(2), Var(0)])]),
                        Pi,
                    ),
                    q.apply([Var(3), Var(2)]),
                ]);
                ("Quot.ind", Var(2).apply([Var(0)]))
            }
        };
        ensure!(
            env.find(name).is_some_and(|p| p.name == d.name)
                && (matches!(kind, QuotKind::Lift) || rest.is_empty())
                && bind(&params, result, Pi).matches(env, d.ty),
            "invalid quotient primitive {name}"
        );
        let ty = self.lower(env, d, args, d.ty)?;
        if matches!(kind, QuotKind::Type | QuotKind::Ctor) {
            return self.add(cpu::global(ty, -1));
        }

        // Reuse ordinary iota reduction. The last binder of the rule is
        // the representative a : A, replacing the major premise q : Quot r.
        let mk = primitive(env, "Quot.mk", QuotKind::Ctor)?;
        let ctor = self.constant(mk, vec![args[0]])?;
        let prefix = params.len() - 1;
        let mut domains = vec![];
        let mut cursor = d.ty;
        for i in 0..=prefix {
            let Expr::Forall(b) = env.expr(cursor) else {
                bail!("missing quotient binder")
            };
            let label = self.labels.len() as i64;
            self.labels.push(env.display_name(b.name));
            let domain = if i == prefix {
                self.add(cpu::bound(prefix as i64 - 1))?
            } else {
                self.lower(env, d, args, b.domain)?
            };
            domains.push((domain, label));
            cursor = b.body;
        }
        let f = self.add(cpu::bound(if matches!(kind, QuotKind::Lift) {
            2
        } else {
            1
        }))?;
        let a = self.add(cpu::bound(0))?;
        let mut rhs = self.add(cpu::app(f, a))?;
        for (dom, label) in domains.into_iter().rev() {
            rhs = self.add(cpu::binder(true, dom, rhs, label))?;
        }
        let info = self.add(cpu::rec_info(prefix as i64, 0, 2))?;
        let rule = self.add(cpu::rec_rule(ctor, rhs, -1))?;
        self.add(cpu::recursor(ty, info, rule))
    }
}
