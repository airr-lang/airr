//! Count by a bijection from the naturals below n. Keep both subsets
//! in the function type so the kernel checks membership at every call.
use super::*;

impl Sets<'_> {
    pub(super) fn natural(&self) -> Ty {
        Ty {
            base: Base::Data(self.nat),
            sets: 0,
        }
    }

    pub(super) fn initial<'t>(&self, n: Term<'t>) -> Result<(Ty, Value<'t>)> {
        ensure!(
            n.ty == self.natural(),
            "expected a natural number as the bound"
        );
        Ok((n.ty.set(), Value::Initial(Rc::new(n))))
    }

    pub(super) fn compare(&mut self, rel: &str, x: &Term, y: &Term, len: usize) -> Result<ExprId> {
        ensure!(
            x.ty == self.natural() && y.ty == x.ty,
            "expected Nat operands"
        );
        let op = self.b.order_relation(self.nat, rel == "<")?;
        let x = self.value(x, len)?;
        let y = self.value(y, len)?;
        Ok(self.b.apply(op, &[x, y]))
    }

    fn subtype(&mut self, set: &Term, len: usize) -> Result<ExprId> {
        let ty = self.domain(set.ty.element()?, len)?;
        let value = self.value(set, len)?;
        let mem = self.b.set_const("Set.Mem")?;
        let pred = self.b.apply(mem, &[ty, value]);
        let op = self.b.exists_const("Subtype")?;
        Ok(self.b.apply(op, &[ty, pred]))
    }

    pub(super) fn equinum(&mut self, source: &Term, target: &Term, len: usize) -> Result<ExprId> {
        let eq = self.b.exists_const("Eq")?;
        let marker = self.b.name(NameId(0), ProofPath::FUNCTION);
        let old = self.bound.len();
        let [f, x, y] = ["f", "x", "y"].map(|s| self.bind_as(s));
        let a = self.subtype(source, len)?;
        let b = self.subtype(target, len + 1)?;
        let function = self.b.pi(marker, a, b);
        let [v0, v1, v2] = [0, 1, 2].map(|i| self.b.node(Expr::BVar(i)));

        // Under f, x, y prove f x = f y → x = y. The premise shifts x and y.
        let fx = self.b.node(Expr::App(v2, v1));
        let fy = self.b.node(Expr::App(v2, v0));
        let b3 = self.subtype(target, len + 3)?;
        let same = self.b.apply(eq, &[b3, fx, fy]);
        let a4 = self.subtype(source, len + 4)?;
        let inputs = self.b.apply(eq, &[a4, v2, v1]);
        let imp = self.b.pi(NameId(0), same, inputs);
        let a2 = self.subtype(source, len + 2)?;
        let a1 = self.subtype(source, len + 1)?;
        let inner = self.b.pi(y, a2, imp);
        let inj = self.b.pi(x, a1, inner);

        // Under f, y, x prove f x = y.
        let hit = self.b.apply(eq, &[b3, fy, v1]);
        let preimage = self.b.quantifier(Quantifier::Exists, x, a2, hit)?;
        let onto = self.b.pi(y, b, preimage);
        let bijective = self.connective("And", inj, onto)?;
        self.bound.truncate(old);
        self.b
            .quantifier(Quantifier::Exists, f, function, bijective)
    }
}

// Specialize the same definition at a known set type when a proof takes
// the whole count predicate as an argument.
pub(in crate::inductive) fn count_predicate(
    b: &mut Builder,
    locals: &IndexMap<String, usize>,
    telescope: &[(NameId, ExprId)],
    nat: ExprId,
    domain: ExprId,
) -> Result<ExprId> {
    let len = locals.len();
    let mut sets = Sets {
        b,
        nat,
        locals,
        telescope,
        scope: &[],
        bound: Vec::new(),
        types: IndexSet::new(),
    };
    let ty = sets.data_type(domain, len, 0)?;
    let target = Term {
        ty,
        value: Value::Local(len),
    };
    let n = Term {
        ty: sets.natural(),
        value: Value::Local(len + 1),
    };
    let (ty, value) = sets.initial(n)?;
    let body = sets.equinum(&Term { ty, value }, &target, len + 2)?;
    let inner = b.binder(NameId(0), nat, body, BinderInfo::Default, true);
    Ok(b.binder(NameId(0), domain, inner, BinderInfo::Default, true))
}
