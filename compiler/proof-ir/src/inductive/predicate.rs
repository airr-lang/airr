//! Single-index predicates P : Nat → Prop. A literal right summand is
//! definitionally a chain of successors, including under a binder.
use super::*;
use BinderInfo::{Default, Implicit};

#[derive(Clone, Copy)]
pub enum PredicateConstructor<'a> {
    Base(&'a str, usize),
    Step {
        name: &'a str,
        parameter: &'a str,
        hypothesis: &'a str,
        offset: usize,
    },
}

impl<'a> PredicateConstructor<'a> {
    pub fn name(self) -> &'a str {
        match self {
            Self::Base(name, _) | Self::Step { name, .. } => name,
        }
    }
}

pub struct NatPredicate<'a> {
    pub index: &'a str,
    pub constructors: [PredicateConstructor<'a>; 2],
}

struct Symbols {
    nat: UnaryIds,
    predicate: ExprId,
    base: ExprId,
    step: ExprId,
}

impl NatPredicate<'_> {
    /// The parity decision is justified for exactly the zero / plus two
    /// rule, independently of constructor names and declaration order.
    pub fn is_parity(&self) -> bool {
        use PredicateConstructor::*;
        matches!(
            self.constructors,
            [Base(_, 0), Step { offset: 2, .. }] | [Step { offset: 2, .. }, Base(_, 0)]
        )
    }

    pub fn emit(&self, path: &str) -> Result<String> {
        let mut b = Builder::new();
        self.build(&mut b, path)?;
        b.finish(path, None)
    }

    pub fn check(&self, path: &str) -> Result<()> {
        let mut b = Builder::new();
        self.build(&mut b, path)?;
        b.pending().check_inductive(path)?;
        Ok(())
    }

    /// The caller resolves the constructors. Keep every supplied index,
    /// outermost first, so that the kernel checks each application.
    pub fn prove(
        &self,
        path: &str,
        name: &str,
        target: usize,
        steps: &[usize],
    ) -> Result<Solution> {
        let mut b = Builder::new();
        let Symbols {
            nat,
            predicate,
            base,
            step,
        } = self.build(&mut b, path)?;
        let numeral =
            |b: &mut Builder, n| b.chain(UnaryTerm::Closed(n), nat.zero, nat.succ, nat.zero);
        let index = numeral(&mut b, target)?;
        let ty = b.apply(predicate, &[index]);
        let mut proof = base;
        for &k in steps.iter().rev() {
            let arg = numeral(&mut b, k)?;
            proof = b.apply(step, &[arg, proof]);
        }
        let (goal, term) = b.open_theorem(name, vec![], ty, Some(proof))?;
        goal.solve(&term.expect("explicit constructor proof"))
    }

    fn build(&self, b: &mut Builder, path: &str) -> Result<Symbols> {
        use PredicateConstructor::*;
        let (base, start, parameter, hypothesis, offset) = match self.constructors {
            [
                Base(_, start),
                Step {
                    parameter,
                    hypothesis,
                    offset,
                    ..
                },
            ] => (0, start, parameter, hypothesis, offset),
            [
                Step {
                    parameter,
                    hypothesis,
                    offset,
                    ..
                },
                Base(_, start),
            ] => (1, start, parameter, hypothesis, offset),
            _ => anyhow::bail!("expected one base and one recursive proof constructor"),
        };
        let step = 1 - base;
        let nat = unary(b, "Nat", NAT_CONSTRUCTORS, [])?;
        let root = NameId(0);
        let family = b.path(path)?;
        let labels = self.constructors.map(PredicateConstructor::name);
        let ctors = b.constructors(family, labels)?;
        let minors = labels.map(|s| b.name(root, s));
        let rec = b.name(family, "rec");
        let [n, k, h, motive, ih, t] =
            [self.index, parameter, hypothesis, "motive", "ih", "t"].map(|s| b.name(root, s));
        let prop = b.node(Expr::Sort(LevelId(0)));
        let ty = b.pi(n, nat.data, prop);
        let predicate = b.node(Expr::Const(family, Box::new([])));
        let intro = ctors.map(|c| b.node(Expr::Const(c, Box::new([]))));
        let v = [0, 1, 2, 3, 4].map(|i| b.node(Expr::BVar(i)));
        let initial = b.chain(UnaryTerm::Closed(start), nat.zero, nat.succ, nat.zero)?;
        let advance =
            |b: &mut Builder, var| b.chain(UnaryTerm::Open(offset), nat.zero, nat.succ, var);
        let premise = b.apply(predicate, &[v[0]]);
        let mut ctor_types = [b.apply(predicate, &[initial]); 2];
        let next = advance(b, v[1])?;
        let result = b.apply(predicate, &[next]);
        let result = b.pi(h, premise, result);
        ctor_types[step] = b.pi(k, nat.data, result);

        // motive : (n : Nat) → P n → Prop. The step minor binds k, h,
        // and ih : motive k h before applying motive to the new index.
        let output = b.pi(t, premise, prop);
        let motive_ty = b.pi(n, nat.data, output);
        let mut minor_types = [b.apply(v[base], &[initial, intro[base]]); 2];
        let hypothesis_ty = b.apply(v[step + 2], &[v[1], v[0]]);
        let next = advance(b, v[2])?;
        let proof = b.apply(intro[step], &[v[2], v[1]]);
        let result = b.apply(v[step + 3], &[next, proof]);
        let result = b.pi(ih, hypothesis_ty, result);
        let result = b.pi(h, premise, result);
        minor_types[step] = b.pi(k, nat.data, result);
        let result = b.apply(v[4], &[v[1], v[0]]);
        let major = b.pi(t, premise, result);
        let mut rec_ty = b.binder(n, nat.data, major, Implicit, false);

        // motive, minor0, minor1, k, h ⊢ minorStep k h (rec ... k h)
        let recurse = b.node(Expr::Const(rec, Box::new([])));
        let call = b.apply(recurse, &[v[4], v[3], v[2], v[1], v[0]]);
        let body = b.apply(v[3 - step], &[v[1], v[0], call]);
        let body = b.binder(h, premise, body, Default, true);
        let mut rhs = [v[1 - base]; 2];
        rhs[step] = b.binder(k, nat.data, body, Default, true);
        for (name, domain, info) in [
            (minors[1], minor_types[1], Default),
            (minors[0], minor_types[0], Default),
            (motive, motive_ty, Implicit),
        ] {
            rec_ty = b.binder(name, domain, rec_ty, info, false);
            rhs = rhs.map(|body| b.binder(name, domain, body, Default, true));
        }
        b.group(Signature {
            family,
            rec,
            universes: vec![],
            num_params: 0,
            num_indices: 1,
            is_rec: true,
            k: false,
            ty,
            ctor_types,
            motive_universe: None,
            rec_ty,
            rules: std::array::from_fn::<_, 2, _>(|i| Rule {
                ctor: ctors[i],
                num_fields: if i == step { 2 } else { 0 },
                rhs: rhs[i],
            }),
        })?;
        Ok(Symbols {
            nat,
            predicate,
            base: intro[base],
            step: intro[step],
        })
    }
}
