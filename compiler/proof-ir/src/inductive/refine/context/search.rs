//! Read-only problems and checked reconstruction. Only the local refiner
//! can map the request's input indices back to well-scoped expressions.
use super::*;
use airr_host_std::proof_search::{Application, Pattern, SparsePolynomials, TypedGoal, TypedInput};

#[derive(Default)]
struct Patterns {
    nodes: usize,
    symbols: Vec<ExprId>,
}

impl Patterns {
    fn build(&mut self, a: &mut Attempt<'_>, term: Id, depth: usize) -> Result<Pattern> {
        a.tick()?;
        ensure!(
            depth < TypedGoal::MAX_DEPTH && self.nodes < TypedGoal::MAX_NODES,
            "expression node {} exceeds depth or node limit",
            self.nodes
        );
        self.nodes += 1;
        let part = a.root(term)?;
        let (kind, left, right): (fn(Box<Pattern>, Box<Pattern>) -> Pattern, _, _) = match a.parts
            [part]
        {
            Part::Local(i) => return Ok(Pattern::Local(i.try_into()?)),
            Part::Bound(i) => return Ok(Pattern::Bound(i.try_into()?)),
            Part::Leaf(id)
                if matches!(
                    a.b.exprs[id.0],
                    Expr::Const(..) | Expr::Sort(_) | Expr::Nat(_)
                ) =>
            {
                // Names alone would conflate distinct universe instances.
                for (i, &prior) in self.symbols.iter().enumerate() {
                    a.tick()?;
                    if a.same_leaf(id, prior) {
                        return Ok(Pattern::Symbol(i as u32));
                    }
                }
                let i = self.symbols.len();
                self.symbols.push(id);
                return Ok(Pattern::Symbol(i as u32));
            }
            Part::App(f, x) => (Pattern::Apply, f, x),
            Part::Quantified(q, _, d, body) if q.is_exists() => (Pattern::Exists, d, body),
            Part::Quantified(_, _, d, body) | Part::Arrow(d, body) => (Pattern::Forall, d, body),
            Part::Lambda(d, body) => (Pattern::Lambda, d, body),
            Part::Hole(_) => bail!(Mismatch(format!(
                "unsolved variable at expression node {}",
                self.nodes - 1
            ))),
            _ => bail!(Mismatch(format!(
                "unsupported expression at node {}",
                self.nodes - 1
            ))),
        };
        let left = self.build(a, left, depth + 1)?;
        let right = self.build(a, right, depth + 1)?;
        Ok(kind(Box::new(left), Box::new(right)))
    }
}

impl Refinement {
    // Drop temporary normalization proofs, inferred types and local allocations
    // even on success. Fuel is deliberately outside the checkpoint.
    fn search_input<T>(
        &mut self,
        build: impl FnOnce(&mut Attempt<'_>, &[Id]) -> Result<T>,
    ) -> Result<Result<T, String>> {
        let checkpoint = self.snapshot()?;
        let result = self.with_attempt(build);
        self.rollback(checkpoint);
        match result {
            Ok(data) => Ok(Ok(data)),
            Err(e) if e.is::<Mismatch>() => Ok(Err(e.to_string())),
            Err(e) => Err(e),
        }
    }

    pub fn nat_sparse_rows(&mut self, rules: &[&str]) -> Result<Result<SparsePolynomials, String>> {
        let hypotheses = self.hypotheses.clone();
        self.search_input(|a, slots| a.sparse_rows(slots, &hypotheses, rules))
    }

    pub fn typed_goal(&mut self, terms: &[Id]) -> Result<Result<TypedGoal, String>> {
        ensure!(
            (1..=TypedGoal::MAX_INPUTS).contains(&terms.len()),
            "invalid expression input count"
        );
        ensure!(
            self.local_count() <= TypedGoal::MAX_LOCALS as usize,
            "too many expression locals"
        );
        for &term in terms {
            self.check(term)?;
        }
        let target = self.target().context("missing proof goal")?;
        self.search_input(|a, slots| {
            let mut patterns = Patterns::default();
            let target = patterns.build(a, target, 0)?;
            let mut inputs = Vec::with_capacity(terms.len());
            for &id in terms {
                let term = patterns.build(a, id, 0)?;
                let ty = a.infer(id, slots, &mut vec![], 0)?;
                let ty = patterns.build(a, ty, 0)?;
                inputs.push(TypedInput { term, ty });
            }
            Ok(TypedGoal {
                locals: slots.len() as u32,
                target,
                inputs,
            })
        })
    }

    /// Check every application with the same constructors as mk_app. An invalid
    /// proof can fail a branch, but must not modify the caller's assignments.
    pub fn check_application(
        &mut self,
        terms: &[Id],
        candidate: &Application,
    ) -> Result<Result<Id, String>> {
        fn build(
            ctx: &mut Refinement,
            terms: &[Id],
            term: &Application,
            depth: usize,
            next: &mut usize,
        ) -> Result<Id> {
            let i = *next;
            ensure!(
                depth < Application::MAX_DEPTH && i < Application::MAX_NODES,
                "application limit exceeded"
            );
            *next += 1;
            match term {
                Application::Input(index) => {
                    let &id = terms
                        .get(*index as usize)
                        .context("unknown expression input")?;
                    ctx.check(id)?;
                    Ok(id)
                }
                Application::Apply(f, x) => {
                    let f = build(ctx, terms, f, depth + 1, next)?;
                    let x = build(ctx, terms, x, depth + 1, next)?;
                    Ok(ctx
                        .mk_app(f, x)?
                        .map_err(|why| Mismatch(format!("application node {i}: {why}")))?)
                }
            }
        }
        let target = self.target().context("missing proof goal")?;
        self.transaction(|ctx| {
            let id = build(ctx, terms, candidate, 0, &mut 0)?;
            let ty = ctx.infer_type(id)?.map_err(Mismatch)?;
            if !ctx.is_def_eq_readonly(ty, target)? {
                bail!(Mismatch(
                    "application result does not prove the current goal".into()
                ));
            }
            Ok(id)
        })
    }
}
