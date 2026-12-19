use super::*;

/// Per-request limits are independent of permission to use axioms. Standalone
/// callers that supply only a policy retain the original per-root checker.
#[derive(Clone)]
pub struct ProofOptions {
    pub policy: Authority,
    pub budget: Option<LibraryBudget>,
}

impl<T: Into<Authority>> From<T> for ProofOptions {
    fn from(policy: T) -> Self {
        Self {
            policy: policy.into(),
            budget: None,
        }
    }
}

pub(crate) enum Request<'a> {
    Single(Checker<'a>),
    Shared(Box<Library<'a>>),
}

impl ProofOptions {
    pub(crate) fn checker<'a>(&self, env: &'a Pending) -> Request<'a> {
        match self.budget {
            Some(b) => Request::Shared(Box::new(env.library_with_policy(b, self.policy.clone()))),
            None => Request::Single(env.checker_with_policy(self.policy.clone())),
        }
    }

    // Schedule just the constants mentioned in the statement or candidate.
    // This keeps deep chains off the native call stack, while the subsequent
    // lowering charges their full depth, including the root being checked.
    pub(super) fn goal_session<'a>(
        &self,
        env: &'a Pending,
        target: NameId,
        expressions: &[(&Pending, ExprId)],
    ) -> Result<Session<'a, 'a>> {
        let Some(budget) = self.budget else {
            let mut session = Session::new(env);
            session.authorize(self.policy.clone());
            return Ok(session);
        };
        budget.validate()?;
        let mut library = env.library_with_policy(budget, self.policy.clone());
        library.session.reserved = Some(target);
        let mut seen = HashSet::new();
        for &(src, root) in expressions {
            for (_, expr) in src.walk(root) {
                if let Some(name) = expr.constant() {
                    let name = env
                        .resolve(src, name)
                        .with_context(|| src.display_name(name))?;
                    if seen.insert(name) {
                        library.check(name).map_err(|why| {
                            let err = env.refusal(
                                library.last_path(),
                                library.last_cached_tail().len(),
                                library.last_limit(),
                                why,
                            );
                            AxiomReport::via(&env.display_name(target), err)
                        })?;
                    }
                }
            }
        }
        Ok(library.into_goal_session())
    }
}

impl<'a> Request<'a> {
    pub(crate) fn check_named(&mut self, name: &str, theorem: bool) -> Result<Checked<'a>> {
        match self {
            Self::Single(c) => c.check_named(name, theorem),
            Self::Shared(c) => c.check_named(name, theorem),
        }
    }

    pub(crate) fn check_definition(&mut self, name: &str) -> Result<Checked<'a>> {
        match self {
            Self::Single(c) => c.check_definition(name),
            Self::Shared(c) => {
                let d = c
                    .session
                    .env
                    .find(name)
                    .with_context(|| format!("unknown definition {name}"))?;
                ensure!(
                    matches!(d.kind, Kind::Definition { .. }),
                    "{name} is not a definition"
                );
                c.check_named(name, false)
            }
        }
    }
}
