//! A minor premise binds the motive before the fields. The computation
//! rule additionally binds the minor. Compare copies of a constructor
//! domain under these binders, leaving previous fields and locals alone.
use super::*;

#[derive(Clone)]
pub(in crate::kernel) struct Field {
    pub(super) domain: ExprId,
    pub(super) previous: u64,
    pub(super) locals: u64,
    pub(super) lift: u64,
    pub(super) extra: u64,
    pub(super) rename: Vec<(NameId, NameId)>,
    pub(super) erase_marker: bool,
}

impl Field {
    pub(in crate::kernel) fn matches(&self, env: &Pending, actual: ExprId) -> bool {
        // Lean removes autoParam from the recursor. Only a transparent
        // first projection can justify this. The original, full application
        // (including the second argument) is type checked by the session.
        let mut template = self.domain;
        if self.erase_marker
            && let Expr::App(f, _) = *env.expr(template)
            && let Expr::App(head, ty) = *env.expr(f)
            && let Expr::Const(marker, _) = env.expr(head)
            && let Some(d) = env.declaration(*marker)
            && let Kind::Definition {
                value,
                safety: Safety::Safe,
                ..
            } = d.kind
            && let Expr::Lam(a) = env.expr(value)
            && let Expr::Lam(b) = env.expr(a.body)
            && matches!(env.expr(b.body), Expr::BVar(1))
        {
            template = ty;
        } else if self.erase_marker
            && let Expr::App(head, ty) = *env.expr(template)
            && let Expr::Const(marker, _) = env.expr(head)
            && let Some(d) = env.declaration(*marker)
            && let Kind::Definition {
                value,
                safety: Safety::Safe,
                ..
            } = d.kind
            && let Expr::Lam(a) = env.expr(value)
            && matches!(env.expr(a.body), Expr::BVar(0))
        {
            // outParam marks a parameter in any position.
            template = ty;
        }
        // An ordinary identity definition can have exactly the shape of
        // outParam and still appear verbatim in the recursor.
        self.compare(env, self.domain, env, actual, |a, b| a == b)
            || (template != self.domain && self.compare(env, template, env, actual, |a, b| a == b))
    }

    fn compare(
        &self,
        env: &Pending,
        template: ExprId,
        target: &Pending,
        actual: ExprId,
        same: impl Fn(NameId, NameId) -> bool,
    ) -> bool {
        let mut seen = HashSet::new();
        let mut todo = vec![(template, actual, self.previous + self.locals)];
        let mut levels = vec![];
        while let Some((x, y, cutoff)) = todo.pop() {
            if !seen.insert((x, y, cutoff)) {
                continue;
            }
            if seen.len() + levels.len() > TERM_LIMIT {
                return false;
            }
            match (env.expr(x), target.expr(y)) {
                (Expr::BVar(i), Expr::BVar(j)) => {
                    // Locals inside the domain do not move. Previous fields
                    // move past new hypotheses. Parameters also move past
                    // the motive and preceding minors.
                    let shift = if *i >= cutoff {
                        self.extra + self.lift
                    } else if *i >= cutoff - self.previous {
                        self.lift
                    } else {
                        0
                    };
                    if i.checked_add(shift) != Some(*j) {
                        return false;
                    }
                }
                (Expr::Sort(a), Expr::Sort(b)) => levels.push((*a, *b)),
                (Expr::Const(a, us), Expr::Const(b, vs))
                    if same(*a, *b) && us.len() == vs.len() =>
                {
                    if us.len() > TERM_LIMIT - levels.len() {
                        return false;
                    }
                    levels.extend(us.iter().copied().zip(vs.iter().copied()));
                }
                (Expr::App(f, a), Expr::App(g, b)) => {
                    todo.extend([(*f, *g, cutoff), (*a, *b, cutoff)])
                }
                (Expr::Forall(a), Expr::Forall(b)) | (Expr::Lam(a), Expr::Lam(b)) => {
                    todo.extend([(a.domain, b.domain, cutoff), (a.body, b.body, cutoff + 1)]);
                }
                (
                    Expr::Let {
                        ty: a,
                        value: x,
                        body: f,
                        ..
                    },
                    Expr::Let {
                        ty: b,
                        value: y,
                        body: g,
                        ..
                    },
                ) => {
                    todo.extend([(*a, *b, cutoff), (*x, *y, cutoff), (*f, *g, cutoff + 1)]);
                }
                (
                    Expr::Proj {
                        type_name: a,
                        index: i,
                        value: x,
                    },
                    Expr::Proj {
                        type_name: b,
                        index: j,
                        value: y,
                    },
                ) if same(*a, *b) && i == j => todo.push((*x, *y, cutoff)),
                (Expr::Nat(a), Expr::Nat(b)) if a == b => (),
                (Expr::Str(a), Expr::Str(b)) if a == b => (),
                _ => return false,
            }
        }
        Self::levels_match(env, target, levels, &self.rename, seen.len())
    }

    pub(in crate::kernel) fn levels_match(
        env: &Pending,
        target: &Pending,
        mut levels: Vec<(LevelId, LevelId)>,
        rename: &[(NameId, NameId)],
        visited: usize,
    ) -> bool {
        let mut compared = HashSet::new();
        while let Some((x, y)) = levels.pop() {
            if !compared.insert((x, y)) {
                continue;
            }
            if visited + compared.len() > TERM_LIMIT {
                return false;
            }
            match (env.level(x), target.level(y)) {
                (Level::Zero, Level::Zero) => (),
                (Level::Param(a), Level::Param(b)) if rename.contains(&(*a, *b)) => (),
                (Level::Succ(a), Level::Succ(b)) => levels.push((*a, *b)),
                (Level::Max(a, b), Level::Max(c, d)) | (Level::IMax(a, b), Level::IMax(c, d)) => {
                    levels.extend([(*a, *c), (*b, *d)]);
                }
                _ => return false,
            }
        }
        true
    }

    pub(in crate::kernel) fn exact(
        env: &Pending,
        expected: &Declaration,
        target: &Pending,
        actual: &Declaration,
        map: &HashMap<NameId, NameId>,
    ) -> bool {
        let template = Self {
            domain: expected.ty,
            previous: 0,
            locals: 0,
            lift: 0,
            extra: 0,
            erase_marker: false,
            rename: expected
                .level_params
                .iter()
                .copied()
                .zip(actual.level_params.iter().copied())
                .collect(),
        };
        expected.level_params.len() == actual.level_params.len()
            && expected.roots().count() == actual.roots().count()
            && expected
                .roots()
                .zip(actual.roots())
                .all(|(a, b)| template.compare(env, a, target, b, |x, y| map.get(&x) == Some(&y)))
    }
}
