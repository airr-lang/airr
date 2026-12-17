//! Capture only exhausted branches. The host can supply terms, never a new
//! environment. The original holes stay open until independent replay succeeds.
use super::*;
use std::sync::Arc;

#[derive(Clone, Copy)]
pub struct LeanAssist<'a> {
    pub declaration: &'a str,
    pub supply: &'a dyn Fn(&[LeanGoal]) -> Result<Arc<Pending>>,
}

#[derive(Clone)]
pub struct LeanGoal {
    pub name: String,
    pub statement: String,
    pub token: Option<usize>,
    pub uses_sets: bool,
}

pub(super) struct Open {
    slot: Id,
    args: Vec<Id>,
    ty: ExprId,
    goal: LeanGoal,
    state: ProofState,
}

impl Attempt<'_> {
    pub(super) fn defer_goal(&mut self, slots: &[Id], script: &mut Script<'_, '_>) -> Result<()> {
        ensure!(script.remaining.len() < 64, "too many Lean goals");
        let state = self.state();
        let &(slot, want) = self.goals.last().context("missing Lean goal")?;
        let mut ty = self
            .emit(want, 0)
            .context("Lean goal has unresolved arguments")?;
        let name = format!("airrGoal{}", script.remaining.len() + 1);
        let mut printer = Printer {
            b: self.b,
            scope: vec![],
            fuel: 4096,
            sets: false,
        };
        let statement = printer.statement(&name, &self.telescope, ty)?;
        let uses_sets = printer.sets;
        for &(key, domain) in self.telescope.iter().rev() {
            ty = self.b.pi(key, domain, ty);
        }
        script.remaining.push(Open {
            slot,
            args: slots.to_vec(),
            ty,
            state,
            goal: LeanGoal {
                name,
                statement,
                uses_sets,
                token: self.step,
            },
        });
        self.goals.pop();
        Ok(())
    }

    pub(super) fn complete_goals(&mut self, script: &Script<'_, '_>) -> Result<()> {
        let assist = script.select.assist.context("missing Lean request")?;
        let goals = script
            .remaining
            .iter()
            .map(|g| g.goal.clone())
            .collect::<Vec<_>>();
        let first = &script.remaining[0];
        self.step = first.goal.token;
        let src = (assist.supply)(&goals).context(first.state.clone())?;
        for open in &script.remaining {
            self.step = open.goal.token;
            self.complete_goal(script, &src, open)
                .with_context(|| open.state.clone())?;
        }
        Ok(())
    }

    fn complete_goal(&mut self, script: &Script<'_, '_>, src: &Pending, open: &Open) -> Result<()> {
        // Reserve the enclosing declaration just as a local strategy does.
        // Only the statement is read, and the synthetic root never escapes.
        let mut snapshot = self.b.clone();
        let root = snapshot.path(script.path)?;
        snapshot.declare(
            root,
            vec![],
            open.ty,
            Kind::Theorem {
                value: open.ty,
                all: vec![root],
            },
        )?;
        let env = snapshot.pending();
        let name = &open.goal.name;
        env.verify_as_with_policy(script.path, src, name, script.select.options.clone())?;
        let value = src
            .theorem(name)?
            .value()
            .context("missing Lean proof body")?;
        let body = self.b.closed_term(&env, src, value)?;
        let head = self.push(Part::Leaf(body))?;
        let term = self.applications(head, &open.args)?;
        self.assign(open.slot, term)
    }
}

struct Printer<'a> {
    b: &'a Builder,
    scope: Vec<String>,
    fuel: usize,
    sets: bool,
}

impl Printer<'_> {
    // Print the original terms, never the truncated editor display. Use
    // explicit Nat operations so replay needs no extra typeclass instances.
    fn statement(
        &mut self,
        name: &str,
        telescope: &[(NameId, ExprId)],
        ty: ExprId,
    ) -> Result<String> {
        let mut text = format!("theorem {name}");
        for &(key, ty) in telescope {
            let binder = identifier(&state::label(&self.b.names, key))?;
            let domain = self.lean_type(ty, 0)?;
            text.push_str(&format!("\n    ({binder} : {domain})"));
            self.scope.push(binder);
        }
        let target = self.lean_type(ty, 0)?;
        Ok(format!("{text} :\n    {target}"))
    }

    fn lean_type(&mut self, mut term: ExprId, depth: usize) -> Result<String> {
        use state::View::*;
        ensure!(depth < 96, "Lean statement is too deep");
        let mut args = vec![];
        let mut head = loop {
            self.fuel = self
                .fuel
                .checked_sub(1)
                .context("Lean statement is too large")?;
            match state::raw(&self.b.names, &self.b.levels, &self.b.exprs, term, |_| None) {
                App(f, x) => {
                    args.push(x);
                    term = f;
                }
                Bound(i) => {
                    break self
                        .scope
                        .iter()
                        .rev()
                        .nth(i)
                        .filter(|s| !s.is_empty())
                        .context("out-of-scope Lean variable")?
                        .clone();
                }
                Atom(n) if matches!(n.as_str(), "Prop" | "Type") => break n,
                Atom(n) if n.bytes().all(|c| c.is_ascii_digit()) => break format!("(nat_lit {n})"),
                Const(n) => {
                    match (n.as_str(), args.len()) {
                        ("Prod", 2) => break "Prod".to_owned(),
                        ("Prod::fst" | "Prod::snd", 3) | ("Prod::mk", 4) => {
                            args.truncate(args.len() - 2);
                            break n.replace("::", ".");
                        }
                        ("Set", 1) => {
                            self.sets = true;
                            break "Set".to_owned();
                        }
                        ("Set::Mem", 3) | ("Set::ofPred", 2) => {
                            self.sets = true;
                            args.pop(); // implicit carrier
                            break n.replace("::", ".");
                        }
                        _ => (),
                    }
                    let op = match (n.as_str(), args.len()) {
                        ("LT::lt", 4) => Some("<"),
                        ("LE::le", 4) => Some("≤"),
                        ("Eq", 3) => Some("="),
                        ("And", 2) => Some("∧"),
                        ("Or", 2) => Some("∨"),
                        ("Iff", 2) => Some("↔"),
                        _ => None,
                    };
                    if let Some(op) = op {
                        let lhs = self.lean_type(args[1], depth + 1)?;
                        let rhs = self.lean_type(args[0], depth + 1)?;
                        let text = format!("{lhs} {op} {rhs}");
                        return Ok(if depth == 0 {
                            text
                        } else {
                            format!("({text})")
                        });
                    }
                    ensure!(
                        matches!(
                            n.as_str(),
                            "Nat" | "Int" | "Int::add" | "Int::mul" | "False" | "Nat::zero" | "Nat::succ" | "Nat::add" | "Nat::mul"
                        ),
                        "unsupported Lean constant {n}"
                    );
                    break n.replace("::", ".");
                }
                Quantified(_, ref n, dom, body) if n == ProofPath::FUNCTION => {
                    let lhs = self.lean_type(dom, depth + 1)?;
                    self.scope.push(String::new());
                    let rhs = self.lean_type(body, depth + 1)?;
                    self.scope.pop();
                    return Ok(format!("({lhs} → {rhs})"));
                }
                Implies(dom, body) => {
                    let lhs = self.lean_type(dom, depth + 1)?;
                    self.scope.push(String::new());
                    let rhs = self.lean_type(body, depth + 1)?;
                    self.scope.pop();
                    return Ok(format!("({lhs} → {rhs})"));
                }
                Quantified(kind, n, dom, body) => {
                    let symbol = if kind == Quantifier::Exists {
                        "∃"
                    } else {
                        "∀"
                    };
                    let mut binder = identifier(&n)?;
                    while self.scope.contains(&binder) {
                        binder = format!("airrBound{}", self.fuel);
                        self.fuel = self.fuel.checked_sub(1).context("Lean binder limit")?;
                    }
                    let domain = self.lean_type(dom, depth + 1)?;
                    self.scope.push(binder.clone());
                    let rhs = self.lean_type(body, depth + 1)?;
                    self.scope.pop();
                    return Ok(format!("({symbol} {binder} : {domain}, {rhs})"));
                }
                Lambda(domain, body) => {
                    let ty = self.lean_type(domain, depth + 1)?;
                    let mut name = format!("airrItem{depth}");
                    while self.scope.contains(&name) {
                        name.push('\'');
                    }
                    self.scope.push(name.clone());
                    let value = self.lean_type(body, depth + 1)?;
                    self.scope.pop();
                    break format!("(fun {name} : {ty} => {value})");
                }
                _ => bail!("unsupported Lean goal"),
            }
        };
        if args.is_empty() {
            return Ok(head);
        }
        for arg in args.into_iter().rev() {
            head.push(' ');
            head.push_str(&self.lean_type(arg, depth + 1)?);
        }
        Ok(format!("({head})"))
    }
}

impl Builder {
    /// Rebase only the body DAG. References must resolve in the AirR snapshot.
    /// Binder labels are cosmetic, and universe parameters are not in scope.
    fn closed_term(&mut self, env: &Pending, src: &Pending, value: ExprId) -> Result<ExprId> {
        let mut nodes = src.walk(value).collect::<Vec<_>>();
        ensure!(
            nodes.len() + self.exprs.len() <= kernel::TERM_LIMIT,
            "proof term limit exceeded"
        );
        nodes.sort_unstable_by_key(|(id, _)| id.0);
        // Children precede parents in the import. Keep only the levels
        // reachable from this proof, even for a multi-theorem export.
        let mut used = vec![false; src.levels.len()];
        for (_, expr) in &nodes {
            match expr {
                Expr::Sort(u) => used[u.0] = true,
                Expr::Const(_, us) => {
                    for u in us.iter() {
                        used[u.0] = true;
                    }
                }
                _ => (),
            }
        }
        for i in (0..used.len()).rev() {
            if used[i] {
                match src.levels[i] {
                    Level::Zero => (),
                    Level::Succ(a) => used[a.0] = true,
                    Level::Max(a, b) | Level::IMax(a, b) => {
                        used[a.0] = true;
                        used[b.0] = true;
                    }
                    Level::Param(_) => bail!("open universe in Lean proof"),
                }
            }
        }
        let mut levels = vec![LevelId(0); used.len()];
        for (i, needed) in used.into_iter().enumerate() {
            if needed {
                let level = match src.levels[i] {
                    Level::Zero => continue,
                    Level::Succ(a) => Level::Succ(levels[a.0]),
                    Level::Max(a, b) => Level::Max(levels[a.0], levels[b.0]),
                    Level::IMax(a, b) => Level::IMax(levels[a.0], levels[b.0]),
                    Level::Param(_) => unreachable!(),
                };
                levels[i] = self.level(level);
            }
        }
        let mut ids = std::collections::HashMap::new();
        for (id, expr) in nodes {
            let child = |i: ExprId| {
                ids.get(&i)
                    .copied()
                    .context("invalid Lean expression order")
            };
            let e = match expr {
                Expr::Const(n, us) => Expr::Const(
                    env.resolve(src, *n)?,
                    us.iter().map(|u| levels[u.0]).collect(),
                ),
                Expr::Sort(u) => Expr::Sort(levels[u.0]),
                Expr::App(f, x) => Expr::App(child(*f)?, child(*x)?),
                Expr::Lam(b) | Expr::Forall(b) => {
                    let b = Binder {
                        name: NameId(0),
                        domain: child(b.domain)?,
                        body: child(b.body)?,
                        info: b.info,
                    };
                    if matches!(expr, Expr::Lam(_)) {
                        Expr::Lam(b)
                    } else {
                        Expr::Forall(b)
                    }
                }
                Expr::Let {
                    ty, value, body, ..
                } => Expr::Let {
                    name: NameId(0),
                    ty: child(*ty)?,
                    value: child(*value)?,
                    body: child(*body)?,
                },
                Expr::Proj {
                    type_name,
                    index,
                    value,
                } => Expr::Proj {
                    type_name: env.resolve(src, *type_name)?,
                    index: *index,
                    value: child(*value)?,
                },
                Expr::BVar(_) | Expr::Nat(_) | Expr::Str(_) => expr.clone(),
            };
            ids.insert(id, self.node(e));
        }
        Ok(ids[&value])
    }
}

fn identifier(text: &str) -> Result<String> {
    ensure!(
        !text.is_empty()
            && text
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\''),
        "unsupported Lean binder"
    );
    // Keep ordinary names convenient to use in tactics. A keyword can
    // still be referenced in Lean as a quoted identifier.
    const KEYWORDS: &[&str] = &[
        "_",
        "by",
        "at",
        "as",
        "do",
        "if",
        "then",
        "else",
        "in",
        "let",
        "fun",
        "have",
        "show",
        "from",
        "match",
        "with",
        "where",
        "return",
        "for",
        "while",
        "try",
        "catch",
        "local",
        "open",
        "import",
        "end",
        "theorem",
        "def",
        "example",
        "namespace",
        "axiom",
        "structure",
        "inductive",
        "class",
        "instance",
        "variable",
        "section",
        "private",
        "protected",
        "mutual",
        "noncomputable",
        "Prop",
        "Type",
        "Sort",
        "abbrev",
        "opaque",
        "syntax",
        "notation",
        "macro",
        "export",
        "deriving",
    ];
    let reserved = KEYWORDS.contains(&text);
    Ok(if reserved {
        format!("«{text}»")
    } else {
        text.to_owned()
    })
}
