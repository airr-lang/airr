//! First-order theorem lookup. Compare the structure of the original terms,
//! including implicit arguments. Render names and goals only after matching.
use super::*;
use state::View;

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Pattern {
    Param(usize),
    Atom(String),
    Const(String),
    App(Box<Pattern>, Box<Pattern>),
    Arrow(Box<Pattern>, Box<Pattern>),
}

impl Pattern {
    pub(crate) fn read<T: Copy>(root: T, view: impl Fn(T, usize) -> View<T>) -> Option<Self> {
        fn visit<T: Copy>(
            x: T,
            under: usize,
            view: &impl Fn(T, usize) -> View<T>,
            depth: usize,
            fuel: &mut usize,
        ) -> Option<Pattern> {
            if depth >= 32 {
                return None;
            }
            *fuel = fuel.checked_sub(1)?;
            let mut child = |y, n| visit(y, n, view, depth + 1, fuel).map(Box::new);
            Some(match view(x, under) {
                View::App(f, a) => Pattern::App(child(f, under)?, child(a, under)?),
                View::Implies(p, q) => Pattern::Arrow(child(p, under)?, child(q, under + 1)?),
                View::Const(name) if !name.contains('…') => Pattern::Const(name),
                View::Atom(name) if !name.starts_with('?') => Pattern::Atom(name),
                View::Param(i) => Pattern::Param(i),
                _ => return None,
            })
        }
        let mut fuel = 256;
        visit(root, 0, &view, 0, &mut fuel)
    }

    fn show(&self, names: &[String], args: &[Option<Pattern>]) -> String {
        state::show(self, |mut t, _| {
            if let Self::Param(i) = t
                && let Some(Some(arg)) = args.get(*i)
            {
                t = arg;
            }
            match t {
                Self::Param(i) => View::Atom(names[*i].clone()),
                Self::Atom(name) => View::Atom(name.clone()),
                Self::Const(name) => View::Const(name.clone()),
                Self::App(f, x) => View::App(f, x),
                Self::Arrow(p, q) => View::Implies(p, q),
            }
        })
    }

    fn matches(&self, target: &Self, args: &mut [Option<Self>]) -> bool {
        match (self, target) {
            (Self::Param(i), _) => match &args[*i] {
                Some(bound) => bound == target,
                None => {
                    args[*i] = Some(target.clone());
                    true
                }
            },
            (Self::App(f, a), Self::App(g, b)) | (Self::Arrow(f, a), Self::Arrow(g, b)) => {
                f.matches(g, args) && a.matches(b, args)
            }
            _ => self == target,
        }
    }

    fn data(&self) -> bool {
        matches!(self, Self::Const(n) if n=="Nat")
            || matches!(self,Self::Atom(n) if n=="Prop" || n=="Type")
    }

    fn equality(&self) -> bool {
        let mut head = self;
        for _ in 0..3 {
            let Self::App(f, _) = head else {
                return false;
            };
            head = f;
        }
        matches!(head,Self::Const(name) if name=="Eq")
    }
}

/// A bounded, read-only snapshot. No metavariable assignments or proof
/// handles are shared with the proof being edited.
pub struct SearchGoal {
    pub(crate) target: Pattern,
    pub(crate) locals: Vec<(String, Pattern)>,
}

pub struct LemmaMatch {
    pub ty: String,
    pub premises: Vec<String>,
    /// Candidate prefixes, including the longest one filled by local facts.
    /// The host must replay them at the requested source location.
    pub steps: Vec<String>,
}

impl Pending {
    pub fn order_library() -> anyhow::Result<Self> {
        Pending::read(&include_bytes!("inductive/order.ndjson")[..])
    }

    fn pattern(&self, x: ExprId, count: usize) -> Option<Pattern> {
        Pattern::read(x, |id, under| {
            if let Expr::BVar(i) = self.expr(id) {
                return usize::try_from(*i)
                    .ok()
                    .and_then(|i| i.checked_sub(under))
                    .and_then(|i| count.checked_sub(i + 1))
                    .map_or(View::Unknown, View::Param);
            }
            state::raw(&self.names, &self.levels, &self.exprs, id, |_| None)
        })
    }
}

impl SearchGoal {
    /// Syntactic candidates only. The actual calls including shadowed names
    /// are resolved and checked by the host in the original scope.
    pub fn local_steps(&self) -> Vec<String> {
        let mut steps = Vec::new();
        for (name, ty) in &self.locals {
            if ty == &self.target {
                steps.push(format!("exact({name})"));
            }
            if let Pattern::Arrow(domain, result) = ty
                && **result == self.target
            {
                for (fact, actual) in &self.locals {
                    if actual == domain.as_ref() {
                        steps.push(format!("exact({name}({fact}))"));
                    }
                }
                steps.push(format!("apply({name})"));
            }
        }
        if matches!(self.target, Pattern::Arrow(..)) {
            let name = (1..)
                .map(|i| format!("h{i}"))
                .find(|n| !self.locals.iter().any(|(local, _)| local == n))
                .unwrap();
            steps.push(format!("intro({name})"));
        }
        if self.target.equality() {
            steps.push("rfl()".into());
            steps.push("simp()".into());
        }
        for (name, ty) in &self.locals {
            if ty.equality() {
                for rule in [name.clone(), format!("{name}.symm()")] {
                    steps.push(format!("simp({rule})"));
                    steps.push(format!("rw({rule})"));
                }
            }
        }
        steps
    }

    /// Match a checked or pending signature. This supplies no evidence:
    /// the host must admit the declaration under the project's policy.
    pub fn match_lemma(&self, env: &Pending, name: &str, spelling: &str) -> Option<LemmaMatch> {
        let decl = env.find(name)?;
        if !matches!(decl.kind, Kind::Theorem { .. }) || !decl.level_params.is_empty() {
            return None;
        }
        let mut ty = decl.ty;
        let mut names = vec![];
        let mut params = vec![];
        let mut signature = String::new();
        while let Expr::Forall(b) = env.expr(ty) {
            if params.len() >= 32 || b.info == BinderInfo::InstImplicit {
                return None;
            }
            let domain = env.pattern(b.domain, names.len())?;
            let mut key = state::label(&env.names, b.name);
            if key.is_empty() || names.contains(&key) {
                key = format!("p{}", names.len() + 1);
            }
            let rendered = domain.show(&names, &[]);
            let explicit = b.info == BinderInfo::Default;
            if explicit {
                signature.push_str(&format!("({key} : {rendered}) "));
            } else {
                signature.push_str(&format!("{{{key} : {rendered}}} "));
            }
            names.push(key);
            params.push((explicit, domain));
            ty = b.body;
        }
        let result = env.pattern(ty, names.len())?;
        let mut args = vec![None; params.len()];
        if !result.matches(&self.target, &mut args) {
            return None;
        }
        if !params.is_empty() {
            signature.push_str("→ ");
        }
        signature.push_str(&result.show(&names, &[]));
        if signature.contains('…') {
            return None;
        }
        // Bind all available premises first. A local fact may determine an
        // earlier explicit parameter missing from the conclusion. Explore
        // alternative facts with a fixed budget, preferring fewer open goals.
        let mut best = args.clone();
        let mut score = usize::MAX;
        let mut budget = 512;
        self.bind(&params, 0, &mut args, &mut best, &mut score, &mut budget);
        if score == usize::MAX {
            return None;
        }
        let args = best;
        if matches!(result, Pattern::Param(_))
            && !matches!(self.target, Pattern::Atom(_))
            && !params.iter().enumerate().any(|(i, (_, ty))| {
                matches!(ty, Pattern::App(..) | Pattern::Arrow(..)) && args[i].is_some()
            })
        {
            // A projection with an arbitrary conclusion is useful only when
            // we actually have a matching rule or pair to project from.
            return None;
        }
        let mut steps = vec![];
        let mut supplied = Vec::<String>::new();
        let mut premises = Vec::new();
        let unknown = names.iter().map(|n| format!("?{n}")).collect::<Vec<_>>();
        let mut prefix = true;
        for (i, (explicit, domain)) in params.iter().enumerate() {
            if !explicit {
                continue;
            }
            if !domain.data() && prefix {
                let mut step = format!("apply({spelling}");
                for arg in &supplied {
                    step.push_str(&format!(", {arg}"));
                }
                step.push(')');
                steps.push(step);
            }
            if let Some(value) = &args[i] {
                if prefix {
                    supplied.push(value.show(&[], &[]));
                }
            } else {
                prefix = false;
                premises.push(domain.show(&unknown, &args));
            }
        }
        if prefix {
            let term = if supplied.is_empty() {
                spelling.to_owned()
            } else {
                format!("{spelling}({})", supplied.join(", "))
            };
            steps.push(format!("exact({term})"));
        }
        steps.reverse();
        Some(LemmaMatch {
            ty: signature,
            premises,
            steps,
        })
    }

    fn bind(
        &self,
        params: &[(bool, Pattern)],
        i: usize,
        args: &mut [Option<Pattern>],
        best: &mut Vec<Option<Pattern>>,
        score: &mut usize,
        budget: &mut usize,
    ) {
        if *budget == 0 || *score == 0 {
            return;
        }
        *budget -= 1;
        if i == params.len() {
            let mut missing = 0;
            for ((explicit, domain), arg) in params.iter().zip(args.iter()) {
                if let Some(Pattern::Atom(name)) = arg
                    && domain.data()
                    && let Some((_, ty)) = self.locals.iter().find(|(n, _)| n == name)
                    && ty != domain
                {
                    return;
                }
                if *explicit && arg.is_none() {
                    missing += 1;
                }
            }
            if missing < *score {
                *score = missing;
                *best = args.to_vec();
            }
            return;
        }
        let (explicit, domain) = &params[i];
        if *explicit && !domain.data() {
            for (name, actual) in &self.locals {
                if actual.data() {
                    continue;
                }
                let mut trial = args.to_vec();
                if domain.matches(actual, &mut trial) {
                    trial[i] = Some(Pattern::Atom(name.clone()));
                    self.bind(params, i + 1, &mut trial, best, score, budget);
                    if *score == 0 || *budget == 0 {
                        return;
                    }
                }
            }
        }
        self.bind(params, i + 1, args, best, score, budget);
    }
}
