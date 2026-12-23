//! Search only the declarations already loaded for this proof. A diagnostic
//! must neither spend the proof's fuel nor solve any of its metavariables.
use super::*;
mod script;

impl Attempt<'_> {
    pub(super) fn suggest(&self, goal: Id) -> Result<Option<String>> {
        self.suggest_with(goal, None)
    }

    pub(super) fn suggest_with(
        &self,
        goal: Id,
        solved: Option<(Id, &[(String, String)])>,
    ) -> Result<Option<String>> {
        if self.parts.len() > 8192
            || self.b.exprs.len() > 16384
            || self.b.declarations.len() > 256
            || self.locals.contains_key("exact")
        {
            return Ok(None);
        }
        let mut b = self.b.clone();
        let mut fuel = 65536;
        let mut probe = Attempt {
            infer_from_premises: false,
            b: &mut b,
            annotation: self.annotation,
            locals: self.locals.clone(),
            telescope: self.telescope.clone(),
            opening: None,
            nat: self.nat,
            parts: self.parts.clone(),
            active_constants: Vec::new(),
            goals: vec![],
            active: None,
            fuel: &mut fuel,
            step: None,
            insertion: None,
        };
        // Re-read a fully instantiated goal. A hole shared with another
        // subgoal must not be assigned just to make a suggestion work.
        let mut ty = probe.emit(goal, 0)?;
        let candidate = solved
            .map(|(slot, aliases)| probe.emit(slot, 0).map(|id| (id, aliases)))
            .transpose()?;
        probe.parts.clear();
        let slots = (0..probe.locals.len())
            .map(|i| probe.push(Part::Local(i)))
            .collect::<Result<Vec<_>>>()?;
        let result = if let Some((value, aliases)) = candidate {
            probe.replay_application(ty, slots, value, aliases)?
        } else {
            let want = probe.read(ty, &slots, 0)?;
            probe.search(want, &slots)?
        };
        let Some((step, mut value)) = result else {
            return Ok(None);
        };

        // Check the suggested application as a closed theorem under exactly
        // the current hypotheses. Never add it to the caller's environment.
        for &(name, domain) in self.telescope.iter().rev() {
            ty = b.pi(name, domain, ty);
            value = b.binder(name, domain, value, BinderInfo::Default, true);
        }
        let path = "_airr_suggestion";
        let name = b.path(path)?;
        b.declare(
            name,
            vec![],
            ty,
            Kind::Theorem {
                value,
                all: vec![name],
            },
        )?;
        b.pending().check(path)?;
        Ok(Some(step))
    }

    // Print explicit arguments only. Hidden arguments are reconstructed
    // from the original goal by the same elaborator used for source exact.
    fn write_application(
        &self,
        mut term: ExprId,
        aliases: &[(String, String)],
        out: &mut String,
        depth: usize,
    ) -> Result<()> {
        ensure!(
            depth < APPLICATION_DEPTH && out.len() < 2048,
            "large application"
        );
        let mut args = Vec::new();
        while let Expr::App(f, x) = self.b.exprs[term.0] {
            args.push(x);
            term = f;
        }
        let mut ty = match self.b.exprs[term.0] {
            Expr::BVar(n) => {
                let i = self
                    .locals
                    .len()
                    .checked_sub(usize::try_from(n)? + 1)
                    .context("unknown local")?;
                out.push_str(self.locals.get_index(i).unwrap().0);
                Some(self.telescope[i].1)
            }
            Expr::Const(c, _) => {
                let name = state::label(&self.b.names, c);
                let path = name.replace("::", ".");
                if let Some((_, alias)) = aliases.iter().find(|(p, _)| *p == path) {
                    out.push_str(alias);
                } else {
                    ensure!(
                        name.starts_with("Nat::") || ProofPath::is_logic_lemma(&name),
                        "no visible spelling for {name}"
                    );
                    out.push_str(&name);
                }
                self.b.declarations.get(&c).map(|d| d.ty)
            }
            Expr::Nat(ref n) => {
                out.push_str(n);
                None
            }
            _ => bail!("expected a local or named application"),
        };
        let mut first = true;
        for arg in args.into_iter().rev() {
            if let Some(t) = ty
                && let Expr::Forall(binder) = &self.b.exprs[t.0]
            {
                ty = Some(binder.body);
                if binder.info != BinderInfo::Default {
                    continue;
                }
            }
            out.push_str(if first { "(" } else { ", " });
            first = false;
            self.write_application(arg, aliases, out, depth + 1)?;
        }
        if !first {
            out.push(')')
        }
        Ok(())
    }

    fn search(&mut self, want: Id, slots: &[Id]) -> Result<Option<(String, ExprId)>> {
        let mut equalities = vec![];
        let mut implications = vec![];
        for (i, &local) in slots.iter().enumerate() {
            if self.shadowed(i) {
                continue;
            }
            let ty = self.read(self.telescope[i].1, &slots[..i], 0)?;
            if self.identical(want, ty)? {
                let name = self.locals.get_index(i).unwrap().0;
                return Ok(Some((format!("exact({name})"), self.emit(local, 0)?)));
            }
            if matches!(
                self.parts[ty],
                Part::Arrow(..)
                    | Part::Quantified(Quantifier::Forall | Quantifier::StrictForall, ..)
            ) {
                implications.push(self.locals.get_index(i).unwrap().0.clone());
            } else if self.is_equality(ty)? {
                equalities.push(i);
            }
        }
        if !self.locals.contains_key("simp")
            && let Some(step) = self.try_simp(want, slots, &equalities)?
        {
            return Ok(Some(step));
        }
        // Only spell names that can be used without guessing an import alias.
        let lemmas = self
            .b
            .declarations
            .values()
            .filter(|d| d.level_params.is_empty() && matches!(d.kind, Kind::Theorem { .. }))
            .map(|d| state::label(&self.b.names, d.name))
            .filter(|s| {
                (!s.contains("::") || s.starts_with("Nat::"))
                    && !s.contains('…')
                    && !self.locals.contains_key(s)
            })
            .take(16)
            .collect::<Vec<_>>();
        // Prefer the most recent local rule, e.g. a partially applied premise.
        for lemma in implications.into_iter().rev().chain(lemmas).take(16) {
            let mut args = vec![ProofPath {
                text: lemma,
                token: 0,
                arity: 0,
            }];
            if let Some(value) = self.try_lemma(want, slots, &mut args)? {
                let names = args[1..]
                    .iter()
                    .map(|p| p.text.as_str())
                    .collect::<Vec<_>>();
                return Ok(Some((
                    format!("exact({}({}))", args[0].text, names.join(", ")),
                    value,
                )));
            }
        }
        Ok(None)
    }

    // Try the same simplifier as the source step, first without rules,
    // then with one local equality at a time in either direction.
    fn try_simp(
        &mut self,
        want: Id,
        slots: &[Id],
        equalities: &[usize],
    ) -> Result<Option<(String, ExprId)>> {
        let token = |text: &str, arity| ProofPath {
            text: text.into(),
            token: 0,
            arity,
        };
        let mut call = ProofCall {
            action: token("simp", 0),
            arguments: vec![],
            kind: StepKind::Call,
        };
        if let Some(value) = self.simplified_proof(want, slots, &call)? {
            return Ok(Some(("simp()".into(), value)));
        }
        call.action.arity = 1;
        for &i in equalities {
            let name = self.locals.get_index(i).unwrap().0.clone();
            call.arguments = vec![token(&name, 0)];
            if let Some(value) = self.simplified_proof(want, slots, &call)? {
                return Ok(Some((format!("simp({name})"), value)));
            }
            call.arguments.insert(0, token(".symm", 1));
            if let Some(value) = self.simplified_proof(want, slots, &call)? {
                return Ok(Some((format!("simp({name}.symm())"), value)));
            }
        }
        Ok(None)
    }

    fn simplified_proof(
        &mut self,
        want: Id,
        slots: &[Id],
        call: &ProofCall,
    ) -> Result<Option<ExprId>> {
        let checkpoint = self.parts.len();
        let exprs = self.b.exprs.len();
        let slot = self.push(Part::Hole(None))?;
        self.goals.clear();
        match self.rewrite(slot, want, call, slots) {
            Ok(()) if self.goals.is_empty() => return Ok(Some(self.emit(slot, 0)?)),
            Err(e) if !e.is::<Mismatch>() => return Err(e),
            _ => (),
        }
        self.parts.truncate(checkpoint);
        self.b.exprs.truncate(exprs);
        self.active = None;
        Ok(None)
    }

    // Elaborate each prefix as an apply. If all premises are supplied the
    // resulting term is also an exact. Rebuild the prefix for each choice so
    // a failed argument cannot constrain the next one.
    fn try_lemma(
        &mut self,
        want: Id,
        slots: &[Id],
        args: &mut Vec<ProofPath>,
    ) -> Result<Option<ExprId>> {
        let checkpoint = self.parts.len();
        let slot = self.push(Part::Hole(None))?;
        let mut terms = args.as_slice();
        self.goals.clear();
        let result = self.fill(slot, want, &mut terms, args.len() - 1, true, 0, slots);
        if result.is_ok() && self.goals.is_empty() {
            match self.emit(slot, 0) {
                Ok(value) => return Ok(Some(value)),
                Err(e) if e.is::<Mismatch>() => (),
                Err(e) => return Err(e),
            }
        }
        let remaining = self.goals.len();
        if result.is_err() || remaining == 0 || args.len() - 1 + remaining > 6 {
            self.parts.truncate(checkpoint);
            return Ok(None);
        }
        // The conclusion can already force an explicit argument, for
        // example x and z in a lemma about x + x == z + z.
        let next = self.root(self.goals.last().unwrap().0)?;
        let candidates = match self.parts[next] {
            Part::Hole(None) => 0..slots.len(),
            Part::Local(i) => i..i + 1,
            _ => 0..0,
        };
        self.parts.truncate(checkpoint);
        for i in candidates {
            if self.shadowed(i) {
                continue;
            }
            let name = self.locals.get_index(i).unwrap().0.clone();
            args.push(ProofPath {
                text: name,
                token: 0,
                arity: 0,
            });
            if let Some(value) = self.try_lemma(want, slots, args)? {
                return Ok(Some(value));
            }
            args.pop();
        }
        Ok(None)
    }
}
