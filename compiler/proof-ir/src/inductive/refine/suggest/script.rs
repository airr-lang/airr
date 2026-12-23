//! Turn nested proof lambdas into source steps and replay them on the
//! original goal. Only the replayed term can become a suggestion.
use super::*;

struct ScriptText<'a> {
    aliases: &'a [(String, String)],
    steps: Vec<String>,
    fresh: usize,
    bytes: usize,
}

impl ScriptText<'_> {
    fn push(&mut self, step: String) -> Result<()> {
        self.bytes += step.len() + 1;
        ensure!(
            self.bytes <= 2048 && self.steps.len() < 32,
            "large proof script"
        );
        self.steps.push(step);
        Ok(())
    }
}

impl Attempt<'_> {
    pub(super) fn replay_application(
        &mut self,
        ty: ExprId,
        mut slots: Vec<Id>,
        value: ExprId,
        aliases: &[(String, String)],
    ) -> Result<Option<(String, ExprId)>> {
        let mut text = ScriptText {
            aliases,
            steps: vec![],
            fresh: slots.len(),
            bytes: 0,
        };
        self.print_steps(value, &mut slots, &mut text, 0)?;
        let mut calls = Vec::new();
        for step in &text.steps {
            let (mut parsed, _) =
                ProofCall::parse_trial(step, 0, self.locals.keys().map(String::as_str))?;
            self.resolve_step(&mut parsed, aliases)?;
            calls.push(parsed);
        }
        let mut select = Select {
            assist: None,
            options: &crate::AxiomPolicy::AirrStrict.into(),
            local: &mut |_, _, _| bail!("unexpected suggestion callback"),
            context: &mut |_, _, _| bail!("unexpected suggestion callback"),
        };
        let proof = self.run(
            "_airr_suggestion",
            ty,
            &calls,
            None,
            true,
            &mut select,
            &mut |_, _, _| {},
        )?;
        Ok(Some((text.steps.join(" "), proof)))
    }

    fn resolve_step(&self, call: &mut ProofCall, aliases: &[(String, String)]) -> Result<()> {
        ensure!(
            !self.locals.contains_key(&call.action.text),
            "shadowed proof step"
        );
        if let StepKind::LetBy { steps, .. } = &mut call.kind {
            for step in steps {
                self.resolve_step(step, aliases)?;
            }
        }
        if let StepKind::Split(split) = &mut call.kind {
            for branch in &mut split.branches {
                for step in &mut branch.steps {
                    self.resolve_step(step, aliases)?;
                }
            }
        }
        for part in &mut call.arguments {
            if let Some((path, _)) = aliases.iter().find(|(_, name)| *name == part.text) {
                part.text.clone_from(path);
            }
        }
        Ok(())
    }

    fn print_steps(
        &mut self,
        mut value: ExprId,
        slots: &mut Vec<Id>,
        text: &mut ScriptText<'_>,
        depth: usize,
    ) -> Result<()> {
        ensure!(depth < 16, "deep proof script");
        let outer = slots.len();
        let mut names = vec![];
        while let Expr::Lam(binder) = self.b.exprs[value.0].clone() {
            let mut name = format!("h{}", text.fresh);
            text.fresh += 1;
            while self.locals.contains_key(&name) || text.aliases.iter().any(|(_, n)| *n == name) {
                name.push('_');
            }
            self.bind(&name, binder.domain, slots)?;
            names.push(name);
            value = binder.body;
        }
        if !names.is_empty() {
            text.push(format!("intro({})", names.join(", ")))?;
        }
        let mut term = String::new();
        if self
            .write_application(value, text.aliases, &mut term, 0)
            .is_ok()
        {
            text.push(format!("exact({term})"))?;
        } else {
            // An implication argument needs its own local scope. Apply
            // the constructor first, then print its premises in order.
            let mut args = Vec::new();
            while let Expr::App(f, x) = self.b.exprs[value.0] {
                args.push(x);
                value = f;
            }
            let Expr::Const(c, _) = self.b.exprs[value.0] else {
                bail!("unsupported proof head")
            };
            let name = state::label(&self.b.names, c);
            match (name.as_str(), args.as_slice()) {
                ("Or::elim", [right, left, h, ..]) => {
                    let mut fact = String::new();
                    self.write_application(*h, text.aliases, &mut fact, 0)?;
                    text.push(format!("apply(Or::elim, {fact})"))?;
                    self.print_steps(*left, slots, text, depth + 1)?;
                    self.print_steps(*right, slots, text, depth + 1)?;
                }
                ("And::intro" | "Iff::intro", [right, left, ..]) => {
                    text.push(format!("apply({name})"))?;
                    self.print_steps(*left, slots, text, depth + 1)?;
                    self.print_steps(*right, slots, text, depth + 1)?;
                }
                ("Nat::rec" | "List::rec", [subject, step, base, ..]) => {
                    let mut var = String::new();
                    self.write_application(*subject, text.aliases, &mut var, 0)?;
                    let (zero, succ, params) = if name == "Nat::rec" {
                        ("zero", "succ", &["k", "ih"][..])
                    } else {
                        ("nil", "cons", &["x", "xs", "ih"][..])
                    };
                    let base = self.branch_body(*base, text.aliases, None);
                    let mut body = *step;
                    let mut binders = vec![];
                    for &initial in params {
                        let Expr::Lam(b) = self.b.exprs[body.0].clone() else {
                            bail!("expected a constructor premise")
                        };
                        let mut param = initial.to_owned();
                        while self.locals.contains_key(&param)
                            || text.aliases.iter().any(|(_, n)| *n == param)
                        {
                            param.push('_');
                        }
                        self.bind(&param, b.domain, slots)?;
                        binders.push(param);
                        body = b.body;
                    }
                    let step = self.branch_body(body, text.aliases, binders.last());
                    let params = binders.join(", ");
                    text.push(format!("induction({var}) {{ {zero} => {{ {base} }}, {succ}({params}) => {{ {step} }} }}"))?;
                }
                _ => bail!("unsupported proof application"),
            }
        }
        self.truncate_scope(outer, slots);
        Ok(())
    }

    fn branch_body(
        &self,
        expr: ExprId,
        aliases: &[(String, String)],
        ih: Option<&String>,
    ) -> String {
        let mut term = String::new();
        if self.write_application(expr, aliases, &mut term, 0).is_ok() {
            format!("exact({term})")
        } else if let Some(h) = ih {
            format!("simp({h})")
        } else {
            "simp()".into()
        }
    }
}
