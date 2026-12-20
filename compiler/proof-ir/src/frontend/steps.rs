use super::*;

#[derive(Clone, serde::Serialize)]
pub enum StepKind {
    /// Editor-only stop point. Never parsed or accepted as evidence.
    Inspect,
    Call,
    Try,
    /// Assigned by the host after resolving a writable strategy signature.
    Context {
        optional: bool,
        /// Defining module, literal lookup key and fully resolved lemma.
        #[serde(skip_serializing_if = "Vec::is_empty")]
        lemmas: Vec<(String, String, String)>,
        /// Ordered telescope slots of the local instance law proofs.
        #[serde(skip_serializing_if = "Vec::is_empty")]
        instances: Vec<usize>,
        /// A host primitive emits arithmetic lemma applications even
        /// when no argument names these lemmas explicitly.
        #[serde(skip)]
        polynomial: bool,
    },
    Refl,
    Split(Box<ProofSplit>),
    /// One source step, with a diagnostic location for each binder.
    Intro(Vec<(String, usize)>),
    Let(String, Vec<ProofPath>),
}

#[derive(Clone, serde::Serialize)]
pub struct ProofSplit {
    pub subject: String,
    pub induction: bool,
    pub branches: Vec<ProofBranch>,
}

impl ProofSplit {
    pub fn nat_branches(&self) -> Result<(&ProofBranch, &ProofBranch)> {
        let [zero, succ] = self.branches.as_slice() else {
            anyhow::bail!("expected zero and succ branches");
        };
        ensure!(zero.label.text == "zero", "expected zero branch");
        ensure!(succ.label.text == "succ", "expected succ branch");
        ensure!(zero.params.is_empty(), "zero branch takes no arguments");
        let arity = 1 + usize::from(self.induction);
        ensure!(
            succ.params.len() == arity,
            "expected {arity} succ branch arguments"
        );
        Ok((zero, succ))
    }
}

#[derive(Clone, serde::Serialize)]
pub struct ProofBranch {
    pub label: ProofPath,
    pub params: Vec<String>,
    pub steps: Vec<ProofCall>,
    #[serde(skip)]
    pub end: usize,
}

#[derive(Clone, serde::Serialize)]
pub struct ProofCall {
    pub action: ProofPath,
    pub arguments: Vec<ProofPath>,
    pub kind: StepKind,
}

impl ProofCall {
    /// A single zero-argument strategy can construct a whole proof term.
    /// Inside a script, a strategy runs on the current subgoal instead.
    pub fn standalone_strategy(&self) -> Option<&str> {
        (matches!(self.kind, StepKind::Call)
            && self.arguments.is_empty()
            && !matches!(self.action.text.as_str(), "rw" | "simp" | "simp_only"))
        .then_some(self.action.text.as_str())
    }

    /// Parse one isolated step. Token numbers start after the declaration's
    /// original tokens, so a client can identify the trial unambiguously.
    pub fn parse_trial<'a>(
        mut source: &'a str,
        base: usize,
        locals: impl Iterator<Item = &'a str>,
    ) -> Result<(Self, usize)> {
        let mut iter = std::iter::from_fn(|| {
            if source.is_empty() {
                return None;
            }
            let before = source;
            let kind = next_kind(&mut source);
            Some((kind, &before[..before.len() - source.len()]))
        });
        let mut input = Tokens {
            iter: (&mut iter as &mut dyn Iterator<Item = _>).peekable(),
            text: "",
            kind: Kind::End,
            next: base,
            previous: base,
            bound: locals.collect(),
            script_ends: vec![],
            marked: base,
        };
        input.advance();
        let mut size = 0;
        let call = input.proof_step(0, &mut size)?;
        ensure!(input.kind == Kind::End, "expected exactly one proof step");
        Ok((call, input.next))
    }
}

impl Tokens<'_, '_> {
    fn proof_steps(&mut self, depth: usize, size: &mut usize) -> Result<Vec<ProofCall>> {
        ensure!(depth <= 16, "nested proof branch limit exceeded");
        let locals = self.bound.len();
        let mut steps = vec![];
        while !matches!(self.text, "}" | "|") {
            let call = self.proof_step(depth, size)?;
            if let StepKind::Let(_, ty) = &call.kind {
                *size += ty.len();
            }
            *size += call.arguments.len() + 1;
            ensure!(
                *size < crate::kernel::TERM_LIMIT,
                "proof term limit exceeded"
            );
            steps.push(call);
        }
        self.bound.truncate(locals);
        Ok(steps)
    }

    fn split(&mut self, induction: bool, depth: usize, size: &mut usize) -> Result<StepKind> {
        let subject = self.name()?.to_owned();
        ensure!(
            self.bound.contains(subject.as_str()),
            "unknown proof variable {subject}"
        );
        self.expect(")")?;
        self.expect("{")?;
        // The subject's recursor determines the branch names and arities.
        let mut branches = Vec::new();
        loop {
            let label = if matches!(self.text, "false" | "true") {
                let label = ProofPath {
                    text: self.text.to_owned(),
                    token: self.next - 1,
                    arity: 0,
                };
                self.advance();
                label
            } else {
                self.path()?
            };
            let outer = self.bound.len();
            let mut params = Vec::new();
            if self.take("(") {
                loop {
                    let param = self.name()?;
                    ensure!(self.bound.insert(param), "duplicate proof binding {param}");
                    params.push(param.to_owned());
                    if !self.take(",") {
                        break;
                    }
                }
                self.expect(")")?;
            }
            *size += params.len() + 1;
            ensure!(
                *size < crate::kernel::TERM_LIMIT,
                "proof term limit exceeded"
            );
            self.expect("=>")?;
            self.expect("{")?;
            let steps = self.proof_steps(depth + 1, size)?;
            let end = self.next - 1;
            self.bound.truncate(outer);
            self.expect("}")?;
            branches.push(ProofBranch {
                label,
                params,
                steps,
                end,
            });
            if !self.take(",") || self.text == "}" {
                break;
            }
        }
        self.expect("}")?;
        let split = ProofSplit {
            subject,
            induction,
            branches,
        };
        Ok(StepKind::Split(Box::new(split)))
    }

    fn proof_step(&mut self, depth: usize, size: &mut usize) -> Result<ProofCall> {
        let first = self.text;
        let mut action = self.path()?;
        if self.take(":") {
            ensure!(!action.text.contains("::"), "expected a local proof name");
            ensure!(
                !self.bound.contains(first),
                "duplicate proof binding {first}"
            );
            let name = std::mem::replace(&mut action.text, "have".into());
            let annotation = self.proposition(None)?;
            self.expect(":=")?;
            let arguments = self.expression()?;
            self.bound.insert(first);
            return Ok(ProofCall {
                action,
                arguments,
                kind: StepKind::Let(name, annotation),
            });
        }
        self.expect("(")?;
        let mut arguments = vec![];
        let kind = if matches!(action.text.as_str(), "induction" | "cases") {
            self.split(action.text == "induction", depth, size)?
        } else if action.text == "intro" {
            let mut names = Vec::new();
            loop {
                let name = self.name()?;
                ensure!(self.bound.insert(name), "duplicate proof binding {name}");
                names.push((name.to_owned(), self.marked));
                if !self.take(",") {
                    break;
                }
                // proof_steps already counts the first binder as one step.
                *size += 1;
                ensure!(
                    *size < crate::kernel::TERM_LIMIT,
                    "proof term limit exceeded"
                );
            }
            self.expect(")")?;
            StepKind::Intro(names)
        } else {
            let optional = action.text == "try";
            if optional {
                action.text = self.path()?.text;
                ensure!(
                    !matches!(
                        action.text.as_str(),
                        "exact"
                            | "apply"
                            | "rw"
                            | "simp"
                            | "simp_only"
                            | "intro"
                            | "induction"
                            | "cases"
                            | "try"
                    ),
                    "try expects a goal strategy"
                );
                self.expect("(")?;
            }
            if !self.take(")") {
                loop {
                    let term = self.expression()?;
                    if self.take(".") {
                        let token = self.next - 1;
                        self.expect("symm")?;
                        self.expect("(")?;
                        self.expect(")")?;
                        arguments.push(ProofPath {
                            // Built-in rewriting uses a reverse transport.
                            // Other tactics receive an ordinary equality proof.
                            text: if matches!(action.text.as_str(), "rw" | "simp" | "simp_only") {
                                ".symm"
                            } else {
                                "Eq::symm"
                            }
                            .into(),
                            arity: 1,
                            token,
                        });
                    }
                    arguments.extend(term);
                    action.arity += 1;
                    if !self.take(",") {
                        break;
                    }
                }
                self.expect(")")?;
            }
            if optional {
                self.expect(")")?;
                StepKind::Try
            } else {
                StepKind::Call
            }
        };
        Ok(ProofCall {
            action,
            arguments,
            kind,
        })
    }

    pub(super) fn claim_evidence(&mut self) -> Result<(ClaimEvidence, usize, usize)> {
        let outer = self.take("{");
        let by = if outer {
            let first = self.name()?;
            if first != "by" || self.text != "{" {
                let token = self.marked;
                let path = self.path_rest(first.into(), token)?;
                let body = self.expression_from(Some(path))?;
                self.expect("}")?;
                return Ok((ClaimEvidence::Term(body), token, self.previous));
            }
            true
        } else {
            self.take("by")
        };
        ensure!(by, "expected proof body or by block");
        self.expect("{")?;
        let token = self.next - 1;
        if self.take("}") {
            self.script_ends.push(token);
            if outer {
                self.expect("}")?;
            }
            return Ok((ClaimEvidence::Steps(vec![vec![]]), token, self.previous));
        }
        let mut branches = vec![];
        let mut size = 0;
        loop {
            let steps = self.proof_steps(0, &mut size)?;
            ensure!(!steps.is_empty(), "expected a proof step");
            branches.push(steps);
            self.script_ends.push(self.next - 1);
            if !self.take("|") {
                break;
            }
        }
        self.expect("}")?;
        if outer {
            self.expect("}")?;
        }
        let first = &branches[0][0];
        let token = first.action.token;
        let evidence = if branches.len() == 1
            && branches[0].len() == 1
            && let Some(strategy) = first.standalone_strategy()
        {
            ClaimEvidence::Strategy(strategy.to_owned())
        } else {
            ClaimEvidence::Steps(branches)
        };
        Ok((evidence, token, self.previous))
    }
}
