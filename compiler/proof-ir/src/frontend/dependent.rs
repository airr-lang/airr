//! A telescope records declaration slots. The inner binder of an arrow
//! belongs to its codomain only and never becomes a theorem parameter.
use super::*;

#[derive(Clone, Copy)]
pub(crate) enum Parameter<'a> {
    Sort,
    Family(usize),
    Value(usize),
    Instance {
        class: usize,
        input: usize,
    },
    Function {
        binder: Option<&'a str>,
        input: usize,
        output: usize,
    },
}

pub struct DependentEquation<'a> {
    pub name: &'a str,
    pub(crate) params: IndexMap<&'a str, Parameter<'a>>,
    pub(crate) classes: Vec<ProofPath>,
    pub(crate) premise: Option<(&'a str, Vec<ProofPath>, Vec<ProofPath>)>,
    pub(crate) lhs: Vec<ProofPath>,
    pub(crate) rhs: Vec<ProofPath>,
    pub(crate) evidence: EquationEvidence,
}

impl DependentEquation<'_> {
    pub fn strategy(&self) -> Option<&str> {
        match &self.evidence {
            EquationEvidence::Strategy(s) => Some(s),
            _ => None,
        }
    }
}

impl<'a> Tokens<'_, 'a> {
    pub(super) fn dependent(
        &mut self,
        name: &'a str,
        name_token: usize,
        first: &'a str,
    ) -> Result<ParsedProof<ProofSource<'a>>> {
        let mut params = IndexMap::new();
        let ty = |params: &IndexMap<&str, Parameter<'_>>, s: &str| {
            let Some((i, _, Parameter::Sort)) = params.get_full(s) else {
                anyhow::bail!("expected an earlier type parameter, got {s}");
            };
            Ok(i)
        };
        let mut param = first;
        loop {
            ensure!(self.bound.insert(param), "duplicate parameter {param}");
            let domain = if self.take("fn") {
                self.expect("(")?;
                let input = ty(&params, self.name()?)?;
                self.expect(")")?;
                self.expect("->")?;
                Parameter::Family(input)
            } else {
                Parameter::Sort
            };
            self.expect("Sort")?;
            self.expect("(")?;
            self.expect("_")?;
            self.expect(")")?;
            params.insert(param, domain);
            if !self.take(",") {
                break;
            }
            param = self.name()?;
            self.expect(":")?;
        }
        self.expect(">")?;
        self.expect("(")?;
        // A telescope with implicit values uses the regular claim refiner.
        // Dependent families and instance arguments keep their own elaborator.
        if self.text == "implicit" && params.values().all(|p| matches!(p, Parameter::Sort)) {
            return parse_parameters(
                self,
                name,
                name_token,
                false,
                params.into_keys().collect(),
                ParameterSort::Sort,
                vec![],
            );
        }
        let mut implicit = 0;
        let mut classes = vec![];
        while !self.take(")") {
            let first = self.name()?;
            let instance = first == "instance" && self.text != ":";
            let param = if first == "implicit" && self.text != ":" {
                ensure!(
                    implicit
                        == params
                            .values()
                            .filter(|p| !matches!(p, Parameter::Sort | Parameter::Family(_)))
                            .count(),
                    "implicit parameters must come first"
                );
                implicit += 1;
                self.name()?
            } else if instance {
                self.name()?
            } else {
                first
            };
            ensure!(self.bound.insert(param), "duplicate parameter {param}");
            self.expect(":")?;
            let domain = if instance {
                let class = classes.len();
                classes.push(self.path()?);
                self.expect("<")?;
                let input = ty(&params, self.name()?)?;
                self.expect(">")?;
                Parameter::Instance { class, input }
            } else if self.take("fn") {
                self.expect("(")?;
                let first = self.name()?;
                let (binder, input) = if self.take(":") {
                    ensure!(
                        !self.bound.contains(first),
                        "function binder {first} shadows a parameter"
                    );
                    (Some(first), ty(&params, self.name()?)?)
                } else {
                    (None, ty(&params, first)?)
                };
                self.expect(")")?;
                self.expect("->")?;
                let result = self.name()?;
                let (output, _, kind) = params
                    .get_full(result)
                    .with_context(|| format!("unknown result type {result}"))?;
                match *kind {
                    Parameter::Sort => (),
                    Parameter::Family(domain) => {
                        ensure!(domain == input, "wrong argument type for {result}");
                        let arg =
                            binder.context("dependent result requires a named function binder")?;
                        self.expect("(")?;
                        self.expect(arg)?;
                        self.expect(")")?;
                    }
                    _ => anyhow::bail!("expected a result type, got {result}"),
                }
                Parameter::Function {
                    binder,
                    input,
                    output,
                }
            } else {
                Parameter::Value(ty(&params, self.name()?)?)
            };
            params.insert(param, domain);
            if !self.take(",") {
                self.expect(")")?;
                break;
            }
        }
        let mut premises = Vec::new();
        while self.take("requires") {
            let h = self.name()?;
            ensure!(!self.bound.contains(h), "duplicate parameter {h}");
            self.expect(":")?;
            premises.push((h, self.proposition(None)?));
            self.bound.insert(h);
        }
        self.expect("ensures")?;
        let conclusion = self.proposition(None)?;

        // The dependent elaborator reconstructs a single equation over
        // imported definitions. Check both sides before choosing that path.
        let statements = || premises.iter().map(|(_, p)| p).chain([&conclusion]);
        let local =
            |arg: &ProofPath| matches!(params.get(arg.text.as_str()), Some(Parameter::Value(_)));
        if implicit > 0
            || premises.len() > 1
            || statements().any(|p| p[0].text != "==")
            || (params
                .values()
                .all(|p| matches!(p, Parameter::Sort | Parameter::Value(_)))
                && statements().all(|p| p[1..].iter().all(local)))
        {
            return self.sort_claim(name, name_token, params, premises, conclusion, implicit);
        }
        let sides = |mut eq: Vec<ProofPath>| -> Result<_> {
            eq.remove(0);
            let rhs = eq.split_off(ProofPath::term_len(&eq)?);
            Ok((eq, rhs))
        };
        let premise = if let Some((h, eq)) = premises.pop() {
            let (left, right) = sides(eq)?;
            Some((h, left, right))
        } else {
            None
        };
        let (lhs, rhs) = sides(conclusion)?;
        let (evidence_token, witness) = self.evidence()?;
        let evidence = match witness {
            Witness::Strategy(path) => EquationEvidence::Strategy(path),
            Witness::Direct("Eq") => {
                self.expect("::")?;
                self.expect("refl")?;
                self.expect("(")?;
                let term = self.expression()?;
                self.expect(")")?;
                EquationEvidence::Refl(term)
            }
            Witness::Direct(first) if premise.is_some() => {
                let path = self.path_rest(first.into(), evidence_token)?;
                EquationEvidence::Apply(self.expression_from(Some(path))?)
            }
            Witness::Direct(_) => anyhow::bail!("expected Eq::refl or a proof strategy"),
        };
        self.marked = self.next - 1;
        ensure!(self.text == "}", "expected '}}' after proof");
        Ok(ParsedProof {
            proof: ProofSource::Dependent(DependentEquation {
                name,
                params,
                classes,
                premise,
                lhs,
                rhs,
                evidence,
            }),
            name_token,
            evidence_token,
            consumed: self.next,
        })
    }

    fn sort_claim(
        &mut self,
        name: &'a str,
        name_token: usize,
        params: IndexMap<&'a str, Parameter<'a>>,
        premises: Vec<(&'a str, Vec<ProofPath>)>,
        conclusion: Vec<ProofPath>,
        mut implicit: usize,
    ) -> Result<ParsedProof<ProofSource<'a>>> {
        let mut generics = Vec::new();
        let mut binders = Vec::new();
        let var = |slot: usize| ProofPath {
            text: params.get_index(slot).unwrap().0.to_string(),
            token: name_token,
            arity: 0,
        };
        for (&key, &param) in &params {
            match param {
                Parameter::Sort => {
                    ensure!(
                        binders.is_empty(),
                        "declare independent sorts before families"
                    );
                    generics.push(key);
                }
                Parameter::Family(input) => {
                    implicit += 1;
                    binders.push((
                        key,
                        vec![
                            ProofPath {
                                text: ProofPath::FAMILY.into(),
                                token: name_token,
                                arity: 1,
                            },
                            var(input),
                        ],
                    ));
                }
                Parameter::Function {
                    binder: Some(x),
                    input,
                    output,
                } => {
                    let arg = ProofPath {
                        text: x.to_owned(),
                        token: name_token,
                        arity: 0,
                    };
                    let mut ty = vec![
                        ProofPath {
                            text: ProofPath::FORALL.into(),
                            token: name_token,
                            arity: 3,
                        },
                        arg.clone(),
                        var(input),
                        var(output),
                    ];
                    if matches!(params[output], Parameter::Family(_)) {
                        ty[3].arity = 1;
                        ty.push(arg);
                    }
                    binders.push((key, ty));
                }
                Parameter::Value(t) => binders.push((key, vec![var(t)])),
                Parameter::Function {
                    binder: None,
                    input,
                    output,
                } => binders.push((
                    key,
                    vec![ProofPath::arrow(name_token), var(input), var(output)],
                )),
                _ => anyhow::bail!("expected ordinary parameters in a claim"),
            }
        }
        binders.extend(premises);
        let (evidence, evidence_token, consumed) = self.claim_evidence()?;
        Ok(ParsedProof {
            proof: ProofSource::Claim(Claim {
                name,
                generics,
                param_sort: ParameterSort::Sort,
                implicit: (0..implicit).collect(),
                binders,
                conclusion,
                evidence,
                operators: Default::default(),
                script_ends: std::mem::take(&mut self.script_ends),
            }),
            name_token,
            evidence_token,
            consumed,
        })
    }
}
