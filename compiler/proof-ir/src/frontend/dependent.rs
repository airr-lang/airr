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
        // A family result can refer to an earlier parameter instead of
        // the argument of this function.
        fixed: Option<usize>,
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
    pub(super) fn sigma_domain(&mut self, token: usize, depth: usize) -> Result<Vec<ProofPath>> {
        let family = self.name()?;
        let mut parts = vec![ProofPath {
            text: ProofPath::SIGMA.into(),
            token,
            arity: 1,
        }];
        if family == "Vector" && self.take("<") {
            // The length remains bound by Sigma, not by the caller.
            parts.push(ProofPath {
                text: ProofPath::VECTOR.into(),
                token: self.marked,
                arity: 1,
            });
            parts.extend(self.domain(depth + 1)?);
            self.expect(">")?;
        } else {
            parts.push(ProofPath {
                text: family.into(),
                token: self.marked,
                arity: 0,
            });
        }
        self.expect(">")?;
        Ok(parts)
    }

    pub(super) fn dependent(
        &mut self,
        name: &'a str,
        name_token: usize,
        first: &'a str,
        types: Vec<&'a str>,
        mut sorts: Vec<SortSlot<'a>>,
    ) -> Result<ParsedProof<ProofSource<'a>>> {
        let mut params: IndexMap<_, _> = types.into_iter().map(|t| (t, Parameter::Sort)).collect();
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
            let is_type = self.take("Type");
            if !is_type {
                self.expect("Sort")?;
            }
            sorts.push(self.sort_slot(is_type)?);
            params.insert(param, domain);
            if !self.take(",") {
                break;
            }
            param = self.name()?;
            self.expect(":")?;
        }
        self.expect(">")?;
        self.expect("(")?;
        // The regular parameter parser can handle implicit values directly
        // when there are no family binders to scope over the telescope.
        if (self.text == "implicit" || sorts.iter().any(|s| s.is_type || s.level.is_some()))
            && params.values().all(|p| matches!(p, Parameter::Sort))
        {
            return parse_parameters(
                self,
                name,
                name_token,
                false,
                params.into_keys().collect(),
                sorts,
                vec![],
            );
        }
        // Retain compact slots for imported class witnesses as well as
        // the full binder types for the general claim refiner.
        let leading = params.len();
        let mut implicit = Vec::new();
        let mut classes = vec![];
        let mut binders = vec![];
        let mut general = false;
        while !self.take(")") {
            let first = self.name()?;
            let instance = first == "instance" && self.text != ":";
            let inferred = first == "implicit" && self.text != ":";
            let param = if inferred {
                implicit.push(binders.len());
                self.name()?
            } else if instance {
                self.name()?
            } else {
                first
            };
            ensure!(!self.bound.contains(param), "duplicate parameter {param}");
            self.expect(":")?;
            if inferred && matches!(self.text, "Type" | "Sort") {
                binders.push((param, self.type_parameter(&mut sorts)?));
                params.insert(param, Parameter::Sort);
            } else if !inferred
                && !instance
                && matches!(self.text, "forall" | "exists")
                && !self.bound.contains(self.text)
            {
                general = true;
                binders.push((param, self.proposition(None)?));
            } else if instance {
                let class = classes.len();
                classes.push(self.path()?);
                self.expect("<")?;
                let input = ty(&params, self.name()?)?;
                self.expect(">")?;
                params.insert(param, Parameter::Instance { class, input });
            } else {
                let (domain, compact) = self.sort_parameter(&params, param)?;
                binders.push((param, domain));
                if let Some(kind) = compact {
                    params.insert(param, kind);
                } else {
                    general = true;
                }
            }
            self.bound.insert(param);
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
        let mut conclusion = self.conclusion(true)?;
        self.check_proposition(&mut conclusion, None)?;
        let (evidence, evidence_token, consumed) = self.claim_evidence()?;

        // An imported class witness still uses the dedicated instance selector.
        // Keep rule(theorem(...), premise) there even if the instance was
        // omitted, so that the selector can report the missing class.
        let statements = || premises.iter().map(|(_, p)| p).chain([&conclusion]);
        let imported_rule = if let (ClaimEvidence::Term(t), [(h, _)]) =
            (&evidence, premises.as_slice())
            && let [rule, theorem, args @ .., proof] = t.as_slice()
        {
            rule.arity == 2
                && theorem.arity == args.len()
                && proof.text == *h
                && !params.contains_key(theorem.text.as_str())
                && args
                    .iter()
                    .any(|a| matches!(params.get(a.text.as_str()), Some(Parameter::Sort)))
                && statements()
                    .any(|p| p[1..].iter().any(|a| !params.contains_key(a.text.as_str())))
        } else {
            false
        };
        let param_sort = ParameterSort::from_slots(&sorts);
        if (classes.is_empty() && !imported_rule)
            || general
            || param_sort != ParameterSort::Sort
            || !implicit.is_empty()
            || premises.len() > 1
            || statements().any(|p| p[0].text != "==")
        {
            ensure!(
                classes.is_empty(),
                "expected ordinary parameters in a claim"
            );
            let mut generics = vec![];
            let mut families = vec![];
            for (&key, &param) in params.iter().take(leading) {
                match param {
                    Parameter::Sort => {
                        ensure!(
                            families.is_empty(),
                            "declare independent sorts before families"
                        );
                        generics.push(key);
                    }
                    Parameter::Family(input) => {
                        families.push((
                            key,
                            vec![
                                ProofPath {
                                    text: ProofPath::FAMILY.into(),
                                    token: name_token,
                                    arity: 1,
                                },
                                ProofPath {
                                    text: generics[input].into(),
                                    token: name_token,
                                    arity: 0,
                                },
                            ],
                        ));
                    }
                    _ => break,
                }
            }
            let count = families.len();
            let implicit = (0..count)
                .chain(implicit.into_iter().map(|i| i + count))
                .collect();
            families.extend(binders);
            families.extend(premises);
            return Ok(ParsedProof {
                proof: ProofSource::Claim(Claim {
                    name,
                    generics,
                    param_sort,
                    implicit,
                    binders: families,
                    conclusion,
                    evidence,
                    operators: Default::default(),
                    relations: Default::default(),
                    functions: Default::default(),
                    script_ends: std::mem::take(&mut self.script_ends),
                }),
                name_token,
                evidence_token,
                consumed,
            });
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
        let evidence = match evidence {
            ClaimEvidence::Strategy(path) => EquationEvidence::Strategy(path),
            ClaimEvidence::Term(mut term) if term[0].text == "Eq::refl" && term[0].arity == 1 => {
                term.remove(0);
                EquationEvidence::Refl(term)
            }
            ClaimEvidence::Term(term) if premise.is_some() => EquationEvidence::Apply(term),
            _ => anyhow::bail!("expected Eq::refl or a proof strategy"),
        };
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
            consumed,
        })
    }

    // A named input scopes over later inputs and the codomain only.
    // Encode both fn(a: A, B(a)) and curried arrows in telescope order.
    fn sort_parameter(
        &mut self,
        params: &IndexMap<&str, Parameter<'a>>,
        param: &str,
    ) -> Result<(Vec<ProofPath>, Option<Parameter<'a>>)> {
        let mut parts = vec![];
        let mut locals = IndexSet::new();
        let mut inputs = 0;
        let mut single = None;
        while self.take("fn") {
            self.expect("(")?;
            loop {
                ensure!(inputs < 64, "too many function binders");
                let token = self.next - 1;
                let first = self.name()?;
                let (binder, ty) = if self.take(":") {
                    ensure!(
                        first != param && !self.bound.contains(first) && !locals.contains(first),
                        "function binder {first} shadows a parameter"
                    );
                    parts.push(ProofPath::forall(token));
                    parts.push(ProofPath {
                        text: first.into(),
                        token,
                        arity: 0,
                    });
                    (Some(first), self.name()?)
                } else {
                    parts.push(ProofPath::arrow(token));
                    (None, first)
                };
                let input = self.sort_domain(params, &locals, ty, &mut parts, 0)?;
                if let Some(x) = binder {
                    locals.insert(x);
                }
                inputs += 1;
                if let Some(input) = input
                    && matches!(params[input], Parameter::Sort)
                {
                    single = Some((binder, input));
                }
                if !self.take(",") {
                    break;
                }
            }
            self.expect(")")?;
            self.expect("->")?;
        }
        if inputs != 0 && self.take("Prop") {
            // Use the ordinary predicate binder for fn(A) -> Prop. Later
            // Subtype<p> domains recover their carrier from this binder.
            if inputs == 1 && parts[0].text == ProofPath::FUNCTION {
                parts[0] = ProofPath::predicate(parts[0].token, 1);
                return Ok((parts, None));
            }
            parts.push(ProofPath {
                text: "Prop".into(),
                token: self.next - 1,
                arity: 0,
            });
            return Ok((parts, None));
        }
        let result = self.name()?;
        let start = parts.len();
        let Some(output) = self.sort_domain(params, &locals, result, &mut parts, 0)? else {
            return Ok((parts, None));
        };
        let compact = match (inputs, single, params[output]) {
            (0, _, Parameter::Sort) => Some(Parameter::Value(output)),
            (1, Some((binder, input)), Parameter::Sort) => Some(Parameter::Function {
                binder,
                input,
                output,
                fixed: None,
            }),
            (1, Some((binder, input)), Parameter::Family(domain))
                if let [_, arg] = &parts[start..] =>
            {
                let fixed = if binder == Some(arg.text.as_str()) {
                    ensure!(domain == input, "wrong argument type for {result}");
                    None
                } else if let Some((i, _, Parameter::Value(t))) = params.get_full(arg.text.as_str())
                {
                    ensure!(*t == domain, "wrong argument type for {result}");
                    Some(i)
                } else {
                    return Ok((parts, None));
                };
                Some(Parameter::Function {
                    binder,
                    input,
                    output,
                    fixed,
                })
            }
            _ => None,
        };
        Ok((parts, compact))
    }

    fn sort_domain(
        &mut self,
        params: &IndexMap<&str, Parameter<'a>>,
        locals: &IndexSet<&'a str>,
        name: &'a str,
        parts: &mut Vec<ProofPath>,
        depth: usize,
    ) -> Result<Option<usize>> {
        let token = self.marked;
        if name == "Subtype" && self.take("<") {
            parts.extend(self.subtype_domain(token)?);
            return Ok(None);
        }
        if name == "Range" && !params.contains_key(name) {
            parts.push(ProofPath {
                text: ProofPath::RANGE.into(),
                token,
                arity: 0,
            });
            return Ok(None);
        }
        if name == "Fin" && depth == 0 && self.take("(") {
            parts.extend(self.indexed_domain(ProofPath::FIN, token)?);
            return Ok(None);
        }
        if name != "Set"
            && let Some(head) = ProofPath::container(name, token)
            && self.take("<")
        {
            ensure!(depth < 16, "type nesting limit exceeded");
            let indexed = head.has_value_index();
            let arity = if indexed { 1 } else { head.arity };
            parts.push(head);
            for i in 0..arity {
                if i != 0 {
                    self.expect(",")?;
                }
                let arg = self.name()?;
                self.sort_domain(params, locals, arg, parts, depth + 1)?;
            }
            self.expect(">")?;
            if indexed {
                self.expect("(")?;
                parts.extend(self.parse_expression(None, ExpressionKind::Index)?);
                self.expect(")")?;
            }
            return Ok(None);
        }
        if name == "Sigma" && self.take("<") {
            parts.extend(self.sigma_domain(token, depth)?);
            return Ok(None);
        }
        if matches!(name, "Nat" | "Int" | "Bool" | "UInt64") && !params.contains_key(name) {
            parts.push(ProofPath {
                text: name.into(),
                token,
                arity: 0,
            });
            return Ok(None);
        }
        let (index, _, kind) = params
            .get_full(name)
            .with_context(|| format!("expected an earlier type parameter, got {name}"))?;
        match kind {
            Parameter::Sort => parts.push(ProofPath {
                text: name.into(),
                token,
                arity: 0,
            }),
            Parameter::Family(_) => {
                self.expect("(")?;
                let arg = self.expression()?;
                self.expect(")")?;
                for part in &arg {
                    ensure!(
                        locals.contains(part.text.as_str())
                            || self.bound.contains(part.text.as_str())
                            || part.is_sigma_term(),
                        "expected an earlier parameter or a named function binder, got {}",
                        part.text
                    );
                }
                parts.push(ProofPath {
                    text: name.into(),
                    token,
                    arity: 1,
                });
                parts.extend(arg);
            }
            _ => anyhow::bail!("expected a type, got {name}"),
        }
        Ok(Some(index))
    }
}
