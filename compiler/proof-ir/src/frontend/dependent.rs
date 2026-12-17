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
        let mut classes = vec![];
        while !self.take(")") {
            let first = self.name()?;
            let instance = first == "instance" && self.text != ":";
            let param = if instance { self.name()? } else { first };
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
        let premise = if self.take("requires") {
            let h = self.name()?;
            ensure!(!self.bound.contains(h), "duplicate parameter {h}");
            self.expect(":")?;
            let left = self.expression()?;
            self.expect("==")?;
            let right = self.expression()?;
            self.bound.insert(h);
            Some((h, left, right))
        } else {
            None
        };
        self.expect("ensures")?;
        let lhs = self.expression()?;
        self.expect("==")?;
        let rhs = self.expression()?;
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
}
