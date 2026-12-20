//! Instantiate a closed Nat theorem at a typed machine-index operation.
//! The program supplies all three expressions. The proof file supplies
//! neither the premises of the theorem nor the arithmetic assumptions.
use super::*;
use crate::{AxiomReport, Claim, ClaimEvidence, Pending, ProofPath};

#[derive(Clone, Debug, Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReadBound {
    target: String,
    conversion: Vec<Step>,
    theorem: String,
}

#[derive(Serialize)]
pub struct ReadModel {
    pub model: &'static str,
    pub operation: usize,
    pub index: V,
    pub extent: V,
    pub length: V,
    pub target: String,
}

impl ReadModel {
    // All terms are mathematical integers at this point. Prove the lower
    // bound, both hypotheses and the machine limit from the original path.
    // 0 <= i < n <= len <= MAX implies lossless conversion of all three
    // quantities to Nat. No subtraction or wrapping occurs in the theorem.
    fn conversion(&self, vc: &Conditions, goal: &Goal) -> Conditions {
        let mut premises = Conditions {
            bindings: vc.bindings[..goal.scope].to_vec(),
            goals: vec![],
        };
        let g = V::from(0)
            .le(&self.index)
            .and(self.index.lt(&self.extent))
            .and(self.extent.le(&self.length))
            .and(self.length.le(i64::MAX));
        premises.push(goal.line, goal.column, "index conversion", &goal.facts, &g);
        premises
    }
}

fn extent<'a>(fact: &'a V, index: &V) -> Option<&'a V> {
    match fact.node() {
        And(left, right) => extent(left, index).or_else(|| extent(right, index)),
        Lt(i, n) if i == index && matches!(n.node(), Var(_, Sort::Int)) => Some(n),
        _ => None,
    }
}

impl Validated<'_> {
    pub fn read_model(&self, id: usize) -> Result<ReadModel> {
        let goal = self.0.goals.get(id).context("unknown read operation")?;
        let And(lower, upper) = goal.conclusion.node() else {
            bail!("expected an index bound")
        };
        let Lt(i, len) = upper.node() else {
            bail!("expected a strict index bound")
        };
        ensure!(
            *lower == V::from(0).le(i) && matches!(len.node(), Var(_, Sort::Int)),
            "expected 0 <= index < length"
        );
        // Host reads must use the original index. A device index can be
        // block * width + lane. SIMT checks its intermediate products in
        // the adjacent index_fits obligation, even for inactive lanes.
        ensure!(
            (goal.kind == "index bounds" && matches!(i.node(), Var(_, Sort::Int)))
                || goal.kind.starts_with("no_oob_idx op="),
            "unsupported read operation"
        );
        let n = goal
            .facts
            .iter()
            .find_map(|fact| extent(fact, i))
            .context("missing active index hypothesis")?;
        let model = "read-nat-i64-v1";
        let target = digest(&serde_json::to_vec(&(
            model,
            &self.0.bindings[..goal.scope],
            goal,
        ))?);
        Ok(ReadModel {
            model,
            operation: id,
            index: i.clone(),
            extent: n.clone(),
            length: len.clone(),
            target,
        })
    }

    pub fn prove_read_bound(&self, id: usize, theorem: String) -> Result<Proof> {
        let model = self.read_model(id)?;
        let conversion = model.conversion(self.0, &self.0.goals[id]);
        let Proof::Cases(steps) = conversion
            .validated()?
            .prove_cases(0)
            .context("cannot establish the Nat conversion and readA hypotheses")?
        else {
            unreachable!()
        };
        Ok(Proof::ReadBound(ReadBound {
            target: model.target,
            conversion: steps,
            theorem,
        }))
    }

    pub(super) fn verify_read_bound(&self, id: usize, proof: &ReadBound) -> Result<AxiomReport> {
        let model = self.read_model(id)?;
        ensure!(proof.target == model.target, "read operation changed");
        ensure!(
            proof.conversion.len() <= 4096,
            "index conversion proof limit exceeded"
        );
        model
            .conversion(self.0, &self.0.goals[id])
            .verify(0, &Proof::Cases(proof.conversion.clone()))
            .context("invalid readA premises or index conversion")?;
        ensure!(
            proof.theorem.len() <= 4 << 20,
            "readA evidence exceeds size limit"
        );
        let candidate = Pending::read(proof.theorem.as_bytes())?;
        let goal = statement()?;
        ensure!(
            candidate.metadata.lean.githash == goal.metadata.lean.githash
                && candidate.metadata.lean.version == goal.metadata.lean.version,
            "readA Lean toolchain mismatch, expected {}",
            goal.metadata.lean.version
        );
        let checked = goal.verify("readA", &candidate)?;
        Ok(checked.axiom_report())
    }
}

// Build the statement independently of the submitted export. The strategy
// placeholder reserves the name without adding a usable lemma or axiom.
// Pending::verify excludes readA and its dependents during replay.
fn statement() -> Result<Pending> {
    let path = |name: &str, arity| ProofPath {
        text: name.into(),
        token: 0,
        arity,
    };
    let rel = |op, a, b| vec![path(op, 2), path(a, 0), path(b, 0)];
    let claim = Claim {
        name: "readA",
        generics: vec![],
        param_sort: crate::ParameterSort::Fixed,
        implicit: vec![],
        binders: vec![
            ("i", vec![path("Nat", 0)]),
            ("n", vec![path("Nat", 0)]),
            ("lenA", vec![path("Nat", 0)]),
            ("active", rel("<", "i", "n")),
            ("ha", rel("<=", "n", "lenA")),
        ],
        conclusion: rel("<", "i", "lenA"),
        evidence: ClaimEvidence::Strategy(String::new()),
        operators: Default::default(),
        relations: Default::default(),
        functions: Default::default(),
        script_ends: vec![],
    };
    Pending::claims(&[("readA".into(), claim)])
}
