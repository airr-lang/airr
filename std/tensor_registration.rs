//! An operator is a value. Adding an implementation creates a new set of
//! choices, so two libraries can specialize a reference graph independently.
use super::{Derivative, Error, Graph, NumericRule, Spec};
use std::sync::Arc;

#[derive(Clone)]
pub(super) struct Registration {
    name: Arc<str>,
    source: &'static str,
    variants: Vec<Graph>,
    derivatives: Vec<(Derivative, usize, Graph)>,
    row_shards: Vec<(i64, Graph)>,
}

impl Graph {
    /// The reference determines the public signature and remains the source
    /// for shape inference and stablehlo(). No backend is loaded here.
    pub fn register(&self, name: &str) -> Result<Self, Error> {
        if self.registration.is_some() {
            return Err(Error::Backend(
                "expected an unregistered reference graph".into(),
            ));
        }
        if name
            .split('.')
            .any(|part| part.is_empty() || !part.chars().all(|c| c == '_' || c.is_alphanumeric()))
        {
            return Err(Error::Backend(format!("invalid operator name {name:?}")));
        }
        Ok(self.tagged(name.into(), "forward"))
    }

    fn tagged(&self, name: Arc<str>, source: &'static str) -> Self {
        let mut graph = self.clone();
        graph.registration = Some(Arc::new(Registration {
            name,
            source,
            variants: vec![],
            derivatives: vec![],
            row_shards: vec![],
        }));
        graph
    }

    /// Check the entire positional signature, including unused inputs.
    /// Equivalence of the computations is the operator author's responsibility.
    pub fn with_implementation(&self, backend: &str, graph: &Graph) -> Result<Self, Error> {
        let Some(op) = &self.registration else {
            return Err(Error::Backend(
                "ops.implementation requires ops.register".into(),
            ));
        };
        let name = &op.name;
        let target = match backend {
            "cpu" => "cpu",
            "xla" => "xla",
            "tensor_ir" => "tensor_ir",
            _ => {
                return Err(Error::Backend(format!(
                    "{name}: unknown implementation backend {backend:?}"
                )));
            }
        };
        if graph.registration.is_some() {
            return Err(Error::Backend(format!(
                "{name}: expected an unregistered implementation graph"
            )));
        }
        if op.find(target).is_some() {
            return Err(Error::Backend(format!(
                "{name}: duplicate {target} implementation"
            )));
        }
        if self.inputs != graph.inputs {
            return Err(Error::Shape(format!(
                "{name}: {target} expects {} inputs, reference expects {}",
                graph.inputs, self.inputs
            )));
        }
        for i in 0..self.inputs {
            if self.specs[i] != graph.specs[i] {
                return Err(Error::Shape(format!(
                    "{name}: {target} input {i} has shape {:?}, expected {:?}",
                    graph.specs[i].shape(),
                    self.specs[i].shape()
                )));
            }
        }
        if self.output() != graph.output() {
            return Err(Error::Shape(format!(
                "{name}: {target} output has shape {:?}, expected {:?}",
                graph.output().shape(),
                self.output().shape()
            )));
        }
        let mut updated = self.clone();
        let registration = Arc::make_mut(updated.registration.as_mut().unwrap());
        registration
            .variants
            .push(graph.tagged(op.name.clone(), target));
        Ok(updated)
    }

    /// Specialize one positional derivative. Its graph can have a separate
    /// set of backend implementations and must match the reference signature.
    pub fn with_derivative(
        &self,
        mode: Derivative,
        input: i64,
        rule: &Graph,
    ) -> Result<Self, Error> {
        let Some(op) = &self.registration else {
            return Err(Error::Backend(
                "custom derivative requires ops.register".into(),
            ));
        };
        let index = self.diff_input(input)?;
        let (expected, output) = self.diff_signature(mode, index);
        if expected.len() != rule.inputs
            || expected.iter().copied().ne(&rule.specs[..rule.inputs])
            || output != rule.output()
        {
            return Err(Error::Shape(format!(
                "{}: {mode:?} input {index} expects shapes {:?} -> {:?}, received {:?} -> {:?}",
                op.name,
                expected.iter().map(|s| s.shape()).collect::<Vec<_>>(),
                output.shape(),
                rule.specs[..rule.inputs]
                    .iter()
                    .map(|s| s.shape())
                    .collect::<Vec<_>>(),
                rule.output().shape()
            )));
        }
        if op.rule(mode, index).is_some() {
            return Err(Error::Backend(format!(
                "{}: duplicate {mode:?} for input {index}",
                op.name
            )));
        }
        let mut updated = self.clone();
        Arc::make_mut(updated.registration.as_mut().unwrap())
            .derivatives
            .push((mode, index, rule.clone()));
        Ok(updated)
    }

    pub fn derivative(&self, mode: Derivative, input: i64) -> Result<Self, Error> {
        let index = self.diff_input(input)?;
        let Some(op) = &self.registration else {
            return self.differentiate(mode, index);
        };
        let name: Arc<str> = format!("{}.{mode:?}.{index}", op.name).into();
        if let Some(rule) = op.rule(mode, index) {
            return Ok(if rule.registration.is_some() {
                rule.clone()
            } else {
                rule.tagged(name, "custom")
            });
        }
        // Differentiate the mathematical reference, never a backend override.
        Ok(self.differentiate(mode, index)?.tagged(name, "derived"))
    }

    pub(super) fn selected(&self, backend: &str) -> &Graph {
        self.registration
            .as_ref()
            .and_then(|op| op.find(backend))
            .unwrap_or(self)
    }

    fn row_signature(&self, parts: i64) -> Result<(Spec, Spec), Error> {
        let mut x = self.specs[0].shape().to_vec();
        let mut y = self.output().shape().to_vec();
        if parts <= 0 || x.is_empty() || x[0] % parts != 0 {
            return Err(Error::Shape(self.describe(format!(
                "cannot split axis 0 of {x:?} into {parts} equal parts"
            ))));
        }
        if x.first() != y.first() {
            return Err(Error::Shape(
                self.describe("output must preserve the input row axis".into()),
            ));
        }
        x[0] /= parts;
        y[0] /= parts;
        Ok((Spec::new(&x)?, Spec::new(&y)?))
    }

    /// An explicit local operator owns its own derivative and backend rules.
    pub fn with_row_shard(&self, parts: i64, local: &Graph) -> Result<Self, Error> {
        let Some(op) = &self.registration else {
            return Err(Error::Backend(
                "custom sharding requires ops.register".into(),
            ));
        };
        let (x, y) = self.row_signature(parts)?;
        if self.inputs != local.inputs
            || local.specs[0] != x
            || self.specs[1..self.inputs] != local.specs[1..local.inputs]
            || local.output() != &y
        {
            return Err(Error::Shape(format!(
                "{}: local graph must map {:?} to {:?} with remaining inputs replicated",
                op.name,
                x.shape(),
                y.shape()
            )));
        }
        if op.row_shards.iter().any(|(n, _)| *n == parts) {
            return Err(Error::Backend(format!(
                "{}: duplicate row rule for {parts} parts",
                op.name
            )));
        }
        let mut updated = self.clone();
        Arc::make_mut(updated.registration.as_mut().unwrap())
            .row_shards
            .push((parts, local.clone()));
        Ok(updated)
    }

    /// Generate a single local signature shared by all equal row shards.
    /// Input zero is partitioned. Other inputs are replicated in full.
    pub fn shard_rows(&self, parts: i64) -> Result<Self, Error> {
        let (x, y) = self.row_signature(parts)?;
        if let Some(op) = &self.registration {
            let name: Arc<str> = format!("{}.rows.{parts}", op.name).into();
            if let Some((_, local)) = op.row_shards.iter().find(|(n, _)| *n == parts) {
                return Ok(if local.registration.is_some() {
                    local.clone()
                } else {
                    local.tagged(name, "custom")
                });
            }
            if !op.derivatives.is_empty() {
                return Err(Error::Backend(format!(
                    "{}: provide a local operator for custom derivatives",
                    op.name
                )));
            }
            let mut local = self.local_rows(&x, &y)?.tagged(name, "derived");
            for variant in &op.variants {
                let backend = variant.registration.as_ref().unwrap().source;
                local = local.with_implementation(backend, &variant.local_rows(&x, &y)?)?;
            }
            Ok(local)
        } else {
            self.local_rows(&x, &y)
        }
    }

    /// Partition the contraction of X[M,K] @ W[K,N]. The result is a
    /// partial sum. Nonlinearities and bias belong after the reduction.
    pub fn shard_k(&self, parts: i64, rank: i64) -> Result<Self, Error> {
        if self.inputs != 2
            || self.result != 2
            || !matches!(&*self.nodes, [node] if matches!(node.op.numeric, NumericRule::Matmul)
                && *node.inputs == [0, 1])
        {
            return Err(Error::Backend(
                self.describe(
                    "shard_k requires just X %*% W, add bias and activation after summing partials"
                        .into(),
                ),
            ));
        }
        if let Some(op) = &self.registration
            && (!op.derivatives.is_empty() || !op.variants.is_empty())
        {
            return Err(Error::Backend(self.describe(
                "apply custom implementations and derivatives to the local K shard".into(),
            )));
        }
        let x = self.specs[0].shape();
        let w = self.specs[1].shape();
        let k = x[1];
        if parts <= 0 || parts > k || !(0..parts).contains(&rank) {
            return Err(Error::Shape(self.describe(format!(
                "cannot split K={k} into {parts} nonempty parts at rank {rank}"
            ))));
        }
        // Give each of the last K % parts ranks one extra element.
        let base = k / parts;
        let short = parts - k % parts;
        let start = base * rank + (rank - short).max(0);
        let len = base + i64::from(rank >= short);
        let lhs = Spec::new(&[x[0], len])?;
        let rhs = Spec::new(&[len, w[1]])?;
        let local = Self::specialize(&[&lhs, &rhs], self.nodes.clone(), self.result)?;
        Ok(match &self.registration {
            Some(op) => local.tagged(
                format!("{}.k.{start}.{}", op.name, start + len).into(),
                "derived",
            ),
            None => local,
        })
    }

    fn local_rows(&self, x: &Spec, y: &Spec) -> Result<Self, Error> {
        let mut rows = vec![false; self.inputs];
        rows[0] = true;
        for (i, node) in self.nodes.iter().enumerate() {
            let dependent = node.inputs.iter().any(|&v| rows[v]);
            let rank = self.specs[self.inputs + i].ndim();
            let preserves = match node.op.numeric {
                NumericRule::Matmul => !rows[node.inputs[1]],
                NumericRule::Relu | NumericRule::SubtractScalar(_) => true,
                NumericRule::Add | NumericRule::Multiply => node.inputs.iter().all(|&v| {
                    let spec = &self.specs[v];
                    if rows[v] {
                        spec.ndim() == rank
                    } else {
                        spec.ndim() < rank || spec.shape().first() == Some(&1)
                    }
                }),
                _ => false,
            };
            if dependent && !preserves {
                return Err(Error::Backend(self.describe(format!(
                    "{}: {} cannot preserve row shards",
                    node.location, node.op.name
                ))));
            }
            rows.push(dependent);
        }
        let mut args: Vec<_> = self.specs[..self.inputs].iter().collect();
        args[0] = x;
        let local = Graph::new(&args, &self.nodes(), self.result)?;
        if !rows[self.result] || local.output() != y {
            return Err(Error::Shape(
                self.describe("result is not row sharded".into()),
            ));
        }
        Ok(local)
    }

    pub(super) fn describe(&self, text: String) -> String {
        match &self.registration {
            Some(op) => format!("operator={} implementation={} {text}", op.name, op.source),
            None => text,
        }
    }
}

impl Registration {
    fn rule(&self, mode: Derivative, index: usize) -> Option<&Graph> {
        self.derivatives
            .iter()
            .find(|(kind, i, _)| *kind == mode && *i == index)
            .map(|(_, _, graph)| graph)
    }

    fn find(&self, target: &str) -> Option<&Graph> {
        self.variants
            .iter()
            .find(|g| g.registration.as_ref().is_some_and(|r| r.source == target))
    }
}
