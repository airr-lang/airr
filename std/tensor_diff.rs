//! First-order derivatives of pure, fixed-shape f32 graphs. A derivative
//! is another checked graph, before partitioning or backend selection.
use super::super::{ADD, EXPAND_TO, MATMUL, MULTIPLY, REDUCE_TO, RELU_GRAD, TRANSPOSE};
use super::{Error, Graph, NumericRule, Operation, Operator, Spec};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Derivative {
    /// Primals, then the selected input tangent -> output tangent.
    Jvp,
    /// Primals, then the output cotangent -> selected input cotangent.
    Vjp,
    /// The caller also supplies the matching forward output before the seed.
    SavedVjp,
}

struct Builder {
    inputs: usize,
    ops: Vec<Operation>,
}

impl Builder {
    fn emit(&mut self, op: &'static Operator, args: &[usize], location: &'static str) -> usize {
        let id = self.inputs + self.ops.len();
        self.ops.push(Operation {
            op,
            inputs: args.into(),
            location,
        });
        id
    }

    // Only keep primals needed by this derivative. In particular a saved
    // ReLU output replaces its preactivation, including all its producers.
    fn finish(mut self, specs: &[&Spec], result: usize) -> Result<Graph, Error> {
        let mut live = vec![false; self.inputs + self.ops.len()];
        live[result] = true;
        for (i, op) in self.ops.iter().enumerate().rev() {
            if live[self.inputs + i] {
                for &id in &op.inputs {
                    live[id] = true;
                }
            }
        }
        let mut remap: Vec<_> = (0..live.len()).collect();
        let mut nodes = Vec::new();
        for (i, node) in self.ops.iter_mut().enumerate() {
            if live[self.inputs + i] {
                for id in &mut node.inputs {
                    *id = remap[*id];
                }
                remap[self.inputs + i] = self.inputs + nodes.len();
                nodes.push(node.view());
            }
        }
        Graph::new(specs, &nodes, remap[result])
    }
}

impl Graph {
    pub(super) fn diff_input(&self, input: i64) -> Result<usize, Error> {
        usize::try_from(input)
            .ok()
            .filter(|&i| i < self.inputs)
            .ok_or_else(|| {
                Error::Shape(self.describe(format!(
                    "derivative input {input} outside 0..{}",
                    self.inputs
                )))
            })
    }

    pub(super) fn diff_signature(&self, mode: Derivative, input: usize) -> (Vec<&Spec>, &Spec) {
        let mut args: Vec<_> = self.specs[..self.inputs].iter().collect();
        let selected = args[input];
        if mode == Derivative::Jvp {
            args.push(selected);
            (args, self.output())
        } else {
            if mode == Derivative::SavedVjp {
                args.push(self.output());
            }
            args.push(self.output());
            (args, selected)
        }
    }

    pub(super) fn differentiate(&self, mode: Derivative, input: usize) -> Result<Self, Error> {
        let (specs, output) = self.diff_signature(mode, input);
        let seed = specs.len() - 1;
        let mut build = Builder {
            inputs: specs.len(),
            ops: Vec::new(),
        };
        let mut primal: Vec<usize> = (0..self.inputs).collect();
        let mut active = vec![false; self.specs.len()];
        active[input] = true;
        for (i, node) in self.nodes.iter().enumerate() {
            let args = node.inputs.iter().map(|&id| primal[id]).collect::<Vec<_>>();
            primal.push(build.emit(node.op, &args, node.location));
            active[self.inputs + i] = node.inputs.iter().any(|&id| active[id]);
        }
        if !active[self.result] {
            return Err(Error::Shape(self.describe(format!(
                "{mode:?}: output does not depend on input {input}"
            ))));
        }
        if mode == Derivative::SavedVjp
            && (self.result < self.inputs
                || self.nodes[self.result - self.inputs].op.numeric != NumericRule::Relu)
        {
            return Err(Error::Backend(self.describe(
                "SavedVjp requires a final ReLU or a custom rule".into(),
            )));
        }
        let mut grad = vec![None; self.specs.len()];
        let forward = mode == Derivative::Jvp;
        grad[if forward { input } else { self.result }] = Some(seed);
        for step in 0..self.nodes.len() {
            let i = if forward {
                step
            } else {
                self.nodes.len() - 1 - step
            };
            let y = self.inputs + i;
            let n = &self.nodes[i];
            if !active[y] || (!forward && grad[y].is_none()) {
                continue;
            }
            // Visit each edge, including both occurrences in x * x.
            for (slot, &x) in n.inputs.iter().enumerate() {
                if !active[x] {
                    continue;
                }
                let (from, to) = if forward { (x, y) } else { (y, x) };
                let g = grad[from].expect("active derivative edge");
                let mut emit = |op, args: &[usize]| build.emit(op, args, n.location);
                let mut term = match n.op.numeric {
                    NumericRule::Add | NumericRule::SubtractScalar(_) => g,
                    NumericRule::Relu => {
                        let mask = if mode == Derivative::SavedVjp && y == self.result {
                            self.inputs
                        } else {
                            primal[x]
                        };
                        emit(&RELU_GRAD, &[mask, g])
                    }
                    NumericRule::Multiply => emit(&MULTIPLY, &[g, primal[n.inputs[1 - slot]]]),
                    NumericRule::Matmul => {
                        let mut other = primal[n.inputs[1 - slot]];
                        if !forward {
                            other = emit(&TRANSPOSE, &[other]);
                        }
                        let args = if slot == 0 { [g, other] } else { [other, g] };
                        emit(&MATMUL, &args)
                    }
                    _ => {
                        return Err(Error::Backend(self.describe(format!(
                            "{}: no {mode:?} rule for {}",
                            n.location, n.op.name
                        ))));
                    }
                };
                if self.specs[x] != self.specs[y] {
                    if forward && n.op.numeric == NumericRule::Add {
                        term = emit(&EXPAND_TO, &[term, primal[y]]);
                    } else if !forward
                        && matches!(n.op.numeric, NumericRule::Add | NumericRule::Multiply)
                    {
                        term = emit(&REDUCE_TO, &[term, primal[x]]);
                    }
                }
                grad[to] = Some(match grad[to] {
                    None => term,
                    Some(previous) => emit(&ADD, &[previous, term]),
                });
            }
        }
        let result = grad[if forward { self.result } else { input }].expect("connected derivative");
        let derivative = build.finish(&specs, result)?;
        if derivative.output() != output {
            return Err(Error::Shape(
                self.describe(format!("{mode:?} produced an invalid shape")),
            ));
        }
        Ok(derivative)
    }
}
