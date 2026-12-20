//! Recover arithmetic operations from the equations of a registered proof.
//! This is elaboration only. The resulting application must still supply
//! evidence of the entire conjunction for exactly these operations.
use super::{
    Access, Algebra, Expr, Function, Instances, Trait, operation_signature, part, telescope,
};
use airr_proof_ir::{ClaimEvidence, ProofPath, ProofSource};
use anyhow::{Context, Result, bail, ensure};
use std::collections::HashMap;

// A derived operation has no independent field in the proof. Only direct
// calls that use each parameter exactly once can reorder the arguments.
#[derive(Clone, Copy)]
pub(super) struct Forward<'a> {
    pub target: &'a str,
    pub arity: usize,
    pub flip: bool,
}

impl<'a> Forward<'a> {
    pub fn check(tr: &Trait<'a>, f: &Function<'a>) -> Result<Self> {
        let signature = operation_signature(f)?;
        let bad = || {
            anyhow::anyhow!(
                "expected {}::{} to forward its parameters to a static operation",
                tr.name,
                f.name
            )
        };
        let [stmt] = f.body.as_slice() else {
            return Err(bad());
        };
        ensure!(
            stmt.binding.is_none()
                && stmt.pattern.is_none()
                && stmt.destination.is_empty()
                && !stmt.reference
                && stmt.annotation.is_none(),
            bad()
        );
        let [
            (Expr::Callee { dotted: false, .. }, _),
            args @ ..,
            (
                Expr::Call {
                    name,
                    dotted: false,
                    arguments,
                    types,
                    ..
                },
                _,
            ),
        ] = stmt.expression.as_slice()
        else {
            return Err(bad());
        };
        let arity = signature.inputs.len();
        ensure!(
            types.is_empty()
                && arguments.len() == arity
                && args.len() == 2 * arity
                && arguments
                    .iter()
                    .all(|arg| arg.label.is_none() && arg.access == Access::Read),
            bad()
        );
        let name = name.strip_prefix("Self::").ok_or_else(bad)?;
        let op = tr
            .methods
            .iter()
            .find(|m| !m.provided && m.function.name == name)
            .ok_or_else(bad)?;
        let expected = operation_signature(&op.function)?;
        ensure!(expected.inputs.len() == arity, bad());
        ensure!(
            signature.output == expected.output,
            "wrong return type for {name} in {}",
            f.name
        );
        let mut params: HashMap<_, _> = f
            .parameters
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name, i))
            .collect();
        let mut flip = false;
        for (i, pair) in args.chunks_exact(2).enumerate() {
            let [(Expr::Name(n), _), (Expr::ArgumentValue(1), _)] = pair else {
                return Err(bad());
            };
            let j = params.remove(n.as_str()).ok_or_else(bad)?;
            ensure!(
                signature.inputs[j] == expected.inputs[i],
                "wrong argument type for {name} in {}",
                f.name
            );
            flip |= i != j;
        }
        Ok(Self {
            target: op.function.name,
            arity,
            flip,
        })
    }
}

// Index the flat prefix tree once. Nested products and conjunctions must
// neither recurse on the Rust stack nor rescan all of their subterms.
fn forest(terms: &[ProofPath]) -> Result<(Vec<usize>, Vec<Vec<usize>>)> {
    let mut roots = vec![];
    let mut children = vec![vec![]; terms.len()];
    for (i, term) in terms.iter().enumerate().rev() {
        for _ in 0..term.arity {
            children[i].push(roots.pop().context("missing argument in instance law")?);
        }
        roots.push(i);
    }
    Ok((roots, children))
}

impl Instances<'_> {
    // Each argument of a proof step is a separate prefix tree. Reorder whole
    // subtrees so that nested calls, binders and source positions stay intact.
    pub(crate) fn expand_operations(&self, terms: &mut Vec<ProofPath>) -> Result<()> {
        if self.forwards.is_empty() || !terms.iter().any(|p| self.forwards.contains_key(&p.text)) {
            return Ok(());
        }
        let (mut todo, mut children) = forest(terms)?;
        let mut nodes = std::mem::take(terms);
        while let Some(i) = todo.pop() {
            let head = &nodes[i];
            if let Some(forward) = self.forwards.get(&head.text) {
                let (owner, _) = head
                    .text
                    .split_once("::")
                    .context("missing operation owner")?;
                let token = head.token;
                let target = format!("{owner}::{}", forward.target);
                ensure!(head.arity <= forward.arity, "wrong arity for {}", head.text);
                // A reference used as a function needs a closure for each
                // missing argument. The generated names cannot be written in AirR.
                for j in head.arity..forward.arity {
                    let name = format!("#arg{i}_{j}");
                    terms.push(ProofPath::closure(&name, token));
                    children[i].push(nodes.len());
                    nodes.push(part(&name, 0, token));
                    children.push(vec![]);
                }
                if forward.flip {
                    children[i].reverse();
                }
                terms.push(part(&target, forward.arity, token));
            } else {
                terms.push(head.clone());
            }
            todo.extend(children[i].iter().rev());
        }
        Ok(())
    }
}

fn children(terms: &[ProofPath]) -> Result<Vec<Vec<usize>>> {
    let (roots, children) = forest(terms)?;
    ensure!(roots.len() == 1, "expected a single instance proposition");
    Ok(children)
}

pub(super) fn infer(
    shape: &Algebra<'_, '_>,
    carrier: &str,
    proof: &ProofSource<'_>,
    token: usize,
    out: &mut Vec<ProofPath>,
) -> Result<()> {
    let ProofSource::Claim(claim) = proof else {
        bail!("expected a closed proof of the instance laws")
    };
    ensure!(
        claim.generics.is_empty()
            && claim.binders.is_empty()
            && !matches!(claim.evidence, ClaimEvidence::Axiom),
        "expected a closed proof of the instance laws"
    );
    let mut fields = telescope(shape, "#self", &[part(carrier, 0, token)], token)?;
    let (_, laws) = fields.pop().context("missing instance laws")?;
    let mut variables = HashMap::new();
    let mut operations = HashMap::new();
    let terms = &claim.conclusion;
    let pattern = children(&laws)?;
    let mut actual = children(terms)?;
    let mut pending = vec![(0, 0)];
    while let Some((i, j)) = pending.pop() {
        let (p, v) = (&laws[i], &terms[j]);
        let inputs = &pattern[i];
        let args = &mut actual[j];
        ensure!(
            p.arity == v.arity,
            "wrong arity for {}",
            p.text.trim_start_matches("#self::")
        );
        if p.is_quantifier() {
            let domain = &laws[inputs[1]].text;
            ensure!(p.text == v.text, "expected a quantified instance law");
            let actual_domain = &terms[args[1]].text;
            ensure!(
                actual_domain == domain,
                "expected instance law parameter of type {domain}, got {actual_domain}"
            );
            // telescope qualifies each variable by law, so names from two
            // different equations cannot capture one another.
            variables.insert(laws[inputs[0]].text.as_str(), terms[args[0]].text.as_str());
            pending.push((inputs[2], args[2]));
            continue;
        }
        if let Some(&var) = variables.get(p.text.as_str()) {
            ensure!(var == v.text, "wrong variable in instance law");
        } else if let Some(name) = p.text.strip_prefix("#self::") {
            ensure!(
                matches!(
                    (carrier, v.text.as_str(), v.arity),
                    (_, "+" | "*", 2)
                        | ("Nat", "Nat::pow", 2)
                        | ("Nat", "Nat::succ", 1)
                        | ("Nat", "Nat::zero", 0)
                        | ("Int", "Int::pow", 2)
                        | ("Real", "Real::pow", 2)
                ) || (v.arity == 0 && v.text.bytes().all(|b| b.is_ascii_digit())),
                "unsupported {carrier} operation {} for {name}",
                v.text
            );
            // Determine argument order from the bound variables at the
            // first occurrence, e.g. npow(0, x) corresponds to Nat::pow(x, 0).
            let (op, flip) = operations.entry(name).or_insert_with(|| {
                let flip = inputs.len() == 2
                    && inputs.iter().zip(args.iter()).any(|(&x, &y)| {
                        variables
                            .get(laws[x].text.as_str())
                            .is_some_and(|&var| var != terms[y].text)
                    });
                (v, flip)
            });
            ensure!(op.text == v.text, "inconsistent operation {name}");
            if *flip {
                args.reverse();
            }
        } else {
            ensure!(p.text == v.text, "expected {} in instance law", p.text);
        }
        pending.extend(inputs.iter().copied().zip(args.iter().copied()).rev());
    }
    for method in &shape.methods {
        let name = method.name;
        let &(op, flip) = operations
            .get(name)
            .with_context(|| format!("no law determines operation {name}"))?;
        // These names cannot be written by a caller.
        let mut names = ["#lhs", "#rhs"];
        let params = &mut names[..op.arity];
        for arg in params.iter() {
            out.push(ProofPath::closure(arg, token));
        }
        out.push(part(&op.text, op.arity, token));
        if flip {
            params.reverse();
        }
        out.extend(params.iter().map(|name| part(name, 0, token)));
    }
    Ok(())
}
