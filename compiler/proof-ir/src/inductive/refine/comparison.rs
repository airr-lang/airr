//! Recover the comparison type after tactics have changed the goal. Only
//! the type crosses back into module resolution. Locals and metavariables
//! stay in the current attempt and never become source expressions.
use super::*;

#[derive(Debug)]
pub struct ComparisonRequest {
    pub token: usize,
    pub domain: Vec<ProofPath>,
}

impl std::fmt::Display for ComparisonRequest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("comparison instance requires module resolution")
    }
}
impl std::error::Error for ComparisonRequest {}

impl Attempt<'_> {
    pub(super) fn request_comparison(
        &mut self,
        want: Id,
        locals: &[Id],
        marker: &ProofPath,
        theorem: &str,
    ) -> Result<()> {
        // For eq_of_beq the carrier is in the equality itself. In the
        // other direction the left side is a binary comparison on it.
        // In Eq::symm and Eq::trans the Eq constant itself can still be
        // waiting for its universe. Only its arguments guide this lookup.
        if let Some((f, rhs)) = self.application(want)?
            && let Some((predicate, lhs)) = self.application(f)?
            && let Some((eq, carrier)) = self.application(predicate)?
            && (self.named_leaf(eq, "Eq")? || self.is_hole(eq)?)
        {
            let ty = if marker.text == ProofPath::EQUALITY_DOMAIN {
                carrier
            } else if marker.text == ProofPath::HASH_DOMAIN {
                // Only request the key type. The kernel still checks the
                // selected hash operation on both sides against the goal.
                let Some((_, key)) = self.application(lhs)? else {
                    bail!(Mismatch(format!("expected a hash equality for {theorem}")))
                };
                self.infer(key, locals, &mut vec![], 0)?
            } else if self.named_leaf(carrier, "Bool")?
                && (self.named_leaf(rhs, "Bool.true")? || self.named_leaf(rhs, "Bool.false")?)
                && let Some((partial, _)) = self.application(lhs)?
                && let Some((_, left)) = self.application(partial)?
            {
                self.infer(left, locals, &mut vec![], 0)?
            } else {
                bail!(Mismatch(format!(
                    "expected a boolean comparison goal for {theorem}"
                )))
            };
            let mut request = ComparisonRequest {
                token: marker.token,
                domain: vec![],
            };
            self.comparison_domain(ty, &mut request, 0)?;
            bail!(request)
        }
        bail!(Mismatch(format!("expected an equality goal for {theorem}")))
    }

    fn comparison_domain(
        &mut self,
        ty: Id,
        request: &mut ComparisonRequest,
        depth: usize,
    ) -> Result<()> {
        ensure!(
            depth < APPLICATION_DEPTH,
            "comparison type nesting limit exceeded"
        );
        self.tick()?;
        let ty = self.root(ty)?;
        let part = |name: &str, arity| ProofPath {
            text: name.into(),
            token: request.token,
            arity,
        };
        if let Some((f, arg)) = self.application(ty)? {
            if let Some((prod, first)) = self.application(f)?
                && self.named_leaf(prod, "Prod")?
            {
                request.domain.push(part(ProofPath::PRODUCT, 2));
                self.comparison_domain(first, request, depth + 1)?;
            } else if self.named_leaf(f, "List")? {
                request.domain.push(part(ProofPath::LIST, 1));
            } else if self.named_leaf(f, "Option")? {
                request.domain.push(part(ProofPath::OPTION, 1));
            } else {
                bail!(Mismatch(format!(
                    "unsupported comparison type {}",
                    self.describe(ty)
                )))
            }
            return self.comparison_domain(arg, request, depth + 1);
        }
        if let Part::Local(i) = self.parts[ty]
            && let Some((name, _)) = self.locals.get_index(i)
            && matches!(self.b.exprs[self.telescope[i].1.0], Expr::Sort(_))
        {
            request.domain.push(part(name, 0));
            return Ok(());
        }
        for name in ["Nat", "Bool", "Int", "Real", "UInt64"] {
            if self.named_leaf(ty, name)? {
                request.domain.push(part(name, 0));
                return Ok(());
            }
        }
        bail!(Mismatch(format!(
            "cannot infer comparison type {}",
            self.describe(ty)
        )))
    }
}
