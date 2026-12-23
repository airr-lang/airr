//! Resolve infix operations and natural numerals to ordinary locals.
//! Concrete arithmetic keeps its existing built-in operations.
use super::*;
use sets::Binding;
use std::borrow::Cow;
use std::collections::BTreeMap;

// For each symbol and carrier, store a projected operation and its
// instance argument in prefix form. None denotes ambiguous witnesses.
pub(super) type NativeOperators = BTreeMap<&'static str, BTreeMap<usize, Option<Vec<ProofPath>>>>;

pub(super) fn local_type(
    name: &str,
    locals: &IndexMap<String, usize>,
    telescope: &[(NameId, ExprId)],
    scope: &[Binding<'_>],
) -> Option<(usize, ExprId)> {
    if let Some((i, Some((_, ty)))) = scope
        .iter()
        .enumerate()
        .rev()
        .find(|(_, entry)| entry.is_some_and(|(key, _)| key == name))
    {
        return Some((locals.len() + i, *ty));
    }
    let &i = locals.get(name)?;
    Some((i, telescope[i].1))
}

impl Builder {
    // The result of f(x) determines the carrier of f(x) * y.
    // The result type is stored under the arguments of f and all the binders
    // preceding f, including anonymous implications in the current formula.
    pub(super) fn local_result(
        &self,
        head: &ProofPath,
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        scope: &[Binding<'_>],
    ) -> Option<(usize, ExprId)> {
        let (slot, mut ty) = local_type(&head.text, locals, telescope, scope)?;
        for _ in 0..head.arity {
            let Expr::Forall(binder) = &self.exprs[ty.0] else {
                return None;
            };
            ty = binder.body;
        }
        Some((slot + head.arity, ty))
    }

    fn parameter(&self, depth: usize, ty: ExprId) -> Option<usize> {
        let Expr::BVar(index) = self.exprs[ty.0] else {
            return None;
        };
        depth
            .checked_sub(1)?
            .checked_sub(usize::try_from(index).ok()?)
    }

    // Find a typed operand of an equality, sum or product. A function
    // contributes its result type. Its arguments can have unrelated types,
    // e.g. the Nat exponent in 1 * M::npow(0, x).
    pub(super) fn operand_parameter(
        &self,
        args: &[ProofPath],
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        scope: &[Binding<'_>],
    ) -> Option<usize> {
        let mut remaining = 2usize;
        let mut negated = false;
        let mut only_zero = true;
        let mut inverted = false;
        let mut divided = false;
        let mut only_one = true;
        for head in args {
            match ProofPath::operator_key(&head.text) {
                "#pow" => {
                    // The exponent never determines the carrier. With a
                    // single power operation even pow(1, n) fixes it.
                    if let Some(slot) = self.unique_carrier("#pow") {
                        return Some(slot);
                    }
                }
                "*" | "+" | "-" | "/" | "⊓" | "⊔" => {
                    remaining += 1;
                    divided |= head.text == "/";
                }
                "#neg" => negated = true,
                "inv" if head.arity == 1 && self.native_operators.contains_key("inv") => {
                    inverted = true
                }
                "0" => {
                    only_one = false;
                    remaining -= 1;
                }
                "1" | "⊤" | "⊥" | ProofPath::CAST_LITERAL => {
                    only_zero = false;
                    only_one &= head.text == "1";
                    remaining -= 1;
                }
                _ => {
                    let (depth, ty) = self.local_result(head, locals, telescope, scope)?;
                    return self.parameter(depth, ty);
                }
            }
            if remaining == 0 {
                // In -0 == 0 there is no typed operand. A typed operand
                // (including an Int) always takes precedence over this case.
                if only_zero
                    && negated
                    && let Some(slot) = self.unique_carrier("#neg")
                    && self.unique_carrier("0") == Some(slot)
                {
                    return Some(slot);
                }
                // inv(1) and 1 / 1 need the same witness as the unit.
                if only_one
                    && (inverted || divided)
                    && let Some(slot) = self.unique_carrier("1")
                    && (!inverted || self.unique_carrier("inv") == Some(slot))
                    && (!divided || self.unique_carrier("/") == Some(slot))
                {
                    return Some(slot);
                }
                break;
            }
        }
        None
    }

    pub(super) fn unique_carrier(&self, symbol: &str) -> Option<usize> {
        let ops = self.native_operators.get(symbol)?;
        (ops.len() == 1).then(|| *ops.keys().next().unwrap())
    }

    pub(super) fn operator_for(&self, symbol: &str, slot: Option<usize>) -> Result<Option<&str>> {
        let Some(op) = self.operators.get(symbol) else {
            return Ok(None);
        };
        match slot.and_then(|i| op.choices.get(i)) {
            Some(Ok(name)) => Ok(Some(name)),
            Some(Err(message)) => anyhow::bail!("{message}"),
            None if op.nat_shadowed => anyhow::bail!("claim requires the standard Nat family"),
            None => Ok(None),
        }
    }

    pub(super) fn projected_operator(
        &self,
        symbol: &str,
        slot: Option<usize>,
    ) -> Result<Option<&[ProofPath]>> {
        let Some(prefix) = self
            .native_operators
            .get(symbol)
            .and_then(|ops| slot.and_then(|i| ops.get(&i)))
        else {
            return Ok(None);
        };
        ensure!(
            prefix.is_some()
                && self
                    .operators
                    .get(symbol)
                    .is_none_or(|op| !matches!(slot.and_then(|i| op.choices.get(i)), Some(Ok(_)))),
            "ambiguous instance for {}, use an explicit projection",
            symbol.trim_start_matches('#')
        );
        Ok(prefix.as_deref())
    }

    pub(super) fn resolve_operators<'a>(
        &self,
        atom: &'a [ProofPath],
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        scope: &[Binding<'_>],
    ) -> Result<Cow<'a, [ProofPath]>> {
        if self.operators.is_empty() && self.native_operators.is_empty() {
            return Ok(Cow::Borrowed(atom));
        }
        // Propagate the type through each homogeneous expression once.
        // Operand(None) keeps concrete arithmetic and untyped literals intact.
        #[derive(Clone, Copy)]
        enum Input {
            Infer,
            Operand(Option<usize>),
        }
        let mut out = None;
        let mut inputs = Vec::new();
        for (i, term) in atom.iter().enumerate() {
            let input = inputs.pop().unwrap_or(Input::Infer);
            let symbol = term.text.as_str();
            let slot = if symbol == "#smul" && term.arity == 2 {
                let scalar = self
                    .unique_carrier(symbol)
                    .or_else(|| self.operand_parameter(&atom[i + 1..], locals, telescope, scope))
                    .context("expected a unique scalar action")?;
                inputs.extend([Input::Infer, Input::Operand(Some(scalar))]);
                Some(scalar)
            } else if symbol == "#pow" && term.arity == 2 {
                let base = match input {
                    Input::Operand(Some(slot)) => Some(slot),
                    _ => self.unique_carrier(symbol).or_else(|| {
                        self.operand_parameter(&atom[i + 1..], locals, telescope, scope)
                    }),
                };
                inputs.extend([Input::Operand(None), Input::Operand(base)]);
                // The refiner reverses the arguments for NPow.npow.
                None
            } else if (matches!(
                symbol,
                "==" | "<=" | "<" | "*" | "+" | "-" | "/" | "⊓" | "⊔"
            ) && term.arity == 2)
                || (symbol == "#neg" && term.arity == 1)
                || (symbol == "inv" && term.arity == 1 && self.native_operators.contains_key("inv"))
            {
                let slot = match input {
                    Input::Infer => {
                        self.operand_parameter(&atom[i + 1..], locals, telescope, scope)
                    }
                    Input::Operand(slot) => slot,
                };
                inputs.extend(std::iter::repeat_n(Input::Operand(slot), term.arity));
                slot
            } else {
                if term.arity > 0 {
                    ensure!(term.arity <= atom.len() - i - 1, "missing argument");
                    let mut signature = local_type(symbol, locals, telescope, scope);
                    let start = inputs.len();
                    for _ in 0..term.arity {
                        let mut arg = Input::Infer;
                        if let Some((depth, ty)) = signature
                            && let Expr::Forall(binder) = &self.exprs[ty.0]
                        {
                            arg = Input::Operand(self.parameter(depth, binder.domain));
                            signature = Some((depth + 1, binder.body));
                        }
                        inputs.push(arg);
                    }
                    inputs[start..].reverse();
                }
                match input {
                    Input::Operand(slot) => slot,
                    Input::Infer => None,
                }
            };
            let key = ProofPath::operator_key(symbol);
            if let Some(prefix) = self.projected_operator(key, slot)? {
                ensure!(
                    term.arity + 1 == prefix[0].arity,
                    "invalid arity for {symbol}"
                );
                out.get_or_insert_with(|| atom[..i].to_vec())
                    .extend_from_slice(prefix);
            } else if let Some(name) = self.operator_for(key, slot)? {
                let terms = out.get_or_insert_with(|| atom[..i].to_vec());
                if key == ProofPath::CAST_LITERAL {
                    ensure!(term.arity == 0, "cannot apply a literal");
                    terms.push(ProofPath {
                        text: name.to_owned(),
                        token: term.token,
                        arity: 1,
                    });
                    terms.push(term.clone());
                } else {
                    terms.push(ProofPath {
                        text: name.to_owned(),
                        ..*term
                    });
                }
            } else if let Some(terms) = &mut out {
                terms.push(term.clone());
            }
        }
        Ok(out.map_or(Cow::Borrowed(atom), Cow::Owned))
    }
}
