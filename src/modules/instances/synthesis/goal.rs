//! Match only comparison lemmas whose operands are determined by the
//! conclusion. Proof premises must still be supplied or left to apply.
use super::{Algebra, Carrier, Instances, comparison, hashing, key_methods};
use airr_proof_ir::{Claim, ProofPath};

pub(super) fn same(a: &[ProofPath], b: &[ProofPath]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|(x, y)| x.text == y.text && x.arity == y.arity)
}

fn take<'a>(input: &mut &'a [ProofPath]) -> Option<&'a [ProofPath]> {
    let (term, tail) = input.split_at(ProofPath::term_len(input).ok()?);
    *input = tail;
    Some(term)
}

struct Pattern<'a> {
    left: &'a str,
    right: &'a str,
    result: &'a ProofPath,
    operands: usize,
}

fn pattern<'a>(target: &'a Claim<'_>, method: &str) -> Option<Pattern<'a>> {
    let [eq, op, a, b, result] = &target.conclusion[..] else {
        return None;
    };
    let [ty] = &target.generics[..] else {
        return None;
    };
    if eq.text != "=="
        || op.arity != 2
        || op.text != format!("{ty}::{method}")
        || !matches!(result.text.as_str(), "Bool::true" | "Bool::false")
    {
        return None;
    }
    let operands = 1 + usize::from(a.text != b.text);
    let params = target.binders.get(1..=operands)?;
    if !params
        .iter()
        .all(|(_, d)| matches!(&d[..], [t] if t.arity == 0 && t.text == *ty))
        || ![a, b]
            .iter()
            .all(|p| params.iter().any(|(name, _)| p.text == *name))
    {
        return None;
    }
    Some(Pattern {
        left: &a.text,
        right: &b.text,
        result,
        operands,
    })
}

// Accept x == y or hash(x) == hash(y) when the same two operands occur
// in the premise. The proof of the premise remains a separate argument.
fn equality_law(target: &Claim<'_>, test: Option<&str>, hash: Option<&str>) -> bool {
    let [ty] = &target.generics[..] else {
        return false;
    };
    let [_, (x, a), (y, b), (_, premise)] = &target.binders[..] else {
        return false;
    };
    let (eq, left, right) = match (&target.conclusion[..], hash) {
        ([eq, left, right], None) => (eq, left, right),
        ([eq, f, left, g, right], Some(hash))
            if f.arity == 1
                && g.arity == 1
                && f.text == format!("{ty}::{hash}")
                && f.text == g.text =>
        {
            (eq, left, right)
        }
        _ => return false,
    };
    let (relation, first, second) = match (&premise[..], test) {
        ([relation, first, second], None) => (relation, first, second),
        ([relation, op, first, second, result], Some(method))
            if op.arity == 2
                && op.text == format!("{ty}::{method}")
                && result.text == "Bool::true" =>
        {
            (relation, first, second)
        }
        _ => return false,
    };
    [a, b]
        .iter()
        .all(|domain| matches!(&domain[..], [t] if t.arity == 0 && t.text == *ty))
        && eq.text == "=="
        && left.text == *x
        && right.text == *y
        && relation.text == "=="
        && first.text == *x
        && second.text == *y
}

impl Instances<'_> {
    // When the source goal is no longer current, the refiner must supply
    // the carrier. Never reinterpret explicit type arguments as data.
    pub(in crate::modules::instances) fn omitted_operands(
        &self,
        target: &Claim<'_>,
        shape: &Algebra<'_, '_>,
        arity: usize,
        first: Option<&[ProofPath]>,
        source_goal: bool,
    ) -> Option<(usize, &'static str)> {
        let (n, marker) = if hashing(shape) {
            if !equality_law(target, None, Some(shape.methods[0].name)) {
                return None;
            }
            (2, ProofPath::HASH_DOMAIN)
        } else if let Some((method, hash)) = key_methods(shape) {
            if !equality_law(target, Some(method), Some(hash)) {
                return None;
            }
            (2, ProofPath::HASH_DOMAIN)
        } else if equality_law(target, comparison(shape), None) {
            (2, ProofPath::EQUALITY_DOMAIN)
        } else if source_goal {
            return None;
        } else {
            (
                pattern(target, comparison(shape)?)?.operands,
                ProofPath::COMPARISON_DOMAIN,
            )
        };
        let premises = &target.binders[n + 1..];
        if first.is_some_and(|p| self.explicit_type(p))
            || !premises
                .iter()
                .all(|(_, t)| t.first().is_some_and(ProofPath::is_formula))
        {
            return None;
        }
        if arity == 0 || arity == premises.len() {
            Some((n, marker))
        } else if (n..=n + premises.len()).contains(&arity) {
            // A branch-local argument or empty constructor may lack a
            // source type. Keep it and infer only the instance.
            Some((0, marker))
        } else {
            None
        }
    }

    // Match T::compare(a,b) == true (or false). A repeated variable
    // must match both operands. Only data variables may be synthesized.
    pub(in crate::modules::instances) fn comparison_goal<'a>(
        &self,
        target: &Claim<'_>,
        method: &str,
        goal: &'a [ProofPath],
        arity: usize,
        first: Option<&[ProofPath]>,
    ) -> Option<(Carrier, Vec<&'a [ProofPath]>)> {
        let pattern = pattern(target, method)?;
        let [actual_eq, actual_op, inputs @ ..] = goal else {
            return None;
        };
        if actual_eq.text != "==" {
            return None;
        }
        let mut args = inputs;
        // Skip the method arguments, keeping the complete prefix for
        // cases where neither operand determines the type.
        let n = match (actual_op.text.as_str(), actual_op.arity) {
            ("List::beq" | "Option::beq", 3) => 1,
            ("Prod::beq", 4) => 2,
            (_, 2) if actual_op.text.contains("::") => 0,
            _ => return None,
        };
        for _ in 0..n {
            take(&mut args)?;
        }
        let elements = &inputs[..inputs.len() - args.len()];
        let left = take(&mut args)?;
        let right = take(&mut args)?;
        if !same(args, std::slice::from_ref(pattern.result))
            || (pattern.left == pattern.right && !same(left, right))
        {
            return None;
        }
        let mut values: Vec<_> = target.binders[1..=pattern.operands]
            .iter()
            .map(|(name, _)| if *name == pattern.left { left } else { right })
            .collect();
        if arity != 0 {
            let supplied = first?;
            if self.explicit_type(supplied) {
                return None;
            }
            let first = supplied.first()?;
            if matches!(
                first.text.as_str(),
                "Option::none" | "Option::some" | "List::nil" | "List::cons" | ProofPath::PAIR
            ) {
                // Keep supplied values. Only their element type is missing.
                values.clear();
            } else {
                // In beq_of_eq(h) the operands are omitted, but h is not.
                // Never reinterpret an explicit type as a proof argument.
                let premises = &target.binders[1 + values.len()..];
                if arity != premises.len()
                    || !premises
                        .iter()
                        .all(|(_, ty)| ty.first().is_some_and(ProofPath::is_formula))
                    || first.is_domain_marker()
                {
                    return None;
                }
            }
        }
        let carrier = self
            .operand_type(left, 0)
            .or_else(|| self.operand_type(right, 0))
            .or_else(|| comparison_domain(actual_op, elements, 0))?;
        Some((carrier, values))
    }
}

// Both values can be empty, e.g. Option::beq(Nat::beq, none, none).
fn comparison_domain(
    head: &ProofPath,
    mut elements: &[ProofPath],
    depth: usize,
) -> Option<Carrier> {
    if depth > super::MAX_DEPTH {
        return None;
    }
    let arity = head.arity.checked_sub(if depth == 0 { 2 } else { 0 })?;
    let family = match (head.text.as_str(), arity) {
        ("List::beq", 1) => "List",
        ("Option::beq", 1) => "Option",
        ("Prod::beq", 2) => "Prod",
        ("Nat::beq", 0) => "Nat",
        ("Bool::beq", 0) => "Bool",
        ("UInt64::beq", 0) => "UInt64",
        _ => return None,
    };
    let mut children = vec![];
    for _ in 0..arity {
        let (method, rest) = take(&mut elements)?.split_first()?;
        children.push(comparison_domain(method, rest, depth + 1)?);
    }
    elements
        .is_empty()
        .then(|| Carrier::applied(family, children))
}
