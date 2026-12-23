//! Order duality is a source transformation. Both claims go through normal
//! name resolution, refinement and kernel checking with their own instances.
use super::*;
use std::collections::BTreeMap;

impl<'a> Claim<'a> {
    pub fn to_dual(&self, name: &'a str, pairs: &BTreeMap<&str, &str>) -> Result<Self> {
        ensure!(name != self.name, "to_dual requires a different name");
        let mut dual = self.clone();
        dual.name = name;
        let mut order = false;
        let mut locals = IndexSet::new();
        for (key, domain) in &mut dual.binders {
            if let Some(class) = domain[0].imported_class() {
                let other = match class {
                    "SemilatticeSup" => "SemilatticeInf",
                    "SemilatticeInf" => "SemilatticeSup",
                    "OrderTop" => "OrderBot",
                    "OrderBot" => "OrderTop",
                    "LE" | "LT" | "Preorder" | "PartialOrder" | "Lattice" => class,
                    _ => anyhow::bail!("unsupported to_dual instance {class}"),
                };
                domain[0].text = format!("#class:{other}");
                order = true;
            } else if !matches!(domain.as_slice(), [t] if self.generics.contains(&t.text.as_str()))
            {
                dual_term(domain, &locals, pairs, false, 0)?;
            }
            locals.insert(*key);
        }
        ensure!(order, "to_dual requires an order instance");
        dual_term(&mut dual.conclusion, &locals, pairs, false, 0)?;
        match &mut dual.evidence {
            ClaimEvidence::Term(term) => dual_term(term, &locals, pairs, true, 0)?,
            ClaimEvidence::Steps(branches) => {
                for branch in branches {
                    let mut locals = locals.clone();
                    for call in branch {
                        match (&mut call.kind, call.action.text.as_str()) {
                            (StepKind::Let(name, ty), "have") => {
                                dual_term(ty, &locals, pairs, false, 0)?;
                                dual_term(&mut call.arguments, &locals, pairs, true, 0)?;
                                locals.insert(name.as_str());
                            }
                            (StepKind::Intro(names), "intro") => {
                                locals.extend(names.iter().map(|(name, _)| name.as_str()));
                            }
                            (StepKind::Call, "lattice") if call.arguments.is_empty() => {}
                            (StepKind::Call, "exact" | "apply" | "rw" | "simp_only")
                            | (StepKind::Rewrite { occ: None, .. }, "rw") => {
                                let mut args = call.arguments.as_mut_slice();
                                while !args.is_empty() {
                                    let len = ProofPath::term_len(args)?;
                                    let (term, tail) = args.split_at_mut(len);
                                    dual_term(term, &locals, pairs, true, 0)?;
                                    args = tail;
                                }
                            }
                            _ => anyhow::bail!("unsupported to_dual step {}", call.action.text),
                        }
                    }
                }
            }
            _ => anyhow::bail!("to_dual requires an explicit proof"),
        }
        Ok(dual)
    }
}

// Prefix operands can be whole expressions. Reverse the operands of an
// inequality and the links of a transitivity proof, never the arguments
// of a meet or join. Refuse unknown heads instead of guessing their dual.
fn dual_term(
    terms: &mut [ProofPath],
    locals: &IndexSet<&str>,
    pairs: &BTreeMap<&str, &str>,
    proof: bool,
    depth: usize,
) -> Result<()> {
    ensure!(depth < 64, "to_dual nesting limit exceeded");
    let (head, args) = terms.split_first_mut().context("missing to_dual term")?;
    let text = head.text.as_str();
    if locals.contains(text) {
        ensure!(
            head.arity == 0 && args.is_empty(),
            "unsupported to_dual application {text}"
        );
        return Ok(());
    }
    if proof && (text == ".symm" || pairs.contains_key(text)) {
        if let Some(other) = pairs.get(text) {
            head.text = (*other).into();
        }
        let mut rest = args;
        for _ in 0..head.arity {
            let n = ProofPath::term_len(rest)?;
            let (arg, tail) = rest.split_at_mut(n);
            dual_term(arg, locals, pairs, true, depth + 1)?;
            rest = tail;
        }
        ensure!(rest.is_empty(), "unexpected to_dual arguments");
        return Ok(());
    }
    if proof && head.arity == 3 {
        let field = match text {
            "SemilatticeSup::le_sup_left" => "SemilatticeInf::inf_le_left",
            "SemilatticeSup::le_sup_right" => "SemilatticeInf::inf_le_right",
            "SemilatticeInf::inf_le_left" => "SemilatticeSup::le_sup_left",
            "SemilatticeInf::inf_le_right" => "SemilatticeSup::le_sup_right",
            _ => anyhow::bail!("unsupported to_dual projection {text}"),
        };
        ensure!(
            args.len() == 3
                && args
                    .iter()
                    .all(|arg| arg.arity == 0 && locals.contains(arg.text.as_str())),
            "expected three local arguments to {text}"
        );
        head.text = field.into();
        return Ok(());
    }
    let (other, swap) = match (proof, text, head.arity) {
        (false, "<=" | "<", 2) => (text, true),
        (false, "==" | "&&" | "||" | ProofPath::IFF | ProofPath::IMPLIES, 2) => (text, false),
        (false, "⊔", 2) => ("⊓", false),
        (false, "⊓", 2) => ("⊔", false),
        (false, "⊤", 0) => ("⊥", false),
        (false, "⊥", 0) => ("⊤", false),
        (false, ProofPath::FALSE, 0) => (text, false),
        (true, "le_trans" | "le_antisymm", 2) => (text, true),
        (true, "le_rfl" | "and_assoc" | "And::intro" | "Iff::intro", 0) => (text, false),
        (true, "And::left" | "And::right" | "Eq::symm" | "Iff::symm", 1) => (text, false),
        (true, "And::intro" | "Eq::trans" | "Iff::trans", 2) => (text, false),
        (true, "eq_comm" | "sup_le_inf" | "inf_le_sup", 0) => (text, false),
        (true, "lt_iff_ne", 0 | 1) => ("lt_iff_ne_prime", false),
        (true, "lt_iff_ne_prime", 0 | 1) => ("lt_iff_ne", false),
        (true, "ge_iff_eq", 0 | 1) => ("ge_iff_eq_prime", false),
        (true, "ge_iff_eq_prime", 0 | 1) => ("ge_iff_eq", false),
        (true, "left_eq_sup", 0) => ("left_eq_inf", false),
        (true, "right_eq_sup", 0) => ("right_eq_inf", false),
        (true, "inf_idem", 0 | 1) => ("sup_idem", false),
        (true, "sup_idem", 0 | 1) => ("inf_idem", false),
        (true, "sup_le_sup", 2) => ("inf_le_inf", false),
        (true, "inf_le_inf", 2) => ("sup_le_sup", false),
        (true, "sup_le_iff", 0) => ("le_inf_iff", false),
        (true, "le_inf_iff", 0) => ("sup_le_iff", false),
        (true, "bot_le", 0) => ("le_top", false),
        (true, "le_top", 0) => ("bot_le", false),
        (true, "eq_bot_iff", 0) => ("eq_top_iff", false),
        (true, "eq_top_iff", 0) => ("eq_bot_iff", false),
        (true, "le_bot_iff", 0) => ("top_le_iff", false),
        (true, "top_le_iff", 0) => ("le_bot_iff", false),
        (true, "sup_of_le_left", 1) => ("inf_of_le_left", false),
        (true, "sup_of_le_right", 1) => ("inf_of_le_right", false),
        (true, "inf_of_le_left", 1) => ("sup_of_le_left", false),
        (true, "inf_of_le_right", 1) => ("sup_of_le_right", false),
        (true, "eq_of_forall_ge_iff", 0 | 1) => ("eq_of_forall_le_iff", false),
        (true, "eq_of_forall_le_iff", 0 | 1) => ("eq_of_forall_ge_iff", false),
        (true, "SemilatticeSup::toPartialOrder", 1) => ("SemilatticeInf::toPartialOrder", false),
        (true, "SemilatticeInf::toPartialOrder", 1) => ("SemilatticeSup::toPartialOrder", false),
        (true, "Iff::mp" | "Iff::mpr", 2) => (text, false),
        (true, "lt_of_lt_of_le", 2) => ("lt_of_le_of_lt", true),
        (true, "lt_of_le_of_lt", 2) => ("lt_of_lt_of_le", true),
        (true, "le_sup_left", 0) => ("inf_le_left", false),
        (true, "le_sup_right", 0) => ("inf_le_right", false),
        (true, "inf_le_left", 0) => ("le_sup_left", false),
        (true, "inf_le_right", 0) => ("le_sup_right", false),
        (true, "sup_le", 0 | 2) => ("le_inf", false),
        (true, "le_inf", 0 | 2) => ("sup_le", false),
        _ => anyhow::bail!("unsupported to_dual term {text}"),
    };
    if other != text {
        head.text = other.into();
    }
    if head.arity == 0 {
        ensure!(args.is_empty(), "unexpected to_dual arguments");
    } else if head.arity == 1 {
        dual_term(args, locals, pairs, proof, depth + 1)?;
    } else {
        let n = ProofPath::term_len(args)?;
        let (left, right) = args.split_at_mut(n);
        dual_term(left, locals, pairs, proof, depth + 1)?;
        dual_term(right, locals, pairs, proof, depth + 1)?;
        if swap {
            args.rotate_left(n);
        }
    }
    Ok(())
}
