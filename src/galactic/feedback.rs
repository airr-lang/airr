//! Return diagnostic advice with the check result. The request event is the
//! durable record. Only Workers can publish progress or mark a task blocked.
use super::*;

// A valid standalone proof may use powers anywhere. Advise only about a
// public-facing premise or conclusion, never about the proof steps.
pub(super) fn power_signature(source: &str) -> Option<&str> {
    if !source.contains("pow") {
        return None;
    }
    let file = crate::parser::parse_from_line(source, 1, &Default::default(), false).ok()?;
    file.proofs.into_iter().find_map(|p| {
        let airr_proof_ir::ProofSource::Claim(claim) = p.proof else {
            return None;
        };
        claim
            .binders
            .iter()
            .flat_map(|(_, domain)| domain)
            .chain(&claim.conclusion)
            .any(|p| matches!(p.text.as_str(), "Nat.pow" | "Nat::pow"))
            .then_some(claim.name)
    })
}

fn issue(row: &Json) -> Option<(&'static str, String, &'static str)> {
    let smoke = &row["smoke"];
    if smoke["status"] == "missing_sample" {
        let calls = smoke["cases"]
            .as_array()?
            .iter()
            .filter_map(|case| case["call"].as_str())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
            .join(", ");
        return Some((
            "missing_sample",
            calls,
            "Missing lookups are recorded automatically. Keep the frozen samples. You can submit a verified draft.",
        ));
    }
    if smoke["status"] == "failed" {
        return Some((
            "sample_failed",
            "sample assertion failed".into(),
            "Inspect the failed inputs and expected values. Fix the body before submitting again.",
        ));
    }
    if smoke["status"] == "no_samples" {
        return Some((
            "no_samples",
            "no sample rows".into(),
            "No sample rows are available. Keep the frozen declaration.",
        ));
    }
    let error = row["error"].as_str()?.lines().next()?;
    // Drop the position so merely moving a failing step does not reset its count.
    let text = error
        .split_whitespace()
        .filter(|word| !word.contains(".airr:"))
        .collect::<Vec<_>>()
        .join(" ");
    let (kind, advice) = if let Some(pair) = crate::plan::brief::arithmetic_advice(&text) {
        pair
    } else if text.contains("VC reduction limit")
        || text.contains("VC expression limit")
        || text.contains("VC proof limit")
    {
        (
            "vc_limit",
            "Isolate a fact in a private proof fn. For a large executable fn, move a phase into a prefixed private fn with requires, ensures and samples after the assigned body. Keep the frozen head.",
        )
    } else if text.contains("declaration frames limit exceeded") {
        (
            "declaration_frames",
            "Split the private lemma or generalize large constants. Changing the VC step limit cannot help this kernel check.",
        )
    } else if text.contains("unknown theorem argument")
        || text.contains("missing theorem argument")
        || text.contains("expected a named lemma argument")
    {
        (
            "lemma_arguments",
            "Use the lemma's parameter names in apply. Pass a u64 value to a Nat parameter by name and omit premise proofs.",
        )
    } else if text.contains("local apply(...) cannot follow intro") {
        (
            "proof_syntax",
            "After intro(h), finish with omega(), grind() or auto(). For an integer theorem, omit intro(h) and apply directly to the implication.",
        )
    } else if text.contains("unsupported local proof tactic")
        || text.contains("unknown proof declaration u64")
        || text.contains("expected by")
        || text.contains("expected \"ensures\", got \"u64\"")
        || text.contains("expected \")\", got \"u64\"")
        || text.contains("expected ':= by")
    {
        (
            "proof_syntax",
            "Use a named local fact with := by { apply(helper, n = x) }. Append the complete proof fn with your Worker prefix and a Nat parameter for a natural number.",
        )
    } else if text.contains("linarith: omega ") {
        ("linear", crate::plan::brief::SIGNED_LINEAR)
    } else if text.contains("local linarith:") {
        (
            "linear",
            "For squares, products or equality premises, try nlinarith() in this local proof if shared imports include it.",
        )
    } else if text.split_whitespace().any(|word| word == "linarith:") {
        (
            "linear",
            "Check the supported inequalities and missing bounds. Use explicit lemmas for truncated Nat subtraction or products of variables.",
        )
    } else if text.contains("unsupported integer theorem operation Nat.pow") {
        ("apply_power", crate::plan::brief::POWER_CALL)
    } else if text.contains("Nat::pow is a proof fn term") {
        (
            "proof_symbol",
            "Nat::pow belongs in a standalone proof fn. In executable contracts use a literal or a bounded shift such as (1u64 << k) for k: u64 with k < 64.",
        )
    } else if text.contains("premise") || text.contains("requires") {
        (
            "premise",
            "Compare the caller facts with the exact requires clause. Prove the missing bound locally or report the insufficient contract.",
        )
    } else if text.contains("unknown proof")
        || text.contains("unknown variant")
        || text.contains("unknown theorem")
    {
        (
            "lemma",
            "Check the name and frozen imports. Use query lemma or append a complete private proof with your seat prefix.",
        )
    } else if text.contains("ProofError")
        || text.contains("VerificationError")
        || text.contains("cannot prove")
    {
        (
            "proof",
            "Inspect the counterexample and use query goal on the failing step. Prove a smaller fact or add a private lemma.",
        )
    } else {
        (
            "diagnostic",
            "Inspect the reported source line and the last working draft before retrying.",
        )
    };
    Some((kind, text, advice))
}

// A change to the failing goal can leave an earlier definition expanding
// in every goal. For source-mapped shifts ignore renumbered SSA variables.
fn hotspot(row: &Json) -> Option<Json> {
    let goal = &row["vc_profile"]["hottest"];
    let hot = &goal["hot_definition"];
    let term = hot["term"].as_str()?;
    if term.contains('…') || goal["function"] != row["vc_profile"]["last"]["function"] {
        return None;
    }
    let function = goal["function"].as_str()?;
    if let (Some(line), Some(column)) = (hot["line"].as_u64(), hot["column"].as_u64()) {
        let mut chars = term.chars().peekable();
        let mut normalized = String::new();
        while let Some(c) = chars.next() {
            if c == '@' {
                while chars.next_if(char::is_ascii_digit).is_some() {}
            } else {
                normalized.push(c);
            }
        }
        Some(json!([function, normalized, hot["file"], line, column]))
    } else {
        Some(json!([function, term, hot["binding"].as_u64()?]))
    }
}

// Look for two distinct loop headers at the same block depth. Ignore
// comments, strings and nested loops. This only selects diagnostic text.
fn earlier_loop(text: &str, row: &Json) -> Option<String> {
    let goal = &row["vc_profile"]["hottest"];
    let hot = &goal["hot_definition"];
    let term = hot["term"].as_str()?;
    let pos = |r: &Json| Some((r["line"].as_u64()? as usize, r["column"].as_u64()? as usize));
    let (start, end) = (pos(hot)?, pos(goal)?);
    if hot["file"] != goal["file"] || start >= end || !(term.contains("<<") || term.contains(">>"))
    {
        return None;
    }
    let mut depth = 0usize;
    let mut loops = BTreeMap::new();
    let mut first = None;
    for (at, token) in crate::plan::brief::tokens(text, &[], false) {
        let here = (at.line, at.column);
        if here > end {
            break;
        }
        match token {
            "fn" => {
                loops.clear();
                first = None;
            }
            "{" => depth += 1,
            "}" => {
                depth = depth.saturating_sub(1);
                loops.remove(&depth);
            }
            "while" | "for" | "loop" => {
                loops.insert(depth, here);
            }
            _ => {}
        }
        if here <= start {
            first = loops.keys().next_back().copied();
        }
    }
    let later = *loops.get(&first?)?;
    (later > start).then(|| format!(
        "{term} from the earlier loop at line {} keeps expanding in the loop at line {}. Extract the later loop into a prefixed private fn. Use exit equalities and input bounds as requires, then give ensures and #[plan] samples.",
        start.0, later.0
    ))
}

pub fn annotate(
    db: &Connection,
    agent: &str,
    plan: u64,
    row: &mut Json,
    text: &str,
    submit: bool,
) -> Result<()> {
    let Some((kind, reason, advice)) = issue(row) else {
        return Ok(());
    };
    if matches!(kind, "missing_sample" | "no_samples") {
        let mut feedback = json!({"kind":kind, "consecutive":1});
        if kind == "missing_sample" {
            feedback["calls"] = json!(reason);
        }
        if !submit {
            feedback["hint"] = json!(advice);
        }
        row.as_object_mut().unwrap().remove("hint");
        row["feedback"] = feedback;
        return Ok(());
    }
    let previous: Option<String> = db
        .query_row(
            "SELECT t.value FROM events e, json_each(e.detail,'$.targets') t
         WHERE e.agent=? AND e.method IN ('check','test','submit') AND e.status!='submitted'
           AND json_extract(e.detail,'$.plan_version')=? AND json_extract(t.value,'$.task_id')=?
         ORDER BY e.seq DESC LIMIT 1",
            params![agent, i64::try_from(plan)?, model::field(row, "task_id")?],
            |r| r.get(0),
        )
        .optional()?;
    let prior: Json = previous
        .as_deref()
        .map(serde_json::from_str)
        .transpose()?
        .unwrap_or_default();
    let same_hotspot = if kind == "vc_limit" && prior["feedback"]["kind"] == kind {
        hotspot(row).zip(hotspot(&prior)).map(|(a, b)| a == b)
    } else {
        None
    };
    let repeated = same_hotspot
        .unwrap_or_else(|| issue(&prior).is_some_and(|(k, r, _)| k == kind && r == reason));
    let count = if repeated {
        prior["feedback"]["consecutive"].as_u64().unwrap_or(1) + 1
    } else {
        1
    };
    let mut feedback = json!({"kind":kind,"consecutive":count,"hint":advice});
    if kind == "lemma" {
        // The general compiler can suggest imports, but a Worker cannot edit them.
        row["hint"] = json!(advice);
    }
    if count > 1 {
        feedback["repeated"] = json!(true);
        feedback["next"] = json!(
            "Change approach. If the frozen contract is insufficient, send progress blocked with the goal, evidence and required change. Continue other tasks."
        );
    }
    if same_hotspot == Some(true) {
        feedback["repeated_hotspot"] = json!(true);
        if let Some(hint) = earlier_loop(text, row) {
            feedback["hint"] = json!(hint);
            feedback.as_object_mut().unwrap().remove("next");
            row.as_object_mut().unwrap().remove("hint");
        }
    }
    row["feedback"] = feedback;
    Ok(())
}
