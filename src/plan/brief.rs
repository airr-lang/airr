//! Compact views of conditional checks. Keep verification and cycle detection
//! on the complete report, and select proof facts from the actual diagnostic.
use crate::diagnostic::{Diagnostic, Position};
use crate::parser::{self, Kind};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::ops::Range;

/// Match a frozen preview and its draft in lexical order. The preview
/// includes only owned declarations, the draft excludes progress metadata.
pub(crate) fn tokens<'a>(
    source: &'a str,
    ranges: &'a [Range<usize>],
    inside: bool,
) -> impl Iterator<Item = (Position, &'a str)> {
    let mut ranges = ranges.iter().peekable();
    parser::spans(source, 1)
        .filter(|t| !matches!(t.kind, Kind::End | Kind::Newline))
        .filter(move |t| {
            while ranges.peek().is_some_and(|r| r.end <= t.range.start) {
                ranges.next();
            }
            ranges.peek().is_some_and(|r| r.contains(&t.range.start)) == inside
        })
        .map(|t| (t.pos, &source[t.range]))
}

fn short(text: &str, limit: usize) -> String {
    match text.char_indices().nth(limit) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text.to_owned(),
    }
}

fn implicit_bound(fact: &str) -> bool {
    let Some((lhs, rhs)) = fact
        .strip_prefix("0 <= ")
        .and_then(|s| s.split_once(" && "))
    else {
        return false;
    };
    rhs.split_once(" <= ").is_some_and(|(name, max)| {
        name == lhs && matches!(max, "255" | "65535" | "4294967295" | "18446744073709551615")
    })
}

pub(crate) fn state(state: &mut Value) {
    let Some(object) = state.as_object_mut() else {
        return;
    };
    let mut abridged = false;
    for (key, count, width) in [
        ("goals", 3, 380),
        ("facts", 8, 140),
        ("suggestions", 3, 180),
    ] {
        let Some(items) = object.get_mut(key).and_then(Value::as_array_mut) else {
            continue;
        };
        let original = items.len();
        if key == "facts" && original > count {
            let explicit = |v: &Value| !v.as_str().is_some_and(implicit_bound);
            if items.iter().any(explicit) {
                items.retain(explicit);
            }
            if items.len() > count {
                // Keep initial hypotheses and the most recent derived facts.
                items.drain(5..items.len() - 3);
            }
        }
        items.truncate(count);
        abridged |= items.len() != original;
        for item in items {
            if let Some(text) = item.as_str() {
                let clipped = short(text, width);
                abridged |= clipped != text;
                *item = Value::String(clipped);
            }
        }
    }
    if let Some(locals) = object.get_mut("locals").and_then(Value::as_array_mut) {
        abridged |= locals.len() > 8;
        locals.truncate(8);
    }
    if abridged {
        object.insert("abridged".into(), json!(true));
    }
}

pub(crate) fn source_line(report: &mut Value, source: &str, line: usize) {
    if let Some(text) = line.checked_sub(1).and_then(|i| source.lines().nth(i)) {
        report["source"] = json!(short(text.trim(), 260));
    }
}

// Keep the plan preview, scratch compiler and Worker advice consistent.
pub(crate) fn arithmetic_advice(text: &str) -> Option<(&'static str, &'static str)> {
    if text.contains("integer literal outside i64 and u64 ranges") {
        Some((
            "integer_literal",
            "In a mathematical contract write 2^64 as (1u64 << 32) * (1u64 << 32). Neither that product nor 1u64 << 64 fits executable u64 arithmetic.",
        ))
    } else if text.contains("incompatible integer widths")
        || text.contains("does not accept [i64, u64]")
        || text.contains("does not accept [u64, i64]")
        || text.contains("incompatible logical types:")
            && text.contains("u64")
            && text.contains("i64")
    {
        Some((
            "integer_width",
            "Give integer literals the operand's type, including inner products and shifts. For u64 use 8u64 - n, 2u64 * x or (1u64 << 32).",
        ))
    } else if text.contains("coefficient overflow")
        || text.contains("coefficient exceeds")
        || text.contains("exceeds the coefficient limit")
    {
        Some((
            "coefficient_limit",
            "Keep the large scale symbolic in a proof fn (e.g. k: Nat). Prove the smaller bounds separately, then apply the lemma with k = scale.",
        ))
    } else if text.contains("does not match the local goal") {
        Some((
            "lemma_conclusion",
            "Check the first difference, factor order, casts and strict bounds. State the instantiated conclusion first, then prove any algebraic rewrite separately.",
        ))
    } else if text.contains("unsupported integer theorem operation False") {
        Some((
            "apply_false",
            "Keep the contradiction inside a proof fn. Give local apply a comparison or !P as the conclusion.",
        ))
    } else {
        None
    }
}

pub(crate) fn message(report: &mut Value, message: &str) -> String {
    let mut lines = message.lines();
    let first = lines.next().unwrap_or_default();
    if let Some(example) = lines
        .map(str::trim)
        .find(|line| line.starts_with("counterexample:"))
    {
        report["counterexample"] = json!(short(example, 360));
    }
    if let Some((_, hint)) = arithmetic_advice(first) {
        report["hint"] = json!(hint);
    } else if first.contains("VC reduction limit")
        || first.contains("VC expression limit")
        || first.contains("VC proof limit")
    {
        report["hint"] = if first.contains("nesting depth") {
            json!(
                "Shorten nested expressions and chains of substitutions. Prove a compact identity in a separate lemma."
            )
        } else {
            json!(
                "Reduce case splits and repeated expansions. Use an early return or apply a small lemma before expanding the next case."
            )
        };
    } else if first.contains("expected a named lemma argument")
        || first.contains("unknown theorem argument")
        || first.contains("missing theorem argument")
    {
        report["hint"] =
            json!("Use named arguments, e.g. apply(bound, n = x, k = 1). Omit premise proofs.");
    } else if first.contains("duplicate proof binding") || first.contains("duplicate local proof") {
        report["hint"] =
            json!("Give each fact a fresh name, e.g. positive2: 0 < n := by { auto() }.");
    } else if first.contains("unsupported local proof tactic")
        || first.contains("expected by")
        || first.contains("expected ':= by")
    {
        report["hint"] = json!(
            "Inside fn use proof { bound: n <= m := by { auto() } }. Try omega(), grind() or apply(bound_lemma, n = x). Move rw, exact or simp_only into a separate proof fn ... by { ... }."
        );
    } else if first.contains("unknown proof declaration u64")
        || first.contains("expected \"ensures\", got \"u64\"")
        || first.contains("expected \")\", got \"u64\"")
    {
        report["hint"] = json!(
            "For a natural-number lemma use proof fn helper(n: Nat) ensures n == n by { exact(Eq::refl(n)) }. Apply it to a u64 value with apply(helper, n = x)."
        );
    } else if first.contains("cannot prove shift count") {
        report["hint"] = json!(
            "Prove the count is nonnegative and below the bit width before shifting. For a count a + b - c, establish c <= a + b in an earlier requires clause or guard."
        );
    } else if first.contains("sample literal") {
        report["hint"] =
            json!("Write literal input and output values, e.g. #[plan(0 => 0, 4 => 2)].");
    } else if first.contains("linarith: omega ") {
        report["hint"] = json!(SIGNED_LINEAR);
    } else if first.contains("local linarith:") {
        report["hint"] = json!(
            "Use linarith() for linear inequalities. For squares, products or equality premises import use airr_math::tactic::nlinarith and try by { nlinarith() } in the same proof block."
        );
    } else if first.split_whitespace().any(|word| word == "linarith:") {
        if let Some((_, hint)) = first.split_once(". Try ") {
            report["hint"] = json!(short(hint, 350));
        }
    } else if first.contains("unsupported integer theorem operation Nat.pow") {
        report["hint"] = json!(POWER_CALL);
    } else if first.contains("Nat::pow is a proof fn term") {
        report["hint"] = json!(
            "Nat::pow is a proof fn term. In executable contracts or invariants use 256u64 for 2^8 or (1u64 << k) for 2^k after proving 0 <= k and k < 64."
        );
    } else if first.contains("unknown variant") || first.contains("unknown proof") {
        report["hint"] = json!(
            "Find the declaration and its export path with airr query search. Import the lemma explicitly before calling it."
        );
    }
    short(first.split(". --vc=z3").next().unwrap_or_default(), 350)
}

pub(crate) const SIGNED_LINEAR: &str = "Check signs and strict bounds. Int subtraction can give a negative result. For products of variables use ring() for identities or nlinarith() for bounds if imported.";

pub(crate) const POWER_CALL: &str = "Local apply cannot translate Nat::pow in premises or conclusions. Pass a divisor d and scale k as Nat parameters. Prove dnext == k*d and any shift bounds in the caller. Check a minimal fn using apply alongside the lemma.";

pub(crate) fn failure(report: &mut Value, e: Diagnostic, label: &str, source: &str) -> String {
    let file = e.file.as_deref().unwrap_or(label);
    report["file"] = json!(file);
    report["line"] = json!(e.pos.line);
    report["column"] = json!(e.pos.column);
    if file == label {
        source_line(report, source, e.pos.line);
    }
    if let Some(proof) = e.details.and_then(|d| d.proof_state) {
        report["proof_state"] = json!(proof);
        state(&mut report["proof_state"]);
    }
    let text = message(report, &e.message);
    format!("{}  {file}:{}:{}  {text}", e.kind, e.pos.line, e.pos.column)
}

pub(super) fn compact(report: &mut Value) {
    if let Some(nodes) = report.get_mut("nodes").and_then(Value::as_array_mut) {
        let mut counts = BTreeMap::new();
        nodes.retain(|node| {
            *counts
                .entry(node["status"].as_str().unwrap().to_owned())
                .or_insert(0) += 1;
            node["status"] != "locally_checked"
        });
        let single = nodes.len() == 1;
        for node in nodes {
            node.as_object_mut().unwrap().retain(|key, _| {
                matches!(
                    key.as_str(),
                    "name"
                        | "kind"
                        | "status"
                        | "direct_callers"
                        | "file"
                        | "line"
                        | "column"
                        | "source"
                        | "error"
                        | "counterexample"
                        | "hint"
                ) || (single && key == "proof_state")
            });
        }
        report["counts"] = json!(counts);
    } else if let Some(smoke) = report.get_mut("smoke") {
        if let Some(cases) = smoke.get_mut("cases").and_then(Value::as_array_mut) {
            cases.retain(|case| case["status"] != "passed");
        }
        if smoke["status"] == "not_run" {
            report.as_object_mut().unwrap().remove("smoke");
        } else if smoke["status"] == "missing_sample" {
            report["hint"] =
                json!("Add the missing peer input to its #[plan] rows, then repeat --smoke.");
        }
    }
}
