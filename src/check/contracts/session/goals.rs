//! Match proofs within one occurrence of the same host or device role.
//! The ordered prefix of SSA definitions is part of each proposition.
//! A lookup never authorizes reuse of cost, numeric or build evidence.
use super::{HashMap, Json, Proof, Unit, VecDeque, json};

pub(super) fn role(t: &Json) -> Json {
    json!([
        t["module"],
        t["function"],
        t["model"],
        t["integer"],
        t["float"],
        t["caller"],
        t["device"]["ordinal"],
        t.get("comparison").is_some(),
        t["struct"],
        t.get("record_law").is_some()
    ])
}

#[derive(Hash, Eq, PartialEq)]
struct Key<'a> {
    bindings: &'a [Json],
    kind: &'a Json,
    facts: &'a Json,
    conclusion: &'a Json,
}

fn key<'a>(conditions: &'a Json, g: &'a Json) -> Option<Key<'a>> {
    let n = usize::try_from(g.get("scope")?.as_u64()?).ok()?;
    Some(Key {
        bindings: conditions.get("bindings")?.as_array()?.get(..n)?,
        kind: g.get("kind")?,
        facts: g.get("facts")?,
        conclusion: g.get("conclusion")?,
    })
}

pub(super) fn select(unit: Unit, target: &Json) -> Result<Vec<Option<Proof>>, &'static str> {
    let old = &unit.target["conditions"];
    let new = &target["conditions"];
    let goals = old["goals"].as_array().ok_or("missing archived goals")?;
    if goals.len() != unit.proofs.len() {
        return Err("VC target or proof count mismatch");
    }
    let mut pool = HashMap::<_, VecDeque<_>>::new();
    for (g, proof) in goals.iter().zip(unit.proofs) {
        let k = key(old, g).ok_or("invalid archived goal scope")?;
        pool.entry(k).or_default().push_back((g, proof));
    }
    new["goals"]
        .as_array()
        .ok_or("missing current goals")?
        .iter()
        .map(|g| {
            let k = key(new, g).ok_or("invalid current goal scope")?;
            let matched = pool.get_mut(&k).and_then(VecDeque::pop_front);
            Ok(match matched {
                // The read-conversion digest also includes position and operation.
                Some((prior, Proof::ReadBound(_))) if prior != g => None,
                Some((_, p)) => Some(p),
                None => None,
            })
        })
        .collect()
}
