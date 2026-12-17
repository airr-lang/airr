//! Optional computation rules, after normal admission. The reference
//! signatures and bodies come from Lean 4.37.0-rc2 with
//! leanexport Init -- Nat.ble Nat.pow Nat.beq Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.gcd Nat.shiftLeft
//! They are templates only. Never import a constant or proof from them.
use super::*;
use std::sync::OnceLock;

// Private helpers can contain numeric components. Preserve the name
// structure even when the input also contains lookalike string names.
fn lookup(env: &Pending, target: &Pending, n: NameId) -> Option<NameId> {
    let part = match env.name(n) {
        Name::Anonymous => return Some(NameId(0)),
        Name::Num(pre, i) => Name::Num(lookup(env, target, *pre)?, *i),
        Name::Str(pre, s) => Name::Str(lookup(env, target, *pre)?, s.clone()),
    };
    target.names.get_index_of(&part).map(NameId)
}

pub(crate) fn standard(target: &Pending, op: &str) -> bool {
    static MODEL: OnceLock<Pending> = OnceLock::new();
    let env =
        MODEL.get_or_init(|| Pending::read(include_bytes!("natural.ndjson").as_slice()).unwrap());
    // Follow the bounded template, never grow a closure from untrusted input.
    let mut ids = HashMap::new();
    let mut todo = vec![env.find(op).unwrap().name];
    while let Some(n) = todo.pop() {
        if ids.contains_key(&n) {
            continue;
        }
        let Some(d) = lookup(env, target, n).and_then(|id| target.declaration(id)) else {
            return false;
        };
        ids.insert(n, d.name);
        if let Some(g) = env.group(n) {
            todo.extend(g.members().copied());
        }
        for e in env.declarations[&n].roots() {
            todo.extend(env.constants(e));
        }
    }
    for (&a, &b) in &ids {
        let x = &env.declarations[&a];
        let y = &target.declarations[&b];
        if !structure::FieldTemplate::exact(env, x, target, y, &ids) {
            return false;
        }
        // Ordinary group validation has already checked the metadata,
        // telescope, positivity and rules. Also pin the order and owners.
        let same = match (&x.kind, &y.kind) {
            (Kind::Theorem { .. }, Kind::Theorem { .. }) => true,
            (
                Kind::Definition { .. },
                Kind::Definition {
                    safety: Safety::Safe,
                    ..
                },
            ) => true,
            (
                Kind::Inductive {
                    num_params: p,
                    num_indices: r,
                    ..
                },
                Kind::Inductive {
                    num_params: q,
                    num_indices: s,
                    ..
                },
            ) => {
                let Some(actual) = target.group(b) else {
                    return false;
                };
                p == q
                    && r == s
                    && env
                        .group(a)
                        .unwrap()
                        .members()
                        .map(|n| ids[n])
                        .eq(actual.members().copied())
            }
            (
                Kind::Constructor {
                    induct: f,
                    index: i,
                    num_fields: n,
                    ..
                },
                Kind::Constructor {
                    induct: g,
                    index: j,
                    num_fields: m,
                    ..
                },
            ) => ids[f] == *g && i == j && n == m,
            (Kind::Recursor { rules: r, k, .. }, Kind::Recursor { rules: s, k: l, .. }) => {
                k == l
                    && r.iter()
                        .zip(s)
                        .all(|(a, b)| ids[&a.ctor] == b.ctor && a.num_fields == b.num_fields)
            }
            _ => false,
        };
        if !same {
            return false;
        }
    }
    true
}

impl Session<'_, '_> {
    pub(super) fn natural_operation(
        &mut self,
        d: &Declaration,
        ty: i64,
        body: i64,
    ) -> Result<cpu::Term> {
        let ordinary = match &d.kind {
            Kind::Definition { hints, .. } if self.shared.is_some() && body >= 0 => {
                // Hints only order delta steps. Even an opaque hint on a safe
                // definition must leave its body available for full conversion.
                let rank = match hints {
                    crate::Hints::Opaque => 0,
                    crate::Hints::Regular(height) => i64::from(*height) + 1,
                    crate::Hints::Abbrev => i64::from(u32::MAX) + 2,
                };
                cpu::definition(ty, body, rank)
            }
            _ => cpu::global(ty, body),
        };
        // The per-root checker remains the reference for the old cost model.
        if self.shared.is_none() || body < 0 || !d.level_params.is_empty() {
            return Ok(ordinary);
        }
        let Name::Str(pre, s) = self.env.name(d.name) else {
            return Ok(ordinary);
        };
        let name = match s.as_ref() {
            "ble" => "Nat.ble",
            "beq" => "Nat.beq",
            "pow" => "Nat.pow",
            "add" => "Nat.add",
            "sub" => "Nat.sub",
            "mul" => "Nat.mul",
            "div" => "Nat.div",
            "mod" => "Nat.mod",
            "gcd" => "Nat.gcd",
            "shiftLeft" => "Nat.shiftLeft",
            _ => return Ok(ordinary),
        };
        if !matches!(self.env.name(*pre),Name::Str(NameId(0),text) if text.as_ref()=="Nat")
            || !standard(self.env, name)
        {
            return Ok(ordinary);
        }
        let lookup = |name| {
            self.env
                .find(name)
                .and_then(|d| self.instances.get(&(d.name, vec![])))
                .map(|entry| entry.0)
        };
        let (Some(zero), Some(succ)) = (lookup("Nat.zero"), lookup("Nat.succ")) else {
            return Ok(ordinary);
        };
        let answers = if name == "Nat.ble" || name == "Nat.beq" {
            let (Some(no), Some(yes)) = (lookup("Bool.false"), lookup("Bool.true")) else {
                return Ok(ordinary);
            };
            // Return the checked Bool constructors for less, equal, greater.
            let less = if name == "Nat.ble" { yes } else { no };
            self.add(cpu::nat_info(less, yes, no))?
        } else {
            -1
        };
        let info = self.add(match name {
            "Nat.add" => cpu::addition_info(zero, succ),
            "Nat.sub" => cpu::subtraction_info(zero, succ),
            "Nat.mul" => cpu::multiplication_info(zero, succ),
            "Nat.div" => cpu::division_info(zero, succ),
            "Nat.mod" => cpu::remainder_info(zero, succ),
            "Nat.gcd" => cpu::gcd_info(zero, succ),
            "Nat.shiftLeft" => cpu::shift_info(zero, succ),
            _ => cpu::nat_info(zero, succ, answers),
        })?;
        Ok(cpu::nat_op(ty, body, info))
    }
}
