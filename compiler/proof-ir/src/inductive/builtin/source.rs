//! Elaborate the arithmetic library in dependency order, using the usual
//! parser, refiner and kernel. No package resolver or host files are needed.
use super::*;
use airr_lexer::{Kind as Token, next_kind};
use std::collections::BTreeMap;

macro_rules! math {
    ($path:literal) => {
        include_str!(concat!("../../../../../airr_math/src/", $path, ".airr"))
    };
}

macro_rules! extension {
    ($path:literal) => {
        include_str!(concat!(
            "../../../../../airr_math_with_lean/src/Init/Data/",
            $path,
            ".airr"
        ))
    };
}

fn proofs(mut source: &'static str, names: &str) -> Result<Vec<Claim<'static>>> {
    let mut tokens = Vec::new();
    while !source.is_empty() {
        let start = source;
        let kind = next_kind(&mut source);
        if !matches!(kind, Token::Skip | Token::Newline) {
            tokens.push((kind, &start[..start.len() - source.len()]));
        }
    }
    let mut offsets = BTreeMap::new();
    let mut depth = 0;
    for (i, t) in tokens.windows(3).enumerate() {
        match t[0].1 {
            "{" => depth += 1,
            "}" => depth -= 1,
            "proof" if depth == 0 && t[1].1 == "fn" => {
                ensure!(
                    offsets.insert(t[2].1, i).is_none(),
                    "duplicate proof {}",
                    t[2].1
                );
            }
            _ => {}
        }
    }
    names
        .split_whitespace()
        .map(|name| {
            let start = *offsets
                .get(name)
                .with_context(|| format!("missing proof {name}"))?;
            let item = parse_proof_decl(tokens[start..].iter().copied())
                .map_err(|e| anyhow::anyhow!("{name}: {}", e.message))?;
            let mut claim = match item.proof {
                ProofSource::Claim(c) => c,
                ProofSource::Equation(eq) => Claim::from_equation(&eq)?,
                _ => anyhow::bail!("{name}: expected an arithmetic proof"),
            };
            if let ClaimEvidence::Strategy(name) = &claim.evidence {
                let action = ProofPath {
                    text: name.clone(),
                    arity: 0,
                    token: item.evidence_token,
                };
                claim.evidence = ClaimEvidence::Steps(vec![vec![ProofCall {
                    action,
                    arguments: vec![],
                    kind: StepKind::Call,
                }]]);
            }
            ensure!(
                matches!(
                    claim.evidence,
                    ClaimEvidence::Steps(_) | ClaimEvidence::Term(_)
                ),
                "expected a proof for {name}"
            );
            Ok(claim)
        })
        .collect()
}

fn resolve(calls: &mut [ProofCall], names: &BTreeMap<String, String>) {
    for call in calls {
        if let StepKind::LetBy { steps, .. } = &mut call.kind {
            resolve(steps, names);
        }
        if let StepKind::Split(split) = &mut call.kind {
            for branch in &mut split.branches {
                resolve(&mut branch.steps, names);
            }
        }
        if matches!(
            call.action.text.as_str(),
            "trivial"
                | "beq_false"
                | "convert"
                | "induction_le"
                | "if_pos"
                | "if_neg"
                | "revert"
                | "have_eq"
                | "specialize"
        ) {
            call.kind = StepKind::Context {
                optional: false,
                search: None,
                lemmas: vec![],
                instances: vec![],
                polynomial: false,
            };
        }
        for arg in &mut call.arguments {
            if let Some(path) = names.get(&arg.text) {
                arg.text.clone_from(path);
            }
        }
    }
}

mod tactic;

struct Batch {
    seed: Builder,
    names: BTreeMap<String, String>,
    items: Vec<(String, Claim<'static>)>,
}

impl Batch {
    fn new(env: Pending) -> Self {
        Self {
            seed: Builder::from(env),
            names: BTreeMap::new(),
            items: vec![],
        }
    }

    // Each batch can refer to previous declarations and earlier proofs in
    // this batch. Reindex before dependent tactics clone the environment.
    fn finish_phase(&mut self) -> Result<()> {
        let seed = std::mem::replace(&mut self.seed, Builder::new());
        let mut env = Pending::from_foundation(seed, &self.items, tactic::run)?;
        env.intern_terms();
        self.seed = Builder::from(env);
        self.items.clear();
        for path in self.names.values() {
            Self::register(&mut self.seed, path)?;
        }
        Ok(())
    }

    fn register(seed: &mut Builder, path: &str) -> Result<()> {
        let id = seed.path(path)?;
        let d = seed
            .declarations
            .get(&id)
            .with_context(|| format!("missing bootstrap dependency {path}"))?;
        if matches!(&seed.exprs[d.ty.0],Expr::Forall(b) if b.info==Implicit) {
            seed.implicit_claims.insert(path.into(), None);
        }
        Ok(())
    }

    fn import(&mut self, local: &str, path: &str) -> Result<()> {
        Self::register(&mut self.seed, path)?;
        self.names.insert(local.into(), path.into());
        Ok(())
    }

    fn add(&mut self, prefix: &str, source: &'static str, selected: &str) -> Result<()> {
        for claim in proofs(source, selected)? {
            self.add_claim(format!("{prefix}.{}", claim.name), claim)?;
        }
        Ok(())
    }

    fn add_claim(&mut self, path: String, mut claim: Claim<'static>) -> Result<()> {
        match &mut claim.evidence {
            ClaimEvidence::Term(terms) => {
                for arg in terms {
                    if let Some(path) = self.names.get(&arg.text) {
                        arg.text.clone_from(path);
                    }
                }
            }
            ClaimEvidence::Steps(blocks) => {
                for calls in blocks {
                    resolve(calls, &self.names);
                }
            }
            _ => anyhow::bail!("expected a proof for {path}"),
        }
        self.names.insert(claim.name.to_string(), path.clone());
        self.items.push((path, claim));
        Ok(())
    }
}

const AUX: &str = "AirR.Init.Nat";

// Elaborate only when the group is requested, after all its fields have
// been declared. Keep the existing arena indices: the enclosing telescope
// and its operator bindings are still live when this batch returns.
pub(super) fn group_laws(env: Pending, mul: bool) -> Result<Pending> {
    let mut batch = Batch::new(env);
    let (scope, assoc, units, cancel, laws) = if mul {
        (
            "AirR.Init.Group",
            "mul_assoc",
            "mul_one one_mul left_inv_eq_right_inv",
            "inv_mul_cancel mul_inv_cancel mul_inv_cancel_left",
            "inv_eq_of_mul inv_inv mul_inv_rev",
        )
    } else {
        (
            "AirR.Init.AddGroup",
            "add_assoc",
            "add_zero zero_add left_neg_eq_right_neg",
            "neg_add_cancel add_neg_cancel add_neg_cancel_left",
            "neg_eq_of_add neg_neg neg_add_rev",
        )
    };
    batch.add(scope, math!("Mathlib/Algebra/Group/Semigroup"), assoc)?;
    batch.add(scope, math!("Mathlib/Algebra/Group/Monoid"), units)?;
    batch.add(scope, math!("Mathlib/Algebra/Group/Defs"), cancel)?;
    batch.add(scope, include_str!("source/group.airr"), laws)?;
    for (_, claim) in &mut batch.items {
        for (_, domain) in &mut claim.binders {
            if domain[0].imported_class().is_some() {
                ensure!(domain[0].bind_native_class(), "unknown group instance");
            }
        }
    }
    Pending::from_foundation(batch.seed, &batch.items, tactic::run)
}

pub(super) fn arithmetic(mut env: Pending, layer: LibraryLayer) -> Result<Pending> {
    use LibraryLayer::*;
    let div = include_str!("source/division.airr");
    let core = math!("Init/Core");
    let basic = math!("Init/Data/Nat/Basic");
    let lemmas = math!("Init/Data/Nat/Lemmas");
    let prelude = math!("Init/Prelude");
    env.intern_terms();
    let start = env.declarations.len();
    let mut batch = Batch::new(env);
    batch.add("Nat", core, "add_zero")?;
    batch.add(
        "Nat",
        basic,
        "add_succ add_one succ_eq_add_one zero_add succ_add add_assoc add_comm
         add_left_comm add_right_comm mul_zero mul_succ succ_mul mul_one
         mul_two mul_add mul_assoc mul_comm zero_mul one_mul two_mul",
    )?;
    batch.add("Nat", lemmas, "add_add_add_comm")?;
    batch.add("Nat", basic, "add_mul succ_le_of_lt lt_of_succ_le")?;
    if layer >= Distributivity {
        batch.add("Nat", basic, "succ_ne_zero")?;
    }
    if layer >= Naturals {
        batch.import("succ::inj", "Nat.succ.inj")?;
        batch.add(
            "Nat",
            basic,
            "add_left_cancel add_right_cancel pow_zero pow_succ pow_one",
        )?;
        batch.add("Nat", lemmas, "pow_two")?;
        batch.add(
            "Nat",
            math!("Mathlib/Algebra/BigOperators/Intervals"),
            "sum_from_zero_base sum_from_zero_step",
        )?;
    }
    if layer >= Counting {
        for name in "le_refl le_succ_of_le le_trans lt_of_lt_of_le lt_trans le_succ succ_le_succ
                     lt_succ_of_le le_of_lt_succ lt_succ_self le_of_succ_le_succ not_succ_le_zero"
            .split_whitespace()
        {
            batch.import(name, &format!("Nat.{name}"))?;
        }
        batch.add(
            AUX,
            basic,
            "le_of_eq lt_succ_of_lt succ_lt_succ lt_of_succ_lt_succ",
        )?;
        batch.add(
            AUX,
            prelude,
            "zero_le zero_lt_succ eq_or_lt_of_le lt_of_le_of_ne not_lt_zero lt_irrefl",
        )?;
        batch.add(AUX, basic, "not_lt_of_ge ne_of_lt ne_of_gt")?;
        batch.add(AUX, prelude, "le_antisymm lt_or_ge")?;
        batch.add(
            "Nat",
            basic,
            "eq_zero_of_le_zero lt_or_eq_of_le le_add_right",
        )?;
        batch.add("Nat", prelude, "lt_of_le_of_lt")?;
        batch.add(AUX, basic, "le_dest add_le_add_right add_le_add_left")?;
        batch.add("Nat", basic, "lt_add_of_pos_right")?;
        batch.add(AUX, basic, "mul_le_mul_left")?;
        batch.add(
            "Nat",
            basic,
            "mul_le_mul_right mul_le_mul mul_lt_mul_of_pos_left",
        )?;
        batch.add(
            "Nat",
            lemmas,
            "le_mul_of_pos_left le_mul_self exists_eq_add_of_le",
        )?;
        batch.add(AUX, basic, "kept shifted")?;
        batch.add(
            "Nat",
            basic,
            "skipAt_lt skipAt_ne skipAt_inj skipAt_preimage",
        )?;
    }
    if layer >= IntegerOrder {
        batch.add(AUX, basic, "le_add_left eq_zero_of_add_eq_zero")?;
        batch.add("Nat", math!("Init/Data/Nat/Div/Basic"), "div_zero mod_zero")?;
        batch.import("succ_sub_succ_eq_sub", "Nat.succ_sub_succ_eq_sub")?;
        batch.add(AUX, div, "sub_step sub_cancel split_step")?;
        batch.add(
            AUX,
            basic,
            "add_lt_add_right add_lt_add_left lt_add_right le_total",
        )?;
        batch.add(
            AUX,
            lemmas,
            "window_index block_index quotient_eq_of_le div_mod_unique",
        )?;
    }
    batch.finish_phase()?;
    if layer >= IntegerOrder {
        batch.seed = Builder::from(primitives::division(batch.seed.take_pending())?);
        batch.import("split_succ", "AirR.Init.Nat.split_succ")?;
        batch.import("mod_succ", "AirR.Init.Nat.mod_succ")?;
        batch.import("mod_lt", "Nat.mod_lt")?;
        batch.add(AUX, div, "division_identity")?;
        batch.add(AUX, math!("Init/Prelude"), "lt_of_not_le")?;
        // The helper must use the worker induction directly. The public
        // div_add_mod will itself call mul_add_mod.
        batch.names.insert(
            "div_mod_unique_of_split".into(),
            format!("{AUX}.div_mod_unique"),
        );
        batch
            .names
            .insert("div_add_mod".into(), format!("{AUX}.division_identity"));
        batch.add(AUX, extension!("Nat/Div/Basic"), "add_mul_mod_self_left")?;
        batch.add(
            "Nat",
            div,
            "le_div_iff_mul_le div_lt_iff_lt_mul mod_eq_of_lt mul_add_mod",
        )?;
        batch.names.insert("dest".into(), format!("{AUX}.le_dest"));
        batch.add("Nat", extension!("Nat/Div/Basic"), "div_add_mod")?;
        batch.add(AUX, div, "at_end inside_block")?;
        batch.add(
            "Nat",
            div,
            "succ_mod_succ_eq_zero_iff mod_two_eq_zero_or_one mod_two_not_eq_zero",
        )?;
        batch.add(AUX, div, "one_plus_one next_even")?;
        batch.finish_phase()?;
    }
    signed_arithmetic(&mut batch, layer)?;
    let env = Pending::from_foundation(batch.seed, &batch.items, tactic::run)?;
    primitives::notation::signatures(env, start, layer)
}

fn signed_arithmetic(batch: &mut Batch, layer: LibraryLayer) -> Result<()> {
    use LibraryLayer::*;
    let int = math!("Init/Data/Int/Lemmas");
    for name in [
        "add_comm",
        "mul_comm",
        "one_mul",
        "zero_add",
        "add_zero",
        "add_succ",
        "succ_add",
        "mul_zero",
        "mul_succ",
        "mul_assoc",
        "add_assoc",
        "mul_add",
    ] {
        batch
            .names
            .insert(format!("nat_{name}"), format!("Nat.{name}"));
    }
    batch.add(
        "Int",
        int,
        "mul_comm add_comm one_mul mul_one add_zero mul_zero zero_mul",
    )?;
    let difference = include_str!("source/difference.airr");
    let ring = extension!("Int/Lemmas");
    batch.add(
        "Int",
        difference,
        "ofNat_mul_negOfNat negOfNat_mul_ofNat negSucc_mul_negOfNat negOfNat_mul_negSucc",
    )?;
    batch.add("Int", ring, "mul_assoc")?;
    if layer >= Distributivity {
        batch.import("sub_zero", "AirR.Init.Int.sub_zero")?;
        batch.import("sub_succ", "AirR.Init.Int.sub_succ")?;
        batch.add(
            "Int",
            difference,
            "negOfNat_eq_subNatNat_zero negOfNat_add subNatNat_add",
        )?;
        batch.add("AirR.Init.Int", difference, "add_negative sub_add_common")?;
        batch.add(
            "Int",
            difference,
            "subNatNat_add_negSucc ofNat_mul_subNatNat negSucc_mul_subNatNat",
        )?;
        batch.add("AirR.Init.Int", ring, "difference")?;
        batch.add("Int", ring, "mul_add add_assoc")?;
    }
    if layer >= IntegerOrder {
        batch.add("Int", int, "natCast_succ")?;
        batch.add("AirR.Init.Int", int, "positive negative")?;
        batch.add("Int", int, "mul_eq_zero")?;
        batch.add("Int", math!("Init/Data/Int/Pow"), "pow_zero")?;
        batch.finish_phase()?;
        integer_order(batch, int)?;
    }
    Ok(())
}

fn integer_order(batch: &mut Batch, int: &'static str) -> Result<()> {
    let sign = include_str!("source/sign.airr");
    let order = extension!("Int/Order");
    let aux = "AirR.Init.Int";
    batch.import("extract", "AirR.Init.Int.extract")?;
    batch.import("give", "AirR.Init.Int.give")?;
    batch
        .names
        .insert("nat_add_one".into(), "Nat.add_one".into());
    batch.add(aux, int, "zero_add natCast_add natCast_mul")?;
    batch.add(aux, sign, "sub_self add_neg neg_plus")?;
    batch.add("Int", sign, "add_left_cancel neg_neg neg_add")?;
    batch.add("Int.le", sign, "dest intro")?;
    batch.add(aux, order, "lt_iff_add_one_le")?;
    let distance = proofs(sign, "positive_distance")?
        .pop()
        .context("missing positive distance proof")?;
    batch.add_claim("Int.lt.dest".into(), distance)?;
    batch.add("Int", sign, "mul_le_mul_of_nonneg_left")?;
    batch.add(
        "Int",
        order,
        "le_of_lt le_trans add_le_add_left le_antisymm le_total le_refl
         mul_le_mul_of_nonneg_right le_add_of_nonneg_right",
    )?;
    batch.add(aux, extension!("Int/Lemmas"), "add_mul")?;
    batch.finish_phase()?;
    let pow = extension!("Int/Pow");
    batch
        .names
        .insert("nat_pow_succ".into(), "Nat.pow_succ".into());
    batch
        .names
        .insert("nat_pow_one".into(), "Nat.pow_one".into());
    batch.add(aux, pow, "odd next_odd even_power odd_power")?;
    batch.add("Int", pow, "pow_succ")?;
    batch.add(aux, math!("Init/Data/Int/Pow"), "map_pow_one pow_one")?;
    batch.add(aux, order, "mul_nonneg mul_nonneg_of_nonpos_of_nonpos")?;
    batch.add("Int", order, "sq_nonneg le_of_mul_le_mul_right")?;
    Ok(())
}
