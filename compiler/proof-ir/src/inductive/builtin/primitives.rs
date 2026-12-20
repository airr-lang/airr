//! Attach Init's binder names and visibility to the shared equations.
//! Independent signature tests cover generated matchers as well.
use super::*;
use crate::primitive::{self, Terms};
mod annotations;
mod classical;
mod decisions;
mod division;
mod integers;
mod logic;
mod measure;
pub(super) mod notation;
mod proofs;
mod sign;

// The recursive proof uses split_step from the first source batch.
pub(super) fn division(env: Pending) -> Result<Pending> {
    let mut m = Terms(env);
    division::build(&mut m)?;
    Ok(m.0)
}

const ARROW: &str = "a._@._internal._hyg.0";

// Lean's anonymous matcher arguments carry one or two numeric macro scopes.
// Terms::path interns each numeric component as Name::Num.
fn scoped(label: &str, scope: u32, id: u32) -> String {
    format!("{label}._@.Init.Prelude.{scope}._hygCtx._hyg.{id}")
}

fn matcher(module: &str, scope: u32, inner: u32, outer: u32) -> String {
    let source = format!("Init.{module}.{scope}._hygCtx");
    format!("x._@.{source}.{inner}.{source}._hyg.{outer}")
}

fn prelude(scope: u32, inner: u32, outer: u32) -> String {
    matcher("Prelude", scope, inner, outer)
}

const MUL: u32 = 2_075_127_268;
const ADD: u32 = 2_314_059_840;
const BEQ: u32 = 2_408_276_648;
const BLE: u32 = 1_907_163_184;

impl Terms {
    // Binder labels in preorder, including domains. A leading ? denotes
    // an implicit argument and @ an instance. Only rebuild changed paths:
    // a domain can also occur in another signature or in a declaration body.
    fn label_type(
        &mut self,
        id: ExprId,
        labels: &mut std::slice::Iter<'_, &str>,
    ) -> Option<ExprId> {
        let mut expr = self.0.expr(id).clone();
        let mut changed = false;
        if let Expr::Forall(b) | Expr::Lam(b) = &mut expr {
            let label = *labels.next()?;
            let (info, name) = if let Some(name) = label.strip_prefix('?') {
                (Implicit, name)
            } else if let Some(name) = label.strip_prefix('@') {
                (InstImplicit, name)
            } else {
                (Default, label)
            };
            b.info = info;
            b.name = self.path(name);
            changed = true;
        }
        let mut complete = true;
        expr.remap_children(|e| {
            if let Some(new) = self.label_type(*e, labels) {
                changed |= new != *e;
                *e = new;
            } else {
                complete = false;
            }
        });
        if !complete {
            return None;
        }
        Some(if changed { self.node(expr) } else { id })
    }

    // Height zero keeps the original kind (including abbreviations).
    fn signature(&mut self, path: &str, height: u32, labels: &[&str]) -> Result<()> {
        let id = self.path(path);
        let ty = self
            .0
            .declaration(id)
            .with_context(|| format!("missing primitive {path}"))?
            .ty;
        let mut it = labels.iter();
        let ty = self
            .label_type(ty, &mut it)
            .with_context(|| format!("missing binder in {path}"))?;
        ensure!(it.len() == 0, "extra binder in {path}");
        let d = &mut self.0.declarations[&id];
        d.ty = ty;
        if height > 0 {
            let Kind::Definition { hints, .. } = &mut d.kind else {
                anyhow::bail!("expected a definition for {path}")
            };
            *hints = Hints::Regular(height);
        }
        Ok(())
    }

    // Definitions shared with a checked package need the same annotations
    // on their lambdas as well as on the public telescope.
    fn definition_body(&mut self, path: &str, labels: &[&str]) -> Result<()> {
        let id = self.path(path);
        let original = self.0.declarations[&id]
            .value()
            .context("missing definition body")?;
        let mut it = labels.iter();
        let body = self
            .label_type(original, &mut it)
            .with_context(|| format!("missing binder in {path} body"))?;
        ensure!(it.len() == 0, "extra binder in {path} body");
        let Kind::Definition { value, .. } = &mut self.0.declarations[&id].kind else {
            anyhow::bail!("expected a definition for {path}")
        };
        *value = body;
        Ok(())
    }

    fn basic_equations(&mut self) -> Result<()> {
        primitive::classes::data(self);
        primitive::arithmetic::basic(self, false);
        self.signature("PProd", 0, &["α", "β"])?;
        self.signature("PProd.mk", 0, &["?α", "?β", "fst", "snd"])?;
        self.signature(
            "PProd.rec",
            0,
            &["?α", "?β", "?motive", "t", "mk", "fst", "snd", "t"],
        )?;
        let x = scoped("x", 1_822_880_135, 3);
        let hidden = format!("?{x}");
        self.signature("OfNat", 0, &["α", &x])?;
        self.signature("OfNat.mk", 0, &["?α", &hidden, "ofNat"])?;
        self.signature(
            "OfNat.rec",
            0,
            &["?α", &hidden, "?motive", "t", "mk", "ofNat", "t"],
        )?;
        self.signature("OfNat.ofNat", 0, &["?α", &x, "@self"])?;
        self.signature("instOfNatNat", 1, &["n"])?;
        self.signature(
            "Nat.casesOn",
            0,
            &["?motive", "t", "t", "zero", "succ", "n"],
        )?;
        self.signature("Nat.below", 0, &["?motive", "t", "t"])?;
        for name in ["Nat.brecOn", "Nat.brecOn.go"] {
            self.signature(name, 0, &["?motive", "t", "t", "F_1", "t", "f"])?;
        }

        let x = scoped("x", ADD, 14);
        for (name, height) in [("Nat.add", 1), ("Nat.mul", 2), ("Nat.sub", 3)] {
            self.signature(name, height, &[ARROW, "n"])?;
            self.signature(&format!("{name}._f"), 0, &[&x, "f", &x, "n", "n"])?;
        }
        let a = prelude(MUL, 13, 32);
        let b = prelude(MUL, 14, 35);
        self.signature(
            "Nat.add.match_1",
            0,
            &[
                "motive",
                &a,
                &b,
                &prelude(ADD, 13, 32),
                &prelude(ADD, 14, 35),
                "h_1",
                "a",
                "h_2",
                "a",
                "b",
            ],
        )?;
        self.signature(
            "Nat.mul.match_1",
            0,
            &[
                "motive",
                &a,
                &b,
                &a,
                &b,
                "h_1",
                &scoped("x", MUL, 41),
                "h_2",
                "a",
                "b",
            ],
        )?;
        self.signature("Nat.pred", 2, &["n"])?;
        self.unary_matcher("Nat.pow.match_1")?;
        self.operators(&["Add", "Sub", "Mul"])
    }

    fn unary_matcher(&mut self, path: &str) -> Result<()> {
        self.signature(
            path,
            0,
            &[
                "motive",
                &prelude(MUL, 14, 35),
                &matcher("Data.Int.Basic", 3_241_868_368, 5, 16),
                "h_1",
                "_",
                "succ",
                "n",
            ],
        )
    }

    fn operators(&mut self, names: &[&str]) -> Result<()> {
        primitive::classes::operators(self, names);
        let x = scoped("x", 3_636_866_298, 5);
        for (class, field, scope) in [
            ("Add", "add", 1_910_291_827),
            ("Sub", "sub", 4_034_066_273),
            ("Mul", "mul", 3_013_044_039),
            ("Div", "div", 852_891_874),
            ("Mod", "mod", 2_224_171_311),
        ] {
            if !names.contains(&class) {
                continue;
            }
            self.signature(class, 0, &["α"])?;
            self.signature(&format!("{class}.mk"), 0, &["?α", field, ARROW, ARROW])?;
            self.signature(
                &format!("{class}.rec"),
                0,
                &["?α", "?motive", "t", "mk", field, ARROW, &x, "t"],
            )?;
            self.signature(&format!("{class}.{field}"), 0, &["?α", "@self", ARROW, &x])?;
            let instance = if matches!(class, "Div" | "Mod") {
                format!("Nat.inst{class}")
            } else {
                format!("inst{class}Nat")
            };
            self.signature(&instance, 1, &[])?;
            self.heterogeneous(class)?;
            self.signature(
                &format!("instH{class}"),
                1,
                &["?α", &scoped("@inst", scope, 5)],
            )?;
        }
        Ok(())
    }

    fn heterogeneous(&mut self, class: &str) -> Result<()> {
        let op = format!("h{class}");
        self.signature(&format!("H{class}"), 0, &["α", "β", "γ"])?;
        self.signature(
            &format!("H{class}.mk"),
            0,
            &["?α", "?β", "?γ", &op, ARROW, "a"],
        )?;
        self.signature(
            &format!("H{class}.rec"),
            0,
            &[
                "?α", "?β", "?γ", "?motive", "t", "mk", &op, ARROW, ARROW, "t",
            ],
        )?;
        self.signature(
            &format!("H{class}.{op}"),
            0,
            &["?α", "?β", "?γ", "@self", ARROW, ARROW],
        )?;
        Ok(())
    }

    fn comparison_equations(&mut self) -> Result<()> {
        primitive::arithmetic::comparison(self);
        let x = scoped("x", BEQ, 13);
        let y = scoped("x", BEQ, 14);
        for op in ["Nat.beq", "Nat.ble"] {
            self.signature(op, 1, &[ARROW, &y])?;
            self.signature(&format!("{op}._f"), 0, &[&x, "f", &x, &y, &y])?;
        }
        let a = prelude(MUL, 13, 32);
        let b = prelude(MUL, 14, 35);
        self.signature(
            "Nat.beq.match_1",
            0,
            &[
                "motive",
                &a,
                &b,
                &prelude(BEQ, 13, 32),
                &prelude(BEQ, 14, 35),
                "h_1",
                "_",
                "h_2",
                &scoped("n", BEQ, 53),
                "h_3",
                &scoped("n", BEQ, 65),
                "h_4",
                "n",
                "m",
            ],
        )?;
        self.signature(
            "Nat.ble.match_1",
            0,
            &[
                "motive",
                &a,
                &b,
                &prelude(BLE, 9, 28),
                &prelude(BLE, 10, 31),
                "h_1",
                &scoped("x", BLE, 38),
                "h_2",
                &scoped("n", BLE, 50),
                "h_3",
                "n",
                "m",
            ],
        )
    }

    fn heterogeneous_equality(&mut self) -> Result<()> {
        primitive::classes::heterogeneous_equality(self);
        self.signature("HEq", 0, &["?α", ARROW, "?β", ARROW])?;
        self.signature("HEq.refl", 0, &["?α", "a"])?;
        self.signature(
            "HEq.rec",
            0,
            &[
                "?α",
                &format!("?{ARROW}"),
                "?motive",
                "?β",
                ARROW,
                "t",
                "refl",
                "?β",
                &format!("?{ARROW}"),
                "t",
            ],
        )?;
        Ok(())
    }

    fn division_equations(&mut self) -> Result<()> {
        primitive::division::build(self);
        self.signature("namedPattern", 1, &["?α", "x", "a", "h"])?;
        for op in ["Nat.div", "Nat.modCore"] {
            self.signature(op, 6, &[ARROW, "n"])?;
            self.signature(&format!("{op}.go"), 5, &["y", "hy", "fuel", "x", "hfuel"])?;
            self.signature(
                &format!("{op}.go._f"),
                0,
                &["y", "hy", "fuel", "f", "fuel", "x", "hfuel", "x", "hfuel"],
            )?;
        }
        let fuel = scoped("fuel", 2_515_639_154, 28);
        self.signature(
            "Nat.div.go.match_1",
            0,
            &[
                "x", "motive", &fuel, "hfuel", &fuel, "hfuel", "h_1", "fuel", "hfuel",
            ],
        )?;
        self.signature("Nat.mod", 7, &[ARROW, "n"])?;
        let scope = 342_371_235;
        self.signature(
            "Nat.mod.match_1",
            0,
            &[
                "motive",
                &prelude(MUL, 13, 32),
                &prelude(MUL, 14, 35),
                &prelude(scope, 9, 28),
                &prelude(scope, 10, 31),
                "h_1",
                &scoped("x", scope, 38),
                "h_2",
                "n",
                &scoped("n", scope, 53),
                &scoped("h", scope, 42),
                "m",
            ],
        )
    }
}

impl Builder {
    pub(super) fn primitives(&mut self, layer: LibraryLayer) -> Result<()> {
        use LibraryLayer::*;
        let mut m = Terms(self.take_pending());
        if layer >= Order {
            m.heterogeneous_equality()?;
        }
        if layer >= Classical {
            primitive::classes::units(&mut m);
            m.signature("PUnit.rec", 0, &["?motive", "t", "unit", "t"])?;
            m.signature("outParam", 1, &["α"])?;
            decisions::build(&mut m)?;
            decisions::boolean_equality(&mut m)?;
            classical::build(&mut m)?;
        }
        if layer >= Integers {
            m.basic_equations()?;
            integers::arithmetic(&mut m)?;
            integers::casts(&mut m)?;
        }
        if layer >= Distributivity {
            m.comparison_equations()?;
            decisions::cases(&mut m)?;
        }
        if layer >= Naturals {
            primitive::arithmetic::power(&mut m);
            notation::power(&mut m)?;
            m.signature("Nat.pow", 3, &[ARROW, "n"])?;
            m.signature(
                "Nat.pow._f",
                0,
                &[
                    "m",
                    &scoped("x", 427_477_602, 10),
                    "f",
                    &prelude(4_130_297_703, 8, 19),
                ],
            )?;
        }
        if layer >= Counting {
            decisions::comparison(&mut m)?;
        }
        if layer >= IntegerOrder {
            m.operators(&["Div", "Mod"])?;
            m.division_equations()?;
            integers::power(&mut m)?;
            sign::build(&mut m)?;
            notation::int_power(&mut m)?;
            measure::build(&mut m)?;
        }
        proofs::build(&mut m, layer)?;
        *self = Self::from(m.0);
        Ok(())
    }
}
