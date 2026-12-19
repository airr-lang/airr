//! Each child theorem has one more premise. Only a split on an
//! integer variable can discharge both child premises in its parent.
use super::*;

struct Branch {
    index: usize,
    floor: i64,
    right: bool,
}

impl Branch {
    fn sides(&self) -> Signed {
        let [a, b] = split(self.floor);
        let i = self.index;
        [format!("x{i}+{b}"), format!("h{i}+{a}")]
    }
    fn claim(&self) -> String {
        let [l, h] = self.sides();
        if self.right {
            format!("Nat::succ({h}) <= {l}")
        } else {
            format!("{l} <= {h}")
        }
    }
}

impl Model {
    pub(super) fn prove_tree(
        &self,
        out: &mut String,
        name: &str,
        value: Option<[i64; 2]>,
        tree: &Tree,
    ) -> io::Result<()> {
        self.node(out, name, value, tree, &mut vec![])
    }

    fn node(
        &self,
        out: &mut String,
        name: &str,
        value: Option<[i64; 2]>,
        tree: &Tree,
        path: &mut Vec<Branch>,
    ) -> io::Result<()> {
        let t = self.terms(None);
        let mut args = t.args.clone();
        let mut header = format!(
            "proof fn {name}({})\n    requires pos: 0 < r\n",
            params(&args)
        );
        args.push("pos".into());
        if let Some(predicate) = self.cone.claim(&t.x) {
            writeln!(header, "    requires cone: {predicate}").unwrap();
            args.push("cone".into());
        }
        for (i, r) in self.rows.iter().enumerate() {
            writeln!(header, "    requires row{i}: {}", r.claim(&t)).unwrap();
            args.push(format!("row{i}"));
        }
        for (i, b) in path.iter().enumerate() {
            writeln!(header, "    requires side{i}: {}", b.claim()).unwrap();
            args.push(format!("side{i}"));
        }
        let target = value.map(|v| self.objective(&t, v));
        let claim = target
            .as_ref()
            .map_or_else(|| "False".into(), |[l, h]| format!("{l} <= {h}"));
        writeln!(header, "    ensures {claim}\nby {{").unwrap();
        let mut body = String::new();
        match tree {
            Tree::Split {
                index,
                floor,
                left,
                right,
            } => {
                if !self.integer.get(*index).copied().unwrap_or(false) {
                    return Err(io::Error::other("cannot branch on a continuous coordinate"));
                }
                let index = *index;
                let floor = *floor;
                let depth = path.len();
                let [a, b] = Branch {
                    index,
                    floor,
                    right: false,
                }
                .sides();
                writeln!(body, "    apply(Or::elim, opt_split({a},{b}))").unwrap();
                for (suffix, child, side) in [("l", left, false), ("r", right, true)] {
                    path.push(Branch {
                        index,
                        floor,
                        right: side,
                    });
                    let next = format!("{name}_{suffix}");
                    self.node(out, &next, value, child, path)?;
                    path.pop();
                    writeln!(
                        body,
                        "    intro({suffix}{depth})\n    exact({next}({},{suffix}{depth}))",
                        args.join(",")
                    )
                    .unwrap();
                }
            }
            leaf => {
                let mut local = self.clone();
                for b in path.iter() {
                    let sense = if b.right { Sense::Ge } else { Sense::Le };
                    local.rows.push(unit(
                        self.cost.len(),
                        b.index,
                        b.floor + i64::from(b.right),
                        sense,
                    ));
                }
                let invalid = || io::Error::other("invalid leaf certificate");
                let mut terms = vec![];
                let (y, scale, mul, goal) = match leaf {
                    Tree::Upper(bound) => {
                        let [num, den] = value.ok_or_else(invalid)?;
                        let exact = local
                            .bound(bound.y.clone(), bound.den)
                            .ok_or_else(invalid)?;
                        let gap = bound.den * num - den * local.row_value(&bound.y);
                        if gap < 0 || exact.slack != bound.slack {
                            return Err(invalid());
                        }
                        let (s, tests) = self.cone.support(out, name, &t, &bound.slack);
                        terms.extend(
                            tests
                                .into_iter()
                                .map(|test| format!("weighted({den},{test})")),
                        );
                        if gap > 0 {
                            terms.push(format!("weighted({},zero_le(r))", s * gap));
                        }
                        (&bound.y, s * bound.den, s * den, target.unwrap())
                    }
                    Tree::Empty(y) => {
                        if local.cone != Cone::Free {
                            return Err(invalid());
                        }
                        local.cost.fill(0);
                        let margin = -local.row_value(y);
                        if margin <= 0 || local.bound(y.clone(), 1).is_none() {
                            return Err(invalid());
                        }
                        if value.is_some() {
                            body.push_str("    apply(False::elim)\n");
                        }
                        body.push_str(
                            "    apply(lt_irrefl, 0)\n    apply(Nat::lt_of_lt_of_le, pos)\n",
                        );
                        (y, margin, 1, ["r".to_owned(), "0".to_owned()])
                    }
                    Tree::Split { .. } => unreachable!(),
                };
                for (i, &w) in y.iter().enumerate() {
                    if w == 0 {
                        continue;
                    }
                    let weight = w.abs() * mul;
                    if i >= self.rows.len() {
                        // Side conditions concern the integer numerator
                        // before multiplication by the arbitrary r.
                        terms.push(format!("weighted({weight}*r,side{})", i - self.rows.len()));
                    } else {
                        let mut row = format!("row{i}");
                        if self.rows[i].sense == Sense::Eq {
                            if w < 0 {
                                row = format!("Eq::symm({row})");
                            }
                            row = format!("opt_eq_le({row})");
                        }
                        terms.push(format!("weighted({weight},{row})"));
                    }
                }
                balance(&mut body, goal, scale, &terms);
            }
        }
        if path.is_empty() {
            out.push_str("pub ");
        }
        writeln!(out, "{header}{body}}}\n").unwrap();
        Ok(())
    }
}
