//! Prove elementary lattice identities using the order laws of a local
//! instance. All constructed applications are ordinary, checked proof terms.
use super::*;

#[derive(Clone, Copy)]
struct Operation {
    head: Id,
    left: Id,
    right: Id,
    combine: Id,
}

struct Endpoint {
    top: bool,
    value: Id,
    law: Id,
}

struct Lattice<'a, 'b> {
    r: &'a mut Attempt<'b>,
    ty: Id,
    level: LevelId,
    le: Id,
    lt: Id,
    refl: Id,
    trans: Id,
    antisymm: Id,
    strict: Id,
    join: Option<Operation>,
    meet: Option<Operation>,
    facts: Vec<(Id, Id, Id)>,
    endpoints: Vec<Endpoint>,
    // Negations of weak inequalities and equalities only. Proving one
    // of these positive atoms never opens another contradiction subgoal.
    excluded: Vec<(Id, Id)>,
}

impl Attempt<'_> {
    fn lattice_call(&mut self, name: &str, levels: &[LevelId], args: &[Id]) -> Result<Id> {
        let c = self.leaf(Expr::Const(self.global(name)?, levels.into()))?;
        self.applications(c, args)
    }

    // Derive the two mixed transitivity rules from lt_iff_le_not_ge.
    // Infer only the middle point. Each supplied proof must prove its own
    // link with the same Preorder as the conclusion.
    pub(super) fn strict_trans(
        &mut self,
        site: ApplicationSite<'_>,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        let ApplicationSite {
            text,
            slot,
            want,
            arity,
            locals,
            depth,
            ..
        } = site;
        ensure!(arity == 2, "{text} expects two proofs");
        let (left, c) = self
            .application(want)?
            .context("expected a strict inequality")?;
        let (lt, a) = self
            .application(left)?
            .context("expected a strict inequality")?;
        let (op, witness) = self.application(lt)?.context("expected a strict order")?;
        let (op, ty) = self.application(op)?.context("expected a strict order")?;
        let (proj, pre) = self
            .application(witness)?
            .context("expected Preorder.toLT")?;
        let (proj, _) = self.application(proj)?.context("expected Preorder.toLT")?;
        ensure!(
            self.named_leaf(op, "LT.lt")? && self.named_leaf(proj, "Preorder.toLT")?,
            "{text} requires the strict order of a Preorder"
        );
        let u = self.carrier_level(ty)?;
        let Level::Succ(level) = self.b.levels[u.0] else {
            bail!("expected a Type carrier")
        };
        let weak = self.lattice_call("Preorder.toLE", &[level], &[ty, pre])?;
        let le = self.lattice_call("LE.le", &[level], &[ty, weak])?;
        let trans = self.lattice_call("Preorder.le_trans", &[level], &[ty, pre])?;
        let strict = self.lattice_call("Preorder.lt_iff_le_not_ge", &[level], &[ty, pre])?;
        let b = self.push(Part::Hole(None))?;
        let first = text == "lt_of_lt_of_le";
        let mut proofs = [0; 2];
        for (i, (x, y)) in [(a, b), (b, c)].into_iter().enumerate() {
            let relation = if (i == 0) == first { lt } else { le };
            let goal = self.applications(relation, &[x, y])?;
            proofs[i] = self.push(Part::Hole(None))?;
            self.fill(proofs[i], goal, terms, 0, false, depth + 1, locals)?;
        }
        let (x, y, h, k) = if first {
            (a, b, proofs[0], proofs[1])
        } else {
            (b, c, proofs[1], proofs[0])
        };
        let [lt_xy, le_xy, no_yx, both, law] = self.strict_rule(lt, le, strict, x, y)?;
        let pair = self.lattice_call("Iff.mp", &[], &[lt_xy, both, law, h])?;
        let weak = self.lattice_call("And.left", &[], &[le_xy, no_yx, pair])?;
        let no = self.lattice_call("And.right", &[], &[le_xy, no_yx, pair])?;
        let rev = self.push(Part::Local(locals.len()))?;
        let (p, q, back) = if first {
            (weak, k, self.applications(trans, &[b, c, a, k, rev])?)
        } else {
            (k, weak, self.applications(trans, &[c, a, b, rev, k])?)
        };
        let forward = self.applications(trans, &[a, b, c, p, q])?;
        let domain = self.applications(le, &[c, a])?;
        let body = self.applications(no, &[back])?;
        let neg = self.push(Part::Intro {
            outer: locals.len(),
            domain,
            body,
        })?;
        let [_, le_ac, no_ca, both, law] = self.strict_rule(lt, le, strict, a, c)?;
        let pair = self.lattice_call("And.intro", &[], &[le_ac, no_ca, forward, neg])?;
        let proof = self.lattice_call("Iff.mpr", &[], &[want, both, law, pair])?;
        self.assign(slot, proof)
    }

    fn strict_rule(&mut self, lt: Id, le: Id, strict: Id, a: Id, b: Id) -> Result<[Id; 5]> {
        let ge = self.applications(le, &[b, a])?;
        let lt = self.applications(lt, &[a, b])?;
        let le = self.applications(le, &[a, b])?;
        let not = self.lattice_call("Not", &[], &[ge])?;
        let both = self.lattice_call("And", &[], &[le, not])?;
        let rule = self.applications(strict, &[a, b])?;
        Ok([lt, le, not, both, rule])
    }

    pub(super) fn lattice(&mut self, want: Id, slots: &[Id]) -> Result<Id> {
        for (i, &inst) in slots.iter().enumerate() {
            let Expr::App(head, ty) = self.b.exprs[self.telescope[i].1.0] else {
                continue;
            };
            let Expr::Const(name, ref levels) = self.b.exprs[head.0] else {
                continue;
            };
            let &[level] = levels.as_ref() else { continue };
            let class = state::label(&self.b.names, name);
            if !matches!(
                class.as_str(),
                "SemilatticeSup" | "SemilatticeInf" | "Lattice"
            ) {
                continue;
            }
            let ty = self.read(ty, &slots[..i], 0)?;
            let mut l = Lattice::new(self, &class, inst, ty, level)?;
            for (j, &h) in slots.iter().enumerate() {
                if l.r.shadowed(j) {
                    continue;
                }
                let domain = l.r.telescope[j].1;
                if !matches!(l.r.b.exprs[domain.0], Expr::App(..)) {
                    continue;
                }
                let prop = l.r.read(domain, &slots[..j], 0)?;
                if !l.endpoint(prop, h)? {
                    l.assume(prop, h)?;
                }
            }
            if let Some(proof) = l.prove(want, slots.len())? {
                return Ok(proof);
            }
        }
        bail!(Mismatch(format!(
            "lattice could not prove {}",
            self.describe(want)
        )))
    }
}

impl<'a, 'b> Lattice<'a, 'b> {
    fn new(r: &'a mut Attempt<'b>, class: &str, inst: Id, ty: Id, level: LevelId) -> Result<Self> {
        let mut field = |name: &str, witness: Id| r.lattice_call(name, &[level], &[ty, witness]);
        let parent = if class == "Lattice" {
            field("Lattice.toSemilatticeSup", inst)?
        } else {
            inst
        };
        let partial = field(
            if class == "SemilatticeInf" {
                "SemilatticeInf.toPartialOrder"
            } else {
                "SemilatticeSup.toPartialOrder"
            },
            parent,
        )?;
        let pre = field("PartialOrder.toPreorder", partial)?;
        let join = if class != "SemilatticeInf" {
            Some(Operation {
                head: field("SemilatticeSup.sup", parent)?,
                left: field("SemilatticeSup.le_sup_left", parent)?,
                right: field("SemilatticeSup.le_sup_right", parent)?,
                combine: field("SemilatticeSup.sup_le", parent)?,
            })
        } else {
            None
        };
        let meet = if class != "SemilatticeSup" {
            let mut project = |name| field(&format!("{class}.{name}"), inst);
            Some(Operation {
                head: project("inf")?,
                left: project("inf_le_left")?,
                right: project("inf_le_right")?,
                combine: project("le_inf")?,
            })
        } else {
            None
        };
        let weak = field("Preorder.toLE", pre)?;
        let strong = field("Preorder.toLT", pre)?;
        Ok(Self {
            le: field("LE.le", weak)?,
            lt: field("LT.lt", strong)?,
            refl: field("Preorder.le_refl", pre)?,
            trans: field("Preorder.le_trans", pre)?,
            antisymm: field("PartialOrder.le_antisymm", partial)?,
            strict: field("Preorder.lt_iff_le_not_ge", pre)?,
            join,
            meet,
            r,
            ty,
            level,
            facts: vec![],
            endpoints: vec![],
            excluded: vec![],
        })
    }

    fn pair(&mut self, term: Id) -> Result<Option<(Id, Id, Id)>> {
        if let Some((f, b)) = self.r.application(term)?
            && let Some((op, a)) = self.r.application(f)?
        {
            return Ok(Some((op, a, b)));
        }
        Ok(None)
    }

    fn split(&mut self, term: Id, op: Option<Operation>) -> Result<Option<(Operation, Id, Id)>> {
        if let Some(op) = op
            && let Some((f, a, b)) = self.pair(term)?
            && self.r.identical(f, op.head)?
        {
            return Ok(Some((op, a, b)));
        }
        Ok(None)
    }

    fn logic(&mut self, name: &str, args: &[Id]) -> Result<Id> {
        self.r.lattice_call(name, &[], args)
    }

    // Transport reflexivity along a = b in either position of LE.le.
    fn equality(&mut self, a: Id, b: Id, h: Id) -> Result<()> {
        let sort = self.r.b.level(Level::Succ(self.level));
        let y = self.r.push(Part::Bound(0))?;
        let eq = self.r.lattice_call("Eq", &[sort], &[self.ty, a, y])?;
        let z = self.r.push(Part::Bound(1))?;
        let refl = self.r.applications(self.refl, &[a])?;
        for (x, y, from, to) in [(a, z, a, b), (z, a, b, a)] {
            let body = self.r.applications(self.le, &[x, y])?;
            let inner = self.r.push(Part::Lambda(eq, body))?;
            let motive = self.r.push(Part::Lambda(self.ty, inner))?;
            let p = self.r.lattice_call(
                "Eq.rec",
                &[LevelId(0), sort],
                &[self.ty, a, motive, refl, b, h],
            )?;
            self.facts.push((from, to, p));
        }
        Ok(())
    }

    fn strict_rule(&mut self, a: Id, b: Id) -> Result<[Id; 5]> {
        self.r.strict_rule(self.lt, self.le, self.strict, a, b)
    }

    // An endpoint can be used only with the very LE instance that occurs
    // in the lattice laws. The local context may contain several orders.
    fn endpoint(&mut self, ty: Id, inst: Id) -> Result<bool> {
        let Some((head, carrier, relation)) = self.pair(ty)? else {
            return Ok(false);
        };
        let (top, projection, value, law) = if self.r.named_leaf(head, "OrderTop")? {
            (true, "OrderTop.toTop", "Top.top", "OrderTop.le_top")
        } else if self.r.named_leaf(head, "OrderBot")? {
            (false, "OrderBot.toBot", "Bot.bot", "OrderBot.bot_le")
        } else {
            return Ok(false);
        };
        if self.r.identical(carrier, self.ty)?
            && let Some((_, weak)) = self.r.application(self.le)?
            && self.r.identical(relation, weak)?
        {
            let args = [carrier, relation, inst];
            let parent = self.r.lattice_call(projection, &[self.level], &args)?;
            let value = self
                .r
                .lattice_call(value, &[self.level], &[carrier, parent])?;
            let law = self.r.lattice_call(law, &[self.level], &args)?;
            self.endpoints.push(Endpoint { top, value, law });
        }
        Ok(true)
    }

    fn negated_atom(&mut self, prop: Id) -> Result<Option<Id>> {
        let i = self.r.root(prop)?;
        if let Part::Arrow(atom, body) = self.r.parts[i]
            && self.r.named_leaf(body, "False")?
            && let Some((head, _, _)) = self.pair(atom)?
            && (self.r.identical(head, self.le)?
                || matches!(self.r.equality_parts(atom)?, Some((ty, _, _)) if self.r.identical(ty, self.ty)?))
        {
            return Ok(Some(atom));
        }
        Ok(None)
    }

    fn assume(&mut self, prop: Id, h: Id) -> Result<()> {
        if let Some(atom) = self.negated_atom(prop)? {
            self.excluded.push((atom, h));
            return Ok(());
        }
        let Some((head, a, b)) = self.pair(prop)? else {
            return Ok(());
        };
        if self.r.identical(head, self.le)? {
            self.facts.push((a, b, h));
        } else if self.r.identical(head, self.lt)? {
            let [lt, le, not, both, rule] = self.strict_rule(a, b)?;
            let pair = self.logic("Iff.mp", &[lt, both, rule, h])?;
            let weak = self.logic("And.left", &[le, not, pair])?;
            let neg = self.logic("And.right", &[le, not, pair])?;
            self.facts.push((a, b, weak));
            let reverse = self.r.applications(self.le, &[b, a])?;
            self.excluded.push((reverse, neg));
        } else if self.r.named_leaf(head, "And")? {
            let p = self.logic("And.left", &[a, b, h])?;
            let q = self.logic("And.right", &[a, b, h])?;
            self.assume(a, p)?;
            self.assume(b, q)?;
        } else if let Some((ty, _, _)) = self.r.equality_parts(prop)?
            && self.r.identical(ty, self.ty)?
        {
            self.equality(a, b, h)?;
        }
        Ok(())
    }

    fn implication(&mut self, domain: Id, body: Id, outer: usize) -> Result<Option<Id>> {
        let save = (self.facts.len(), self.excluded.len());
        let h = self.r.push(Part::Local(outer))?;
        self.assume(domain, h)?;
        let result = self.prove(body, outer + 1)?;
        self.facts.truncate(save.0);
        self.excluded.truncate(save.1);
        result
            .map(|body| {
                self.r.push(Part::Intro {
                    outer,
                    domain,
                    body,
                })
            })
            .transpose()
    }

    fn refute(&mut self, domain: Id, outer: usize) -> Result<Option<Id>> {
        let saved = self.facts.len();
        let h = self.r.push(Part::Local(outer))?;
        self.assume(domain, h)?;
        let mut result = None;
        for i in 0..self.excluded.len() {
            let (atom, no) = self.excluded[i];
            if let Some(p) = self.prove(atom, outer + 1)? {
                let body = self.r.applications(no, &[p])?;
                result = Some(self.r.push(Part::Intro {
                    outer,
                    domain,
                    body,
                })?);
                break;
            }
        }
        self.facts.truncate(saved);
        Ok(result)
    }

    fn prove(&mut self, goal: Id, outer: usize) -> Result<Option<Id>> {
        if let Some(domain) = self.negated_atom(goal)? {
            return self.refute(domain, outer);
        }
        let Some((head, a, b)) = self.pair(goal)? else {
            return Ok(None);
        };
        if self.r.identical(head, self.le)? {
            return self.bound(a, b, true);
        }
        if self.r.identical(head, self.lt)? {
            let Some(p) = self.bound(a, b, true)? else {
                return Ok(None);
            };
            let reverse = self.r.applications(self.le, &[b, a])?;
            let Some(neg) = self.refute(reverse, outer)? else {
                return Ok(None);
            };
            let [lt, le, not, both, rule] = self.strict_rule(a, b)?;
            let pair = self.logic("And.intro", &[le, not, p, neg])?;
            return self.logic("Iff.mpr", &[lt, both, rule, pair]).map(Some);
        }
        let (rule, p, q) = if self.r.named_leaf(head, "Iff")? {
            (
                "Iff.intro",
                self.implication(a, b, outer)?,
                self.implication(b, a, outer)?,
            )
        } else if self.r.named_leaf(head, "And")? {
            ("And.intro", self.prove(a, outer)?, self.prove(b, outer)?)
        } else if let Some((ty, _, _)) = self.r.equality_parts(goal)?
            && self.r.identical(ty, self.ty)?
        {
            let Some(p) = self.bound(a, b, true)? else {
                return Ok(None);
            };
            let Some(q) = self.bound(b, a, true)? else {
                return Ok(None);
            };
            return self.r.applications(self.antisymm, &[a, b, p, q]).map(Some);
        } else {
            return Ok(None);
        };
        let (Some(p), Some(q)) = (p, q) else {
            return Ok(None);
        };
        self.logic(rule, &[a, b, p, q]).map(Some)
    }

    // A join on the left or a meet on the right gives two smaller goals.
    // In the opposite positions a single bound suffices. Using a local fact
    // as a transitivity step disables further such steps in both subgoals.
    fn bound(&mut self, a: Id, b: Id, local: bool) -> Result<Option<Id>> {
        self.r.tick()?;
        if self.r.identical(a, b)? {
            return self.r.applications(self.refl, &[a]).map(Some);
        }
        for end in &self.endpoints {
            let (x, y) = if end.top { (a, b) } else { (b, a) };
            if self.r.identical(y, end.value)? {
                return self.r.applications(end.law, &[x]).map(Some);
            }
        }
        // A direct premise can close either side of a transitivity step
        // without starting another search for intermediate points.
        for &(x, y, h) in &self.facts {
            if self.r.identical(x, a)? && self.r.identical(y, b)? {
                return Ok(Some(h));
            }
        }
        if let Some((op, x, y)) = self.split(a, self.join)?
            && let Some(p) = self.bound(x, b, local)?
            && let Some(q) = self.bound(y, b, local)?
        {
            return self.r.applications(op.combine, &[x, y, b, p, q]).map(Some);
        }
        if let Some((op, x, y)) = self.split(b, self.meet)?
            && let Some(p) = self.bound(a, x, local)?
            && let Some(q) = self.bound(a, y, local)?
        {
            return self.r.applications(op.combine, &[a, x, y, p, q]).map(Some);
        }
        for (t, op, join) in [(a, self.meet, false), (b, self.join, true)] {
            let Some((op, x, y)) = self.split(t, op)? else {
                continue;
            };
            for (mid, projection) in [(x, op.left), (y, op.right)] {
                let (start, end) = if join { (a, mid) } else { (mid, b) };
                if self.r.identical(start, end)? {
                    return self.r.applications(projection, &[x, y]).map(Some);
                }
                if let Some(p) = self.bound(start, end, local)? {
                    let q = self.r.applications(projection, &[x, y])?;
                    let (l, r) = if join { (p, q) } else { (q, p) };
                    return self
                        .r
                        .applications(self.trans, &[a, mid, b, l, r])
                        .map(Some);
                }
            }
        }
        if local {
            for i in 0..self.facts.len() {
                let (x, y, h) = self.facts[i];
                let Some(p) = self.bound(a, x, false)? else {
                    continue;
                };
                let Some(q) = self.bound(y, b, false)? else {
                    continue;
                };
                let first = self.r.applications(self.trans, &[a, x, y, p, h])?;
                return self
                    .r
                    .applications(self.trans, &[a, y, b, first, q])
                    .map(Some);
            }
        }
        Ok(None)
    }
}
