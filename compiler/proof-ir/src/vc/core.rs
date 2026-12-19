//! Close a conjunction of order hypotheses, reflexive equalities and
//! pointwise histogram balances (see balance.rs) in
//! the existing dependent kernel. Abstract each distinct integer expression
//! (including a load) over an arbitrary carrier. The two order relations are
//! parameters too. This proves a stronger statement without order axioms.
//! Integer equality uses its Leibniz encoding, not an assumed reflexivity law.
use super::*;
use crate::{
    Binder, BinderInfo, Declaration, Expr, ExprId, Kind, Level, LevelId, Metadata, Name, NameId,
    Pending,
};
use std::collections::BTreeMap;

const ROOT: &str = "vc";
const NAME: NameId = NameId(1);

#[derive(Default)]
struct Builder {
    exprs: Vec<Expr>,
    domains: Vec<ExprId>,
    terms: BTreeMap<V, usize>,
}

fn parts(x: &V, out: &mut Vec<V>) {
    if let And(a, b) = x.node() {
        parts(a, out);
        parts(b, out)
    } else {
        out.push(x.clone())
    }
}

impl Builder {
    fn add(&mut self, x: Expr) -> ExprId {
        let id = ExprId(self.exprs.len());
        self.exprs.push(x);
        id
    }
    fn local(&mut self, index: usize, extra: usize) -> ExprId {
        self.add(Expr::BVar((self.domains.len() + extra - index - 1) as u64))
    }
    fn bind(&mut self, domain: ExprId, body: ExprId, lambda: bool) -> ExprId {
        let b = Binder {
            name: NameId(0),
            info: BinderInfo::Default,
            domain,
            body,
        };
        self.add(if lambda {
            Expr::Lam(b)
        } else {
            Expr::Forall(b)
        })
    }
    fn predicate(&mut self, arity: usize) -> ExprId {
        let mut ty = self.add(Expr::Sort(LevelId(0)));
        for i in (0..arity).rev() {
            let carrier = self.local(0, i);
            ty = self.bind(carrier, ty, false);
        }
        ty
    }
    fn proposition(&mut self, p: &V) -> ExprId {
        match p.node() {
            Le(a, b) | Lt(a, b) => {
                let op = self.local(if matches!(p.node(), Le(..)) { 1 } else { 2 }, 0);
                let x = self.local(self.terms[a], 0);
                let y = self.local(self.terms[b], 0);
                let f = self.add(Expr::App(op, x));
                self.add(Expr::App(f, y))
            }
            Eq(a, b) => {
                let pred = self.predicate(1);
                let pa = self.application(a, 1);
                let pb = self.application(b, 2);
                let arrow = self.bind(pa, pb, false);
                self.bind(pred, arrow, false)
            }
            _ => unreachable!(),
        }
    }
    fn application(&mut self, x: &V, extra: usize) -> ExprId {
        let p = self.add(Expr::BVar((extra - 1) as u64));
        let arg = self.local(self.terms[x], extra);
        self.add(Expr::App(p, arg))
    }
    fn theorem(mut self, hypotheses: &[V], goal: &V, generate: bool) -> Option<Pending> {
        let carrier = self.add(Expr::Sort(LevelId(1)));
        self.domains.push(carrier);
        for _ in 0..2 {
            let relation = self.predicate(2);
            self.domains.push(relation);
        }
        for p in hypotheses.iter().chain([goal]) {
            let (Le(x, y) | Lt(x, y) | Eq(x, y)) = p.node() else {
                return None;
            };
            if x.ty() != Sort::Int {
                return None;
            }
            for term in [x, y] {
                if !self.terms.contains_key(term) {
                    self.terms.insert(term.clone(), self.domains.len());
                    let domain = self.local(0, 0);
                    self.domains.push(domain);
                }
            }
        }
        let start = self.domains.len();
        for p in hypotheses {
            let ty = self.proposition(p);
            self.domains.push(ty);
        }
        let mut ty = self.proposition(goal);
        // Replay builds only the expected type. It does not look for a
        // hypothesis or require that the generator can solve this goal.
        let mut value = if !generate {
            None
        } else if let Some(i) = hypotheses.iter().position(|p| p == goal) {
            Some(self.local(start + i, 0))
        } else if let Eq(x, y) = goal.node()
            && x == y
        {
            let pred = self.predicate(1);
            let pa = self.application(x, 1);
            let id = self.add(Expr::BVar(0));
            let body = self.bind(pa, id, true);
            Some(self.bind(pred, body, true))
        } else {
            return None;
        };
        while let Some(domain) = self.domains.pop() {
            ty = self.bind(domain, ty, false);
            value = value.map(|body| self.bind(domain, body, true));
        }
        let decl = Declaration {
            line: 1,
            name: NAME,
            level_params: vec![],
            ty,
            kind: Kind::Theorem {
                // Pending::verify excludes the original root. This field
                // is required by the declaration format but never imported.
                value: value.unwrap_or(ty),
                all: vec![NAME],
            },
        };
        Some(Pending {
            metadata: Metadata::airr(),
            names: [Name::Anonymous, Name::Str(NameId(0), ROOT.into())]
                .into_iter()
                .collect(),
            levels: vec![Level::Zero, Level::Succ(LevelId(0))],
            exprs: self.exprs,
            declarations: [(NAME, decl)].into_iter().collect(),
            groups: vec![],
            group_index: Default::default(),
            dependency_index: None,
        })
    }
}

fn targets(vc: &Conditions, g: &Goal, generate: bool) -> Option<Vec<Pending>> {
    let mut facts = vec![];
    for f in &g.facts {
        parts(f, &mut facts)
    }
    let mut goals = vec![];
    parts(&g.conclusion, &mut goals);
    if facts.len() > 32 || goals.len() > 16 {
        return None;
    }
    // Weakening: the scalar kernel term can prove a stronger statement
    // without unrelated array, quantified or disjunctive assumptions. Keep
    // every conclusion, and apply the same projection during strict replay.
    facts.retain(|p| match p.node() {
        Le(..) | Lt(..) => true,
        Eq(a, _) => a.ty() == Sort::Int,
        _ => false,
    });
    goals
        .iter()
        .map(|p| {
            if let Eq(a, b) = p.node()
                && a.ty() == Sort::Array
            {
                return balance::target(vc, g.scope, a, b, generate);
            }
            Builder::default().theorem(&facts, p, generate)
        })
        .collect()
}
pub(super) fn prove(vc: &Conditions, g: &Goal) -> Result<Option<Vec<String>>> {
    let Some(targets) = targets(vc, g, true) else {
        return Ok(None);
    };
    targets
        .iter()
        .map(|env| {
            if env.declarations.len() == 1 {
                return env.export_local();
            }
            let checked = env.check(ROOT)?;
            let root = env.find(ROOT).unwrap();
            let mut deps = checked.dependencies().map(|d| d.name).collect();
            env.complete_groups(&mut deps);
            env.export(root.name, root.value().unwrap(), &deps)
        })
        .collect::<Result<_>>()
        .map(Some)
}
pub(super) fn verify(
    vc: &Conditions,
    g: &Goal,
    proofs: &[String],
    report: bool,
) -> Result<Vec<crate::AxiomReport>> {
    let Some(targets) = targets(vc, g, false) else {
        bail!("unsupported core target")
    };
    ensure!(
        targets.len() == proofs.len(),
        "wrong number of conjunct proofs"
    );
    let mut reports = Vec::new();
    for (target, text) in targets.into_iter().zip(proofs) {
        ensure!(text.len() <= 1_000_000, "oversize core proof");
        let candidate = Pending::read(text.as_bytes())?;
        ensure!(
            candidate.declarations.len() <= target.declarations.len(),
            "unexpected VC dependency"
        );
        // A project may authorize mathematical assumptions for its library.
        // Evidence for program operations must always pass strict replay.
        let checked = target.verify(ROOT, &candidate)?;
        if target.declarations.len() > 1 {
            let mut used = checked.dependencies().map(|d| d.name).collect();
            target.complete_groups(&mut used);
            used.insert(target.find(ROOT).unwrap().name);
            let names: std::collections::HashSet<_> = used
                .into_iter()
                .map(|id| target.qualified_name(id))
                .collect();
            ensure!(
                candidate
                    .declarations()
                    .all(|d| names.contains(&candidate.qualified_name(d.name))),
                "unexpected VC dependency"
            );
        }
        if report {
            reports.push(checked.axiom_report());
        }
    }
    Ok(reports)
}
