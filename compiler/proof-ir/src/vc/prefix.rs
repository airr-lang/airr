//! Side conditions for replacing (whole, limit) by a shrinking writable
//! prefix. The producer preserves the original control flow and operands.
//! Only index domains, the call boundary and the counter representation
//! change. No logical postcondition or ordering law is an arithmetic fact.
use super::{Conditions, Node, Proof, Sort, V, digest};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};

pub(super) const ROOTS: [&str; 6] = [
    "Sequence.permute",
    "Sequence.outside",
    "Sequence.frame",
    "Sequence.compare",
    "Sequence.swapSame",
    "Sequence.reborrow",
];

pub fn frame_digest() -> Result<String> {
    static DIGEST: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    if let Some(value) = DIGEST.get() {
        return Ok(value.clone());
    }
    let value = super::contracts::fingerprint(super::contracts::frame()?, &ROOTS)?;
    Ok(DIGEST.get_or_init(|| value).clone())
}

pub fn check_frame() -> Result<()> {
    super::contracts::check(super::contracts::frame()?, &ROOTS)
}

#[derive(Clone, Serialize)]
pub struct Loop {
    pub initial: V,
    pub head: V,
    pub guard: V,
    pub next: V,
}

#[derive(Clone, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Access {
    Read(V),
    Swap(V, V),
}

#[derive(Clone, Serialize)]
pub struct Site {
    pub line: usize,
    pub column: usize,
    pub access: Access,
}

#[derive(Serialize)]
pub struct Target {
    pub outer: Loop,
    pub length: V,
    pub argument: V,
    pub inner: Loop,
    pub limit: V,
    pub sites: Vec<Site>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub binding: String,
    pub caller: Vec<Proof>,
    pub callee: Vec<Proof>,
}

fn input(vc: &Conditions, v: &V) -> Result<usize> {
    let Node::Var(id, Sort::Int) = v.node() else {
        anyhow::bail!("expected an integer input")
    };
    ensure!(
        vc.bindings
            .get(*id)
            .is_some_and(|b| b.sort == Sort::Int && b.value.is_none()),
        "expected an independent input"
    );
    Ok(*id)
}

// Drop optional early-stop tests. The proof must work even when a
// user-supplied comparison returns a different answer on every call.
fn range_guard(vc: &Conditions, p: &Loop, upper: Option<&V>) -> Result<V> {
    let bound = |v: &V| match v.node() {
        Node::Lt(a, b) => match upper {
            Some(limit) => a == &p.head && vc.unfold_alias(b) == limit,
            None => b == &p.head && matches!(vc.unfold_alias(a).node(), Node::Int(_)),
        },
        _ => false,
    };
    match p.guard.node() {
        Node::And(a, _) if bound(a) => Ok(a.clone()),
        Node::And(_, b) if bound(b) => Ok(b.clone()),
        _ if bound(&p.guard) => Ok(p.guard.clone()),
        _ => anyhow::bail!("missing counter range test"),
    }
}

impl Target {
    fn binding(&self, caller: &Conditions, callee: &Conditions) -> Result<String> {
        Ok(digest(&serde_json::to_vec(&(
            frame_digest()?,
            self,
            &caller.bindings,
            &callee.bindings,
        ))?))
    }

    fn obligations(&self, caller: &Conditions, callee: &Conditions) -> Result<[Conditions; 2]> {
        let context = |vc: &Conditions| Conditions {
            bindings: vc.bindings.clone(),
            goals: vec![],
        };
        let mut outer = context(caller);
        let mut inner = context(callee);
        let zero = V::from(0);
        let p = &self.outer;
        ensure!(
            input(caller, &self.length)? < input(caller, &p.head)?,
            "invalid outer counter"
        );
        // The public Rust entry checks the i64 length limit, including
        // zero-sized elements. The borrow starts at the whole slice.
        let len = self.length.between(0, i64::MAX);
        outer.push(
            1,
            1,
            "initial slice",
            std::slice::from_ref(&len),
            &p.initial.eqv(&self.length),
        );
        let active = [
            len,
            p.head.between(0, &self.length),
            range_guard(caller, p, None)?,
        ];
        outer.push(
            1,
            1,
            "call receives active length",
            &active,
            &self.argument.eqv(&p.head),
        );
        outer.push(
            1,
            1,
            "shorter reborrow",
            &active,
            &zero.le(&p.next).and(p.next.lt(&p.head)),
        );

        let q = &self.inner;
        ensure!(
            input(callee, &self.limit)? < input(callee, &q.head)?,
            "invalid inner counter"
        );
        let Node::Int(floor) = callee.unfold_alias(&q.initial).node() else {
            anyhow::bail!("expected a constant lower bound")
        };
        let floor = V::from(*floor);
        let running = [
            self.limit.between(0, i64::MAX),
            floor.le(&q.head),
            range_guard(callee, q, Some(&self.limit))?,
        ];
        inner.push(
            1,
            1,
            "inner lower bound is inductive",
            &running,
            &floor.le(&q.next),
        );
        ensure!(!self.sites.is_empty(), "missing prefix accesses");
        for site in &self.sites {
            let mut check = |kind, index: &V| {
                inner.push(
                    site.line,
                    site.column,
                    kind,
                    &running,
                    &index.index(&self.limit),
                )
            };
            match &site.access {
                Access::Read(i) => check("prefix read", i),
                Access::Swap(i, j) => {
                    check("prefix swap left", i);
                    check("prefix swap right", j);
                }
            }
        }
        Ok([outer, inner])
    }

    pub fn prove(&self, caller: &Conditions, callee: &Conditions) -> Result<Certificate> {
        let [a, b] = self.obligations(caller, callee)?;
        let prove = |vc: &Conditions| -> Result<_> {
            let checked = vc.validated()?;
            vc.goals
                .iter()
                .enumerate()
                .map(|(id, goal)| {
                    let proof = checked.prove_cases(id).with_context(|| goal.kind.clone())?;
                    checked.verify(id, &proof)?;
                    Ok(proof)
                })
                .collect::<Result<Vec<_>>>()
        };
        let result = Certificate {
            caller: prove(&a)?,
            callee: prove(&b)?,
            binding: self.binding(caller, callee)?,
        };
        check_frame()?;
        Ok(result)
    }

    pub fn verify(
        &self,
        caller: &Conditions,
        callee: &Conditions,
        proof: &Certificate,
    ) -> Result<()> {
        let [a, b] = self.obligations(caller, callee)?;
        for (vc, proofs) in [(&a, &proof.caller), (&b, &proof.callee)] {
            ensure!(vc.goals.len() == proofs.len(), "wrong prefix proof count");
            let checked = vc.validated()?;
            for (id, step) in proofs.iter().enumerate() {
                ensure!(
                    matches!(step, Proof::Cases(_)),
                    "expected prefix branch proof"
                );
                checked.verify(id, step)?;
            }
        }
        ensure!(
            proof.binding == self.binding(caller, callee)?,
            "stale prefix certificate"
        );
        check_frame()
    }
}
