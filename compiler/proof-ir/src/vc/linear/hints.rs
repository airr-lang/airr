//! Ask for a witness to an integer linear combination, never a verdict
//! about the original program. Replay uses the ordinary Cases checker.
use super::*;
use std::fmt::Write;

fn arithmetic(x: &V) -> bool {
    match x.node() {
        Int(_) | Var(_, Sort::Int) => true,
        Add(a, b) | Sub(a, b) => arithmetic(a) && arithmetic(b),
        Mul(a, b) => {
            (matches!(a.node(), Int(_)) || matches!(b.node(), Int(_)))
                && arithmetic(a)
                && arithmetic(b)
        }
        _ => false,
    }
}

pub(in crate::vc) fn inequalities(x: &V) -> bool {
    match x.node() {
        Le(a, b) | Lt(a, b) => arithmetic(a) && arithmetic(b),
        And(a, b) => inequalities(a) && inequalities(b),
        _ => false,
    }
}

// For rows a_i x + c_i <= 0, request nonnegative multipliers with
// sum k_i a_i = 0 (one constraint per atom) and sum k_i c_i > 0.
fn request(query: &mut String, rows: &[Row]) -> Result<()> {
    query.push_str("(push)\n");
    let mut columns = BTreeMap::<&V, String>::new();
    let mut constant = String::new();
    let term = |out: &mut String, n: i128, i: usize| {
        if n < 0 {
            write!(out, " (* (- {}) k{i})", n.unsigned_abs())
        } else {
            write!(out, " (* {n} k{i})")
        }
    };
    for (i, row) in rows.iter().enumerate() {
        writeln!(query, "(declare-const k{i} Int)")?;
        writeln!(query, "(assert (<= 0 k{i} {}))", u64::MAX)?;
        for (atom, &n) in &row.terms {
            term(columns.entry(atom).or_default(), n, i)?;
        }
        term(&mut constant, row.constant, i)?;
    }
    for column in columns.values() {
        writeln!(query, "(assert (= (+ 0{column}) 0))")?;
    }
    writeln!(query, "(assert (> (+ 0{constant}) 0))\n(check-sat)")?;
    query.push_str("(get-value (");
    for i in 0..rows.len() {
        write!(query, " k{i}")?;
    }
    query.push_str("))\n(pop)\n");
    Ok(())
}

fn response(mut s: &str, steps: &mut [Step], sizes: &[usize]) -> Result<()> {
    fn take<'a>(s: &mut &'a str, expected: &str) -> Result<()> {
        *s = s
            .trim_start()
            .strip_prefix(expected)
            .context("invalid SMT coefficient response")?;
        Ok(())
    }
    for (terms, &size) in steps
        .iter_mut()
        .filter_map(|step| match step {
            Step::Linear(t) => Some(t),
            Step::Split
            | Step::Congruence
            | Step::Sign
            | Step::LinearFacts
            | Step::Focused
            | Step::Substitute
            | Step::OpaqueIntegers
            | Step::Cuts(_)
            | Step::Products(_) => None,
        })
        .zip(sizes)
    {
        take(&mut s, "sat")?;
        take(&mut s, "(")?;
        for i in 0..size {
            take(&mut s, "(")?;
            take(&mut s, &format!("k{i}"))?;
            ensure!(
                s.starts_with(char::is_whitespace),
                "invalid SMT row reference"
            );
            let (n, rest) = s.split_once(')').context("missing SMT coefficient")?;
            let k: u64 = n.trim().parse().context("invalid SMT coefficient")?;
            if k != 0 {
                terms.push((i, k));
            }
            s = rest;
        }
        take(&mut s, ")")?;
    }
    ensure!(s.trim().is_empty(), "extra SMT coefficient response");
    Ok(())
}

impl Validated<'_> {
    /// Solve small arithmetic sequents independently of native elimination.
    /// Outside this fragment the caller may still construct a native proof.
    /// Once a query is sent, invalid or missing evidence is a hard failure.
    pub fn prove_with_hints(
        &self,
        id: usize,
        solve: impl FnOnce(&str) -> Result<String>,
    ) -> Result<Option<Proof>> {
        let g = self.0.goals.get(id).context("unknown VC goal")?;
        if !inequalities(&g.conclusion) {
            return Ok(None);
        }
        let mut budget = Budget::new(self.0);
        let mut stack = vec![Branch::start(self.0, g)];
        let mut steps = vec![];
        let mut sizes = vec![];
        let mut query = String::from("(set-option :timeout 3000)\n(set-logic QF_LIA)\n");
        while let Some(mut branch) = stack.pop() {
            if steps.len() >= 63 {
                return Ok(None);
            }
            let decision = branch.reduce(&mut budget)?;
            if decision.is_some() || branch.has_logical_split() {
                let (a, b) = branch.split(decision).context("missing logical fork")?;
                steps.push(Step::Split);
                stack.extend([b, a]);
            } else {
                if branch.rows.is_empty() {
                    return Ok(None);
                }
                request(&mut query, &branch.rows)?;
                if query.len() > 1 << 20 {
                    return Ok(None);
                }
                sizes.push(branch.rows.len());
                steps.push(Step::Linear(vec![]));
            }
        }
        let output = solve(&query)?;
        response(&output, &mut steps, &sizes)?;
        let proof = Proof::Cases(steps);
        self.verify(id, &proof)?;
        Ok(Some(proof))
    }
}
