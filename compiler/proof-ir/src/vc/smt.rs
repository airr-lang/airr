//! SMT-LIB is one encoding of the typed obligations. All symbols and
//! binding names here are compiler generated.
use super::*;
use std::fmt::{Display, Formatter, Write};

struct S<'a>(&'a V);
impl Display for S<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        let bin =
            |op: &str, a: &V, b: &V, f: &mut Formatter<'_>| write!(f, "({op} {} {})", S(a), S(b));
        match self.0.node() {
            Var(i, _) => write!(f, "v{i}"),
            Int(i) if *i < 0 => write!(f, "(- {})", i.unsigned_abs()),
            Int(i) => write!(f, "{i}"),
            Bool(b) => write!(f, "{b}"),
            Add(a, b) => bin("+", a, b, f),
            Sub(a, b) => bin("-", a, b, f),
            Mul(a, b) => bin("*", a, b, f),
            DivPos(a, width) => write!(f, "(div {} {width})", S(a)),
            Div(a, b) => bin("div", a, b, f),
            Lt(a, b) => bin("<", a, b, f),
            Le(a, b) => bin("<=", a, b, f),
            Eq(a, b) => bin("=", a, b, f),
            And(a, b) => bin("and", a, b, f),
            Or(a, b) => bin("or", a, b, f),
            Implies(a, b) => bin("=>", a, b, f),
            Not(a) => write!(f, "(not {})", S(a)),
            All(i, a) => write!(f, "(forall ((v{i} Int)) {})", S(a)),
            If(c, a, b) => write!(f, "(ite {} {} {})", S(c), S(a), S(b)),
            Read(a, b) => bin("select", a, b, f),
            Write(a, i, v) => write!(f, "(store {} {} {})", S(a), S(i), S(v)),
            Counts(a, n) => bin("hist", a, n, f),
            Offset(a, i) => write!(f, "(lambda ((k Int)) (select {} (+ k {})))", S(a), S(i)),
            Append(a, n, b) => write!(
                f,
                "(lambda ((k Int)) (ite (< k {1}) (select {0} k) (select {2} (- k {1}))))",
                S(a),
                S(n),
                S(b)
            ),
            Sum(a, b) => write!(
                f,
                "(lambda ((k Int)) (+ (select {} k) (select {} k)))",
                S(a),
                S(b)
            ),
            Transfer(b, x, y) => write!(
                f,
                "(let ((b {}) (x {}) (y {})) (let ((c (store b x (- (select b x) 1)))) (store c y (+ (select c y) 1))))",
                S(b),
                S(x),
                S(y)
            ),
        }
    }
}

impl Conditions {
    pub fn smt(&self, pending: &[usize]) -> Result<String> {
        self.validate()?;
        let mut out = String::from(
            "(set-option :timeout 3000)\n(declare-fun hist ((Array Int Int) Int) (Array Int Int))\n",
        );
        for (i, b) in self.bindings.iter().enumerate() {
            let sort = match b.sort {
                Sort::Int => "Int",
                Sort::Bool => "Bool",
                Sort::Array => "(Array Int Int)",
            };
            writeln!(out, "(declare-const v{i} {sort})")?;
            if let Some(v) = &b.value {
                writeln!(out, "(assert (= v{i} {}))", S(v))?;
            }
        }
        for &id in pending {
            let Some(g) = self.goals.get(id) else {
                bail!("unknown goal")
            };
            out.push_str("(push)\n");
            for x in &g.facts {
                writeln!(out, "(assert {})", S(x))?;
            }
            writeln!(
                out,
                "(assert (not {}))\n(check-sat)\n(pop)",
                S(&g.conclusion)
            )?;
        }
        Ok(out)
    }
}
