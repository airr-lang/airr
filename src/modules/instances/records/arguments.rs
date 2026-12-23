//! Keep program expressions without a mathematical spelling (for example
//! Seq(rows)[i].id) opaque while comparing propositions. Their original
//! nodes still run through the contract verifier, including all read guards.
use super::*;
use std::borrow::Cow;

type Nodes<'a> = [(Expr<'a>, Position)];

#[derive(Default)]
pub(super) struct Values<'s, 'a> {
    entries: Vec<(&'s Nodes<'a>, String, Domain)>,
}

impl<'s, 'a> Values<'s, 'a> {
    pub(super) fn bind(&mut self, nodes: &'s Nodes<'a>, domain: Domain) -> Result<Vec<ProofPath>> {
        if let Some((_, name, prior)) = self.entries.iter().find(|(xs, _, _)| same(xs, nodes)) {
            ensure!(*prior == domain, "inconsistent use of expression");
            return Ok(vec![part(name, 0, 0)]);
        }
        let name = format!("#value:{}", self.entries.len());
        let term = part(&name, 0, 0);
        self.entries.push((nodes, name, domain));
        Ok(vec![term])
    }

    pub(super) fn variables(&self) -> impl Iterator<Item = (&str, (Domain, String))> {
        self.entries
            .iter()
            .map(|(_, n, d)| (n.as_str(), (*d, n.clone())))
    }

    pub(super) fn abstract_arguments<'n, 'e>(
        &self,
        mut nodes: &'n Nodes<'e>,
    ) -> Cow<'n, Nodes<'e>> {
        if self.entries.is_empty() {
            return Cow::Borrowed(nodes);
        }
        // Each candidate is a complete postfix expression. Match all
        // operands, including call boundaries, before replacing it.
        let mut out = vec![];
        while let Some(((node, at), rest)) = nodes.split_first() {
            if let Some((value, name, _)) = self
                .entries
                .iter()
                .filter(|(xs, _, _)| nodes.len() >= xs.len() && same(xs, &nodes[..xs.len()]))
                .max_by_key(|(xs, _, _)| xs.len())
            {
                out.push((Expr::Name(name.clone()), *at));
                nodes = &nodes[value.len()..];
                continue;
            }
            let mut node = node.clone();
            match &mut node {
                Expr::Logical { rhs, .. } => {
                    rhs.expression = self.abstract_arguments(&rhs.expression).into_owned()
                }
                Expr::Implies(rhs) => *rhs = self.abstract_arguments(rhs).into_owned(),
                Expr::Exists { domain, goal, .. } => {
                    *domain = self.abstract_arguments(domain).into_owned();
                    *goal = self.abstract_arguments(goal).into_owned();
                }
                _ => (),
            }
            out.push((node, *at));
            nodes = rest;
        }
        Cow::Owned(out)
    }
}

pub(super) fn supported(nodes: &Nodes<'_>) -> bool {
    !matches!(nodes, [] | [(Expr::Name(_) | Expr::Number { .. }, _)]) && same(nodes, nodes)
}

// Positions differ at every occurrence. Compare the parsed operations and
// their arguments, never a printed approximation or a simplified VC value.
fn same(a: &Nodes<'_>, b: &Nodes<'_>) -> bool {
    let positional = |args: &[crate::parser::Argument<'_>]| {
        args.iter()
            .all(|arg| arg.access == Access::Read && arg.label.is_none())
    };
    a.len() == b.len()
        && a.iter().zip(b).all(|((x, _), (y, _))| match (x, y) {
            (Expr::Name(x), Expr::Name(y)) => x == y,
            (Expr::DottedName { projection: x, .. }, Expr::DottedName { projection: y, .. }) => {
                same(x, y)
            }
            (
                Expr::Number {
                    digits: x,
                    negative: a,
                },
                Expr::Number {
                    digits: y,
                    negative: b,
                },
            ) => x == y && a == b,
            (Expr::Field(x), Expr::Field(y)) => x == y,
            (Expr::Unary(x), Expr::Unary(y)) | (Expr::Binary(x), Expr::Binary(y)) => x == y,
            (Expr::IndexBase(x), Expr::IndexBase(y))
            | (Expr::ArgumentValue(x), Expr::ArgumentValue(y)) => x == y,
            (Expr::Index { range: a }, Expr::Index { range: b }) => a == b,
            (Expr::Logical { op: x, rhs: a }, Expr::Logical { op: y, rhs: b }) => {
                x == y && same(&a.expression, &b.expression)
            }
            (Expr::Callee { name: x, dotted: a }, Expr::Callee { name: y, dotted: b }) => {
                x == y && a == b
            }
            (
                Expr::Call {
                    name: x,
                    dotted: a,
                    arguments: p,
                    types: t,
                    ..
                },
                Expr::Call {
                    name: y,
                    dotted: b,
                    arguments: q,
                    types: u,
                    ..
                },
            ) => {
                x == y
                    && a == b
                    && (*a || x.as_ref() == "Seq")
                    && t.is_empty()
                    && u.is_empty()
                    && p.len() == q.len()
                    && positional(p)
                    && positional(q)
            }
            (
                Expr::Method {
                    name: x,
                    arguments: p,
                    types: t,
                    field_first: false,
                    ..
                },
                Expr::Method {
                    name: y,
                    arguments: q,
                    types: u,
                    field_first: false,
                    ..
                },
            ) => {
                x == y
                    && t.is_empty()
                    && u.is_empty()
                    && p.len() == q.len()
                    && positional(p)
                    && positional(q)
            }
            _ => false,
        })
}
