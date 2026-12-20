//! Resolve container types in the telescope of their declaration, including
//! indices that refer to earlier arguments or locally quantified variables.
use super::*;
use sets::Binding;

pub(super) struct Domains<'a> {
    pub generics: &'a [&'a str],
    pub locals: &'a IndexMap<String, usize>,
    pub telescope: &'a [(NameId, ExprId)],
    pub nat: ExprId,
    pub int: Option<ExprId>,
}

impl Builder {
    // Abstract one implicit type per universe in a checked recursor definition.
    pub(super) fn polymorphic_definition(
        &mut self,
        name: NameId,
        parameters: &[(&str, &str)],
        ty: ExprId,
        value: ExprId,
    ) -> Result<()> {
        self.definition_with_sorts(name, parameters, ParameterSort::Type, ty, value)
    }

    pub(super) fn definition_with_sorts(
        &mut self,
        name: NameId,
        parameters: &[(&str, &str)],
        sorts: ParameterSort,
        mut ty: ExprId,
        mut value: ExprId,
    ) -> Result<()> {
        let levels: Vec<_> = parameters
            .iter()
            .map(|(_, u)| self.name(NameId(0), u))
            .collect();
        for (i, ((key, _), &u)) in parameters.iter().zip(&levels).enumerate().rev() {
            let key = self.name(NameId(0), key);
            let level = self.level(Level::Param(u));
            let sort = if sorts.is_type(i) {
                self.level(Level::Succ(level))
            } else {
                level
            };
            let domain = self.node(Expr::Sort(sort));
            ty = self.binder(key, domain, ty, BinderInfo::Implicit, false);
            value = self.binder(key, domain, value, BinderInfo::Implicit, true);
        }
        self.declare(
            name,
            levels,
            ty,
            Kind::Definition {
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
                all: vec![name],
            },
        )
    }

    pub(super) fn product_level(&mut self, u: LevelId, v: LevelId) -> LevelId {
        if self.levels[u.0] == self.levels[v.0] {
            u
        } else {
            self.level(Level::Max(u, v))
        }
    }

    pub(super) fn std_container_name(&self, name: NameId) -> bool {
        matches!(&self.names[name.0], Name::Str(parent, key)
            if matches!(&self.names[parent.0], Name::Str(NameId(0), ns) if ns.as_ref() == "Std")
                && (matches!(key.as_ref(), "Slice" | "Queue") || crate::frontend::ranges::INTERVALS.iter().any(|r| r.name == key.as_ref())))
    }

    pub(super) fn is_container_domain(&self, domain: ExprId) -> bool {
        let Expr::App(f, _) = self.exprs[domain.0] else {
            return false;
        };
        let (head, arity) = match self.exprs[f.0] {
            Expr::App(head, _) => (head, 2),
            _ => (f, 1),
        };
        let Expr::Const(n, _) = self.exprs[head.0] else {
            return false;
        };
        match &self.names[n.0] {
            Name::Str(NameId(0), key) => {
                matches!(
                    (key.as_ref(), arity),
                    ("List" | "Array" | "Option" | "Set", 1)
                        | ("Prod" | "Sum" | "Except" | "Vector", 2)
                )
            }
            Name::Str(parent, key) => {
                if arity == 2
                    && key.as_ref() == "Cursor"
                    && matches!(&self.names[parent.0], Name::Str(NameId(0), ns) if ns.as_ref() == "List")
                {
                    return true;
                }
                if arity == 1 && self.std_container_name(n) {
                    return true;
                }
                matches!((key.as_ref(), arity), ("HashSet", 1) | ("HashMap", 2))
                    && matches!(&self.names[parent.0], Name::Str(NameId(0), ns) if ns.as_ref() == "AirR")
            }
            _ => false,
        }
    }

    pub(super) fn container(&mut self, path: &str, u: LevelId, element: ExprId) -> Result<ExprId> {
        let name = self.path(path)?;
        let head = self.node(Expr::Const(name, Box::new([u])));
        Ok(self.node(Expr::App(head, element)))
    }
}

impl Domains<'_> {
    // A polymorphic product carries its own universe, including when
    // it occurs under Exists or Set. Keep fixed products on the set path.
    pub(super) fn is_container(&self, domain: &[ProofPath]) -> bool {
        let Some(head) = domain.iter().position(|p| p.text != ProofPath::SET) else {
            return false;
        };
        let domain = &domain[head..];
        domain[0].is_container_type()
            || (domain[0].text == ProofPath::PRODUCT
                && !domain.iter().any(|p| {
                    p.text == ProofPath::SET || p.text == ProofPath::FUNCTION || p.is_refined()
                })
                && domain
                    .iter()
                    .any(|p| self.generics.contains(&p.text.as_str()) || p.is_container_type()))
    }

    // Return u and a term of Type u. The level is needed both for the
    // enclosing container and for Exists when the entire type is quantified.
    pub(super) fn element(
        &self,
        b: &mut Builder,
        terms: &[ProofPath],
        scope: &[Binding<'_>],
        depth: usize,
    ) -> Result<(LevelId, ExprId)> {
        ensure!(depth <= 32, "type nesting limit exceeded");
        let (head, args) = terms.split_first().context("missing element type")?;
        let count = self.telescope.len() + scope.len();
        let variable = |b: &mut Builder, i: usize| b.var(count - 1 - i);
        match (head.text.as_str(), head.arity) {
            ("Nat", 0) => Ok((LevelId(0), self.nat)),
            (ProofPath::RANGE, 0) => {
                let name = b.path("Std.Legacy.Range")?;
                Ok((LevelId(0), b.node(Expr::Const(name, Box::new([])))))
            }
            (_, 1) if head.slice_family().is_some() => {
                let path = head.slice_family().unwrap();
                let (u, a) = self.element(b, args, scope, depth + 1)?;
                Ok((u, b.container(path, u, a)?))
            }
            ("Int", 0) => Ok((LevelId(0), self.int.context("missing Int library")?)),
            (name @ ("Bool" | "UInt64"), 0) => {
                let name = b.path(name)?;
                Ok((LevelId(0), b.node(Expr::Const(name, Box::new([])))))
            }
            (
                ProofPath::LIST
                | ProofPath::ARRAY
                | ProofPath::SET
                | ProofPath::QUEUE
                | ProofPath::OPTION
                | ProofPath::HASH_SET,
                1,
            ) => {
                let path = match head.text.as_str() {
                    ProofPath::SET => "Set",
                    ProofPath::LIST => "List",
                    ProofPath::ARRAY => "Array",
                    ProofPath::QUEUE => "Std.Queue",
                    ProofPath::HASH_SET => "AirR.HashSet",
                    _ => "Option",
                };
                let (u, a) = self.element(b, args, scope, depth + 1)?;
                Ok((u, b.container(path, u, a)?))
            }
            (
                ProofPath::PRODUCT
                | ProofPath::PAIR
                | ProofPath::SUM
                | ProofPath::EXCEPT
                | ProofPath::HASH_MAP,
                2,
            ) => {
                let (first, second) = args.split_at(ProofPath::term_len(args)?);
                let (u, a) = self.element(b, first, scope, depth + 1)?;
                let (v, c) = self.element(b, second, scope, depth + 1)?;
                let name = b.path(match head.text.as_str() {
                    ProofPath::HASH_MAP => "AirR.HashMap",
                    ProofPath::SUM => "Sum",
                    ProofPath::EXCEPT => "Except",
                    _ => "Prod",
                })?;
                let prod = b.node(Expr::Const(name, Box::new([u, v])));
                Ok((b.product_level(u, v), b.apply(prod, &[a, c])))
            }
            _ if head.has_value_index() => {
                let (element, index) = args.split_at(ProofPath::term_len(args)?);
                let (u, a) = self.element(b, element, scope, depth + 1)?;
                let (path, expected) = if head.text == ProofPath::CURSOR {
                    ("List.Cursor", b.container("List", u, a)?)
                } else {
                    ("Vector", self.nat)
                };
                let value = b.scoped_term(index, self, scope, expected, None)?;
                let family = b.container(path, u, a)?;
                Ok((u, b.apply(family, &[value])))
            }
            (ProofPath::SIGMA, 1)
                if args
                    .first()
                    .is_some_and(|p| p.text == ProofPath::VECTOR && p.arity == 1) =>
            {
                let (u, a) = self.element(b, &args[1..], scope, depth + 1)?;
                let family = b.container("Vector", u, a)?;
                let name = b.path("Sigma")?;
                let sigma = b.node(Expr::Const(name, Box::new([LevelId(0), u])));
                Ok((
                    b.product_level(LevelId(0), u),
                    b.apply(sigma, &[self.nat, family]),
                ))
            }
            (ProofPath::SIGMA, 1) => {
                let [family] = args else {
                    anyhow::bail!("expected a Sigma family")
                };
                let &i = self
                    .locals
                    .get(&family.text)
                    .context("unknown Sigma family")?;
                let (input, level) = b
                    .family_type(self.telescope[i].1)
                    .context("Sigma expects a type family")?;
                // The domain was stored before the family itself was introduced.
                let Expr::BVar(index) = b.exprs[input.0] else {
                    anyhow::bail!("expected a type parameter")
                };
                let j = i
                    .checked_sub(index as usize + 1)
                    .context("unknown family domain")?;
                let Expr::Sort(sort) = b.exprs[self.telescope[j].1.0] else {
                    anyhow::bail!("expected a type parameter")
                };
                let (Level::Succ(u), Level::Succ(v)) = (&b.levels[sort.0], &b.levels[level.0])
                else {
                    anyhow::bail!("Sigma requires a family from Type(_) to Type(_)")
                };
                let (u, v) = (*u, *v);
                let name = b.path("Sigma")?;
                let op = b.node(Expr::Const(name, Box::new([u, v])));
                let args = [variable(b, j), variable(b, i)];
                Ok((b.product_level(u, v), b.apply(op, &args)))
            }
            (name, 0) => {
                let (i, ty) = operators::local_type(name, self.locals, self.telescope, scope)
                    .with_context(|| format!("unknown element type {name}"))?;
                let Expr::Sort(sort) = b.exprs[ty.0] else {
                    anyhow::bail!("expected an element type, got {name}");
                };
                let Level::Succ(u) = b.levels[sort.0] else {
                    anyhow::bail!("expected an element of Type(_)");
                };
                Ok((u, variable(b, i)))
            }
            (name, 1) => {
                let (_, level) = self
                    .locals
                    .get(name)
                    .and_then(|&i| b.family_type(self.telescope[i].1))
                    .with_context(|| format!("expected a type family, got {name}"))?;
                let Level::Succ(u) = b.levels[level.0] else {
                    anyhow::bail!("expected a family returning Type(_)")
                };
                let ty = b
                    .polymorphic_atom(terms, self.locals, self.telescope, scope, self.nat, None)?
                    .context("expected a family application")?;
                Ok((u, ty))
            }
            _ => anyhow::bail!("expected an element type"),
        }
    }
}
