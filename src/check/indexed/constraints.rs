//! Check the lengths in an indexed function once, before specialization.
//! An index is either a numeral or a Nat parameter plus a constant. A
//! predecessor may have a negative offset only under a matching lower bound.
use super::{Diagnostic, Expr, Family, Item, Operator, Position, Project, branches};
use crate::parser::{Argument, ConstLiteral, DefaultArgument, Function, Statement, TypeName};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Length {
    symbol: Option<usize>,
    offset: i64,
}

impl Length {
    fn literal(offset: i64) -> Self {
        Self {
            symbol: None,
            offset,
        }
    }

    fn add(self, other: Self, pos: Position) -> Result<Self, Diagnostic> {
        if self.symbol.is_some() && other.symbol.is_some() {
            return Err(error(pos, "expected one Nat parameter plus a constant"));
        }
        let offset = self
            .offset
            .checked_add(other.offset)
            .ok_or_else(|| error(pos, "length index overflow"))?;
        Ok(Self {
            symbol: self.symbol.or(other.symbol),
            offset,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum Shape {
    #[default]
    Other,
    Nat(Length),
    Vector(Family, Length),
    Bounded(Family, Length),
    Projection(Length),
    Iter(Family, Length),
}

fn error(pos: Position, why: &str) -> Diagnostic {
    Diagnostic::new("ShapeError", pos, why)
}

impl Shape {
    fn nat(self, pos: Position) -> Result<Length, Diagnostic> {
        match self {
            Self::Nat(n) => Ok(n),
            _ => Err(error(pos, "expected a Nat index")),
        }
    }
}

#[derive(Clone, Default)]
struct Scope {
    values: HashMap<String, Shape>,
    // Each lower bound is exact after matching the empty constructor.
    bounds: Vec<(i64, bool)>,
}

impl Scope {
    fn normalize(&self, len: Length) -> Length {
        if let Some(i) = len.symbol
            && self.bounds[i].1
        {
            // Exact bounds come from nested matches. A positive offset that
            // cannot be represented still cannot describe the empty case.
            if let Some(n) = self.bounds[i].0.checked_add(len.offset) {
                return Length::literal(n);
            }
            len
        } else {
            len
        }
    }

    fn possible(&self, len: Length) -> [bool; 2] {
        let n = self.normalize(len);
        let lower = n.symbol.map_or(0, |i| self.bounds[i].0);
        [n.offset == -lower, n.symbol.is_some() || n.offset > 0]
    }

    fn require(&self, expected: Shape, actual: Shape, pos: Position) -> Result<(), Diagnostic> {
        if let (Shape::Bounded(f, n), Shape::Bounded(g, m)) = (expected, actual)
            && (f != g || self.normalize(n) != self.normalize(m))
        {
            return Err(error(
                pos,
                "cannot prove the required Nat bound in this branch",
            ));
        }
        if let Shape::Vector(family, n) = expected {
            if let Shape::Vector(g, m) = actual
                && family == g
                && self.normalize(n) == self.normalize(m)
            {
                return Ok(());
            }
            return Err(error(
                pos,
                "cannot prove the required vector length in this branch",
            ));
        }
        Ok(())
    }

    fn lookup(&self, name: &str) -> Shape {
        self.values.get(name).copied().unwrap_or_default()
    }

    fn index(&self, ty: &TypeName, pos: Position) -> Result<Length, Diagnostic> {
        match ty {
            TypeName::Named(name) => self.lookup(name).nat(pos),
            TypeName::Const(ConstLiteral::Integer(n)) if *n >= 0 => Ok(Length::literal(
                i64::try_from(*n).map_err(|_| error(pos, "length index overflow"))?,
            )),
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "#sum" => arguments
                .iter()
                .try_fold(Length::literal(0), |n, a| n.add(self.index(a, pos)?, pos)),
            _ => Err(error(pos, "expected a nonnegative vector length")),
        }
    }

    fn annotation(
        &self,
        project: &Project<'_>,
        module: usize,
        ty: Option<&TypeName>,
        pos: Position,
    ) -> Result<Shape, Diagnostic> {
        if let Some((name, bound)) = ty.and_then(TypeName::bounded_parts)
            && let Some(Item::Struct(m, i)) = project.type_item(module, name, pos, None)?
            && project.modules[m].file.structs[i].nat_bound().is_some()
        {
            // Only vector lengths have a machine-sized symbolic offset.
            // Standalone arbitrary-precision bounds are checked by field_type.
            return Ok(self
                .index(bound, pos)
                .map_or(Shape::Other, |n| Shape::Bounded((m, i), n)));
        }
        let Some((name, _, index)) = ty.and_then(TypeName::indexed_parts) else {
            return Ok(Shape::Other);
        };
        let Some(Item::Enum(m, i)) = project.type_item(module, name, pos, None)? else {
            return Err(error(pos, "expected a length-indexed family"));
        };
        if project.modules[m].file.enums[i].successor.is_none() {
            return Err(error(pos, "expected a length-indexed family"));
        }
        Ok(Shape::Vector((m, i), self.index(index, pos)?))
    }

    fn call(
        &self,
        project: &Project<'_>,
        module: usize,
        name: &str,
        arguments: &[Argument<'_>],
        args: &[Shape],
        pos: Position,
    ) -> Result<Shape, Diagnostic> {
        match project.resolve_item(module, name, pos, None)? {
            Some(Item::Struct(m, i))
                if let decl = &project.modules[m].file.structs[i]
                    && let Some(n) = decl.nat_bound() =>
            {
                let params = [n, &decl.fields[0].0];
                let actual = super::super::bind_arguments(name, &params, arguments, args, pos)?;
                Ok(match actual[0] {
                    Shape::Nat(bound) => Shape::Bounded((m, i), bound),
                    _ => Shape::Other,
                })
            }
            Some(Item::Variant(m, i, tag)) => {
                let Some(cons) = project.modules[m].file.enums[i].successor else {
                    return Ok(Shape::Other);
                };
                let n = if tag == cons {
                    let [k, _, tail] = args else {
                        return Err(error(pos, "expected predecessor, head and tail"));
                    };
                    let pred = k.nat(pos)?;
                    self.require(Shape::Vector((m, i), pred), *tail, pos)?;
                    pred.add(Length::literal(1), pos)?
                } else {
                    Length::literal(0)
                };
                Ok(Shape::Vector((m, i), n))
            }
            Some(Item::Function(m, i)) => {
                let f = &project.modules[m].file.functions[i];
                if !f.is_indexed() {
                    return Ok(Shape::Other);
                }
                let params = f.parameters.iter().map(|p| p.name).collect::<Vec<_>>();
                let actual = if let Some((_, n, DefaultArgument::VectorLength { vector, offset })) =
                    f.omitted_defaults(arguments.iter().map(|a| a.label), false)
                        .first()
                {
                    let Shape::Vector(_, len) = f.length_source(*vector, arguments, args, pos)?
                    else {
                        return Err(error(pos, "cannot infer the implicit vector length"));
                    };
                    // A predecessor exists only if this branch establishes
                    // the lower bound. Nat subtraction alone would truncate.
                    let inferred = len.add(Length::literal(-offset), pos)?;
                    let lower = inferred.symbol.map_or(0, |i| self.bounds[i].0);
                    if inferred.offset < -lower {
                        return Err(error(
                            pos,
                            &format!(
                                "cannot infer {n}: cannot prove vector length is at least {offset}"
                            ),
                        ));
                    }
                    let mut actual =
                        super::super::bind_arguments(name, &params[1..], arguments, args, pos)?;
                    actual.insert(0, Shape::Nat(inferred));
                    actual
                } else {
                    super::super::bind_arguments(name, &params, arguments, args, pos)?
                };
                let mut formal = Scope::default();
                for (p, value) in f.parameters.iter().zip(actual) {
                    if p.ty.as_ref().is_some_and(TypeName::is_nat) {
                        value.nat(pos)?;
                        formal.values.insert(p.name.into(), value);
                    } else {
                        self.require(
                            formal.annotation(project, m, p.ty.as_ref(), pos)?,
                            value,
                            pos,
                        )?;
                    }
                }
                formal.annotation(project, m, f.returns.as_ref(), pos)
            }
            _ => Ok(Shape::Other),
        }
    }

    fn block(
        &mut self,
        project: &Project<'_>,
        module: usize,
        body: &[Statement<'_>],
        expected: Shape,
    ) -> Result<Shape, Diagnostic> {
        let mut result = Shape::Other;
        for (i, s) in body.iter().enumerate() {
            let Some(pos) = s.position() else { continue };
            let want = if let Some((name, _)) = s.binding {
                if s.binding_kind == crate::parser::BindingKind::Update {
                    self.lookup(name)
                } else {
                    self.annotation(project, module, s.annotation.as_ref(), pos)?
                }
            } else if i + 1 == body.len() {
                expected
            } else {
                Shape::Other
            };
            result = self.expression(project, module, &s.expression, want)?;
            self.require(want, result, pos)?;
            if let Some((name, _)) = s.binding {
                self.values.insert(name.into(), result);
            }
        }
        Ok(result)
    }

    fn expression(
        &self,
        project: &Project<'_>,
        module: usize,
        code: &[(Expr<'_>, Position)],
        expected: Shape,
    ) -> Result<Shape, Diagnostic> {
        let mut stack = Vec::<Shape>::new();
        for (i, (expr, pos)) in code.iter().enumerate() {
            let pos = *pos;
            let want = if i + 1 == code.len() {
                expected
            } else {
                Shape::Other
            };
            let value = match expr {
                Expr::Callee { .. } | Expr::ArgumentValue(_) => continue,
                Expr::Number {
                    digits,
                    negative: false,
                } => digits
                    .parse()
                    .ok()
                    .map_or(Shape::Other, |n| Shape::Nat(Length::literal(n))),
                Expr::Move(name) => self.lookup(name),
                Expr::Name(name) | Expr::Specialize { name, .. } => {
                    if self.values.contains_key(name) {
                        self.lookup(name)
                    } else {
                        self.call(project, module, name, &[], &[], pos)?
                    }
                }
                Expr::Binary(op) => {
                    let right = stack.pop().unwrap_or_default();
                    let left = stack.pop().unwrap_or_default();
                    if let (Operator::Add, Shape::Nat(a), Shape::Nat(b)) = (op, left, right) {
                        Shape::Nat(a.add(b, pos)?)
                    } else {
                        Shape::Other
                    }
                }
                Expr::Call {
                    name,
                    arguments,
                    dotted,
                    ..
                } => {
                    let args = stack.split_off(stack.len().saturating_sub(arguments.len()));
                    if *dotted
                        && let Some((n, method)) = name.split_once("::")
                        && self.values.contains_key(n)
                    {
                        match (self.lookup(n), method) {
                            (Shape::Vector(f, len), "iter") => Shape::Iter(f, len),
                            _ => Shape::Other,
                        }
                    } else {
                        self.call(project, module, name, arguments, &args, pos)?
                    }
                }
                Expr::Method {
                    name, arguments, ..
                } => {
                    let args = stack.split_off(stack.len().saturating_sub(arguments.len() + 1));
                    if *name == "zip"
                        && let [Shape::Iter(f, n), Shape::Iter(g, m)] = args.as_slice()
                    {
                        self.require(Shape::Vector(*f, *n), Shape::Vector(*g, *m), pos)?;
                    }
                    Shape::Other
                }
                Expr::Match(arms) => {
                    let Shape::Vector(family, len) = stack.pop().unwrap_or_default() else {
                        return Err(error(pos, "cannot determine the matched vector index"));
                    };
                    let possible = self.possible(len);
                    let selected = branches(project, module, None, family, arms, possible, pos)?;
                    let mut joined = None;
                    for (case, arm) in selected.into_iter().enumerate() {
                        if !possible[case] {
                            continue;
                        }
                        let arm = &arms[arm.unwrap()];
                        let mut local = self.clone();
                        if let Some(symbol) = len.symbol {
                            let bound = &mut local.bounds[symbol];
                            if case == 0 {
                                *bound = (-len.offset, true);
                            } else {
                                bound.0 = bound.0.max(1 - len.offset);
                            }
                        }
                        if let [k, head, tail] = arm.bindings.as_slice() {
                            let pred = len.add(Length::literal(-1), pos)?;
                            for (name, value) in [
                                (*k, Shape::Nat(pred)),
                                (*head, Shape::Other),
                                (*tail, Shape::Vector(family, pred)),
                            ] {
                                if name != "_" {
                                    local.values.insert(name.into(), value);
                                }
                            }
                        }
                        let result = local.block(project, module, &arm.body, want)?;
                        local.require(want, result, arm.pos)?;
                        joined = Some(if joined.is_none_or(|old| old == result) {
                            result
                        } else {
                            Shape::Other
                        });
                    }
                    if want != Shape::Other {
                        want
                    } else {
                        joined.unwrap_or_default()
                    }
                }
                Expr::If { yes, no } => {
                    stack.pop();
                    self.clone().block(project, module, yes, want)?;
                    if let Some(no) = no {
                        self.clone().block(project, module, no, want)?;
                    }
                    want
                }
                Expr::While { condition, body } => {
                    self.expression(project, module, condition, Shape::Other)?;
                    self.clone().block(project, module, body, Shape::Other)?;
                    Shape::Other
                }
                Expr::For { element, body } | Expr::ConstFor { element, body, .. } => {
                    if matches!(expr, Expr::For { .. }) {
                        stack.pop();
                    }
                    let mut local = self.clone();
                    local.values.insert((*element).into(), Shape::Other);
                    local.block(project, module, body, Shape::Other)?;
                    Shape::Other
                }
                Expr::Const { body, .. } => self.clone().block(project, module, body, want)?,
                Expr::Logical { rhs, .. } => {
                    stack.pop();
                    self.expression(project, module, &rhs.expression, Shape::Other)?;
                    Shape::Other
                }
                Expr::Closure(f) => {
                    let mut local = self.clone();
                    for p in &f.parameters {
                        local.values.insert(p.name.into(), Shape::Other);
                    }
                    local.block(project, module, &f.body, Shape::Other)?;
                    Shape::Other
                }
                Expr::Tuple(n) | Expr::Array { count: n, .. } => {
                    stack.truncate(stack.len().saturating_sub(*n));
                    Shape::Other
                }
                Expr::Field(field) => match stack.pop() {
                    Some(Shape::Bounded((m, i), n))
                        if project.modules[m].file.structs[i].fields[0].0 == *field =>
                    {
                        Shape::Projection(n)
                    }
                    _ => Shape::Other,
                },
                Expr::Unary(_) => {
                    stack.pop();
                    Shape::Other
                }
                Expr::IndexBase(_) => continue,
                Expr::Index { .. } | Expr::Range => {
                    let index = stack.pop();
                    let base = stack.pop();
                    if let (
                        Some(Shape::Vector(_, n)),
                        Some(Shape::Bounded(_, m) | Shape::Projection(m)),
                    ) = (base, index)
                        && self.normalize(n) != self.normalize(m)
                    {
                        return Err(error(
                            pos,
                            "cannot prove that the index bound matches the vector length",
                        ));
                    }
                    Shape::Other
                }
                Expr::Return => continue,
                Expr::Try { .. } | Expr::ConstSelect { .. } => {
                    return Err(error(
                        pos,
                        "unsupported branching expression in an indexed function",
                    ));
                }
                _ => Shape::Other,
            };
            stack.push(value);
        }
        Ok(stack.pop().unwrap_or_default())
    }
}

pub(crate) fn validate(
    project: &Project<'_>,
    module: usize,
    f: &Function<'_>,
) -> Result<(), Diagnostic> {
    if project.nat_shadowed(module, f.pos)?
        && f.parameters
            .iter()
            .any(|p| p.ty.as_ref().is_some_and(TypeName::is_nat))
    {
        return Err(error(
            f.pos,
            "length index Nat is shadowed by a local declaration",
        ));
    }
    let mut scope = Scope::default();
    for p in &f.parameters {
        let shape = if p.ty.as_ref().is_some_and(TypeName::is_nat) {
            if p.mutable || p.reference {
                return Err(error(f.pos, "expected a Nat index by value"));
            }
            let symbol = scope.bounds.len();
            scope.bounds.push((0, false));
            Shape::Nat(Length {
                symbol: Some(symbol),
                offset: 0,
            })
        } else {
            scope.annotation(project, module, p.ty.as_ref(), f.pos)?
        };
        scope.values.insert(p.name.into(), shape);
    }
    let expected = scope.annotation(project, module, f.returns.as_ref(), f.pos)?;
    scope.block(project, module, &f.body, expected)?;
    Ok(())
}
