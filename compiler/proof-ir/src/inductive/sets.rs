//! Expand set relations into quantifiers and Set.Mem. Every synthetic binder
//! consumes a slot, including the anonymous hypothesis in a subset proof.
use super::*;
use indexmap::IndexSet;
use state::Quantifier;
use std::rc::Rc;
mod counting;
mod fin;
pub(super) use counting::count_predicate;
mod functions;
mod relations;

pub(super) type Binding<'a> = Option<(&'a str, ExprId)>;

impl Builder {
    pub(super) fn product_const(&mut self, path: &str) -> Result<ExprId> {
        let name = self.path(path)?;
        Ok(self.node(Expr::Const(name, Box::new([LevelId(0); 2]))))
    }

    pub(super) fn is_product_const(&self, id: ExprId) -> bool {
        matches!(self.exprs[id.0], Expr::Const(name, _)
            if matches!(&self.names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Prod"))
    }

    pub(super) fn set_const(&mut self, path: &str) -> Result<ExprId> {
        let name = self.path(path)?;
        Ok(self.node(Expr::Const(name, Box::new([LevelId(0)]))))
    }

    pub(super) fn is_set_const(&self, id: ExprId) -> bool {
        matches!(self.exprs[id.0], Expr::Const(name, _)
            if matches!(&self.names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Set"))
    }
}

// Set::empty takes its element type from the enclosing relation. Until a
// concrete operand is found, sets is the minimum nesting depth.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Base {
    Data(ExprId),
    Generic(usize),
    Subtype(Subset),
    Fin(Limit),
    Product(usize),
    Function(usize),
    Infer,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Subset {
    Named(usize),
    Initial(Limit),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Limit {
    Local(usize),
    Bound(u64),
    Closed(ExprId),
    App(usize),
    Lambda(usize),
}

#[derive(PartialEq, Eq, Hash)]
enum Atom {
    Number(Box<str>),
    Constant(NameId, Box<[LevelId]>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Ty {
    base: Base,
    sets: usize,
}

impl Ty {
    fn common(self, other: Self) -> Option<Self> {
        match (self.base, other.base) {
            (Base::Infer, _) if self.sets <= other.sets => Some(other),
            (_, Base::Infer) if other.sets <= self.sets => Some(self),
            _ => (self == other).then_some(self),
        }
    }

    // Equality checks both operands in the kernel. Leave their original
    // bounds intact so definitionally equal bounds (n + 1 and succ n)
    // can match without treating distinct families as interchangeable.
    fn same_index_family(self, other: Self) -> bool {
        self.sets == 0
            && other.sets == 0
            && matches!(
                (self.base, other.base),
                (Base::Fin(_), Base::Fin(_))
                    | (
                        Base::Subtype(Subset::Initial(_)),
                        Base::Subtype(Subset::Initial(_))
                    )
            )
    }

    fn element(self) -> Result<Self> {
        let sets = self.sets.checked_sub(1).context("expected a set")?;
        Ok(Self { sets, ..self })
    }

    fn set(self) -> Self {
        Self {
            sets: self.sets + 1,
            ..self
        }
    }
}

#[derive(Clone)]
struct Term<'a> {
    ty: Ty,
    value: Value<'a>,
}

impl Term<'_> {
    fn resolve(&mut self, ty: Ty) -> Result<()> {
        ensure!(
            ty.base != Base::Infer,
            "cannot infer the element type of Set::empty"
        );
        self.ty = ty;
        match &mut self.value {
            Value::Binary(_, a, b) => {
                Rc::make_mut(a).resolve(ty)?;
                Rc::make_mut(b).resolve(ty)?;
            }
            Value::Ite(s, a, b) => {
                Rc::make_mut(s).resolve(ty)?;
                Rc::make_mut(a).resolve(ty)?;
                Rc::make_mut(b).resolve(ty)?;
            }
            Value::Complement(a) => Rc::make_mut(a).resolve(ty)?,
            Value::Singleton(x) => Rc::make_mut(x).resolve(ty.element()?)?,
            Value::Power(a) => Rc::make_mut(a).resolve(ty.element()?)?,
            Value::Family(_, a) => Rc::make_mut(a).resolve(ty.set())?,
            _ => {}
        }
        Ok(())
    }
}

#[derive(Clone)]
enum Membership<'a> {
    Hypothesis(usize),
    Property(Rc<Term<'a>>),
}

fn nat_binary(head: &ProofPath) -> Option<&'static str> {
    match head.text.as_str() {
        "+" => Some("Nat.add"),
        "*" => Some("Nat.mul"),
        "Nat::skipAt" => Some("Nat.skipAt"),
        _ => head.nat_binary_operation(),
    }
}

#[derive(Clone)]
enum Value<'a> {
    Local(usize),
    Number(&'a str),
    Successor(Rc<Term<'a>>),
    Initial(Rc<Term<'a>>),
    NatBinary(&'static str, Rc<Term<'a>>, Rc<Term<'a>>),
    Empty,
    Universal,
    Singleton(Rc<Term<'a>>),
    Pair(Rc<Term<'a>>, Rc<Term<'a>>),
    Projection(usize, Rc<Term<'a>>),
    Val(Rc<Term<'a>>),
    SubtypeMk(Rc<Term<'a>>, Membership<'a>),
    FinMk(Rc<Term<'a>>, Membership<'a>),
    Inverse(Rc<Term<'a>>),
    Side(usize, Rc<Term<'a>>),
    Composition(Rc<Term<'a>>, Rc<Term<'a>>),
    Extension(usize),
    Predicate(usize),
    Apply(Rc<Term<'a>>, Rc<Term<'a>>),
    Identity,
    Graph(Rc<Term<'a>>),
    Range(Rc<Term<'a>>),
    Cartesian(Rc<Term<'a>>, Rc<Term<'a>>),
    SetMap(&'a str, Rc<Term<'a>>),
    Image(Rc<Term<'a>>, Rc<Term<'a>>),
    Preimage(Rc<Term<'a>>, Rc<Term<'a>>),
    ClosedSupersets(Rc<Term<'a>>, Rc<Term<'a>>),
    Class(usize, Rc<Term<'a>>),
    Classes(usize),
    Binary(&'a str, Rc<Term<'a>>, Rc<Term<'a>>),
    Ite(Rc<Term<'a>>, Rc<Term<'a>>, Rc<Term<'a>>),
    Complement(Rc<Term<'a>>),
    Power(Rc<Term<'a>>),
    Family(Quantifier, Rc<Term<'a>>),
}

struct Sets<'a> {
    b: &'a mut Builder,
    nat: ExprId,
    locals: &'a IndexMap<String, usize>,
    telescope: &'a [(NameId, ExprId)],
    scope: &'a [Binding<'a>],
    bound: Vec<String>,
    // Intern component types, so nested products only copy a small index.
    types: IndexSet<(Ty, Ty)>,
    // Equal index bounds can occur at different binder depths and expression IDs.
    atoms: IndexMap<Atom, ExprId>,
    pairs: IndexSet<(Limit, Limit)>,
}

impl<'a> Sets<'a> {
    fn new(
        b: &'a mut Builder,
        nat: ExprId,
        locals: &'a IndexMap<String, usize>,
        telescope: &'a [(NameId, ExprId)],
        scope: &'a [Binding<'a>],
    ) -> Self {
        Self {
            b,
            nat,
            locals,
            telescope,
            scope,
            bound: vec![],
            types: IndexSet::new(),
            atoms: IndexMap::new(),
            pairs: IndexSet::new(),
        }
    }
}

impl Sets<'_> {
    fn local(&self, text: &str) -> Option<(usize, ExprId)> {
        operators::local_type(text, self.locals, self.telescope, self.scope)
    }

    // Set α lives in the same universe as α. For a function, the sort
    // depends on both parameters, including when its codomain is Prop.
    fn sort(&mut self, ty: Ty) -> Result<LevelId> {
        match ty.base {
            Base::Generic(i) => {
                let Expr::Sort(sort) = self.b.exprs[self.telescope[i].1.0] else {
                    anyhow::bail!("expected a type parameter")
                };
                Ok(sort)
            }
            Base::Function(i) => {
                let (a, b) = self.types[i];
                let u = self.sort(a)?;
                let v = self.sort(b)?;
                Ok(self.b.level(Level::IMax(u, v)))
            }
            Base::Product(_) | Base::Subtype(_) => {
                let level = self.element_level(ty)?;
                Ok(self.b.level(Level::Succ(level)))
            }
            _ => Ok(self.b.level(Level::Succ(LevelId(0)))),
        }
    }

    fn sort_const(&mut self, path: &str, ty: Ty) -> Result<ExprId> {
        let level = self.sort(ty)?;
        let name = self.b.path(path)?;
        Ok(self.b.node(Expr::Const(name, Box::new([level]))))
    }

    fn equality(&mut self, ty: Ty) -> Result<ExprId> {
        self.sort_const("Eq", ty)
    }

    fn element_level(&mut self, ty: Ty) -> Result<LevelId> {
        match ty.base {
            // Subtype<s> lives in the same Type as the elements of s.
            // Use the declared Set level even for a nested subtype.
            Base::Subtype(Subset::Named(slot)) => {
                let domain = self.subtype_set(slot)?;
                if let Expr::App(set, _) = self.b.exprs[domain.0]
                    && self.b.is_set_const(set)
                    && let Expr::Const(_, levels) = &self.b.exprs[set.0]
                    && let [u] = **levels
                {
                    return Ok(u);
                }
                anyhow::bail!("expected a set")
            }
            Base::Function(i) | Base::Product(i) => {
                let (a, b) = self.types[i];
                let (u, v) = (self.element_level(a)?, self.element_level(b)?);
                Ok(self.b.product_level(u, v))
            }
            Base::Generic(_) => {
                let sort = self.sort(ty)?;
                let Level::Succ(u) = self.b.levels[sort.0] else {
                    anyhow::bail!("set elements must live in Type")
                };
                Ok(u)
            }
            _ => Ok(LevelId(0)),
        }
    }

    fn set_operation(&mut self, path: &str, ty: Ty) -> Result<ExprId> {
        let u = self.element_level(ty)?;
        let name = self.b.path(path)?;
        Ok(self.b.node(Expr::Const(name, Box::new([u]))))
    }

    fn product_operation(&mut self, path: &str, a: Ty, b: Ty) -> Result<ExprId> {
        let levels = [self.element_level(a)?, self.element_level(b)?];
        let name = self.b.path(path)?;
        Ok(self.b.node(Expr::Const(name, Box::new(levels))))
    }

    fn subtype_set(&self, slot: usize) -> Result<ExprId> {
        Ok(if slot < self.locals.len() {
            self.telescope[slot].1
        } else {
            self.scope
                .get(slot - self.locals.len())
                .copied()
                .flatten()
                .context("expected a bound set")?
                .1
        })
    }

    fn subtype_element(&mut self, subset: Subset) -> Result<Ty> {
        let Subset::Named(slot) = subset else {
            return Ok(self.natural());
        };
        let domain = self.subtype_set(slot)?;
        self.data_type(domain, slot, 0)?.element()
    }

    fn subtype_parameters(
        &mut self,
        subset: Subset,
        len: usize,
        depth: usize,
    ) -> Result<[ExprId; 2]> {
        match subset {
            Subset::Named(slot) => {
                let element = self.subtype_element(subset)?;
                let carrier = self.domain_at(element, len, depth + 1)?;
                let set = self.b.node(Expr::BVar((len - 1 - slot) as u64));
                let mem = self.set_operation("Set.Mem", element)?;
                Ok([carrier, self.b.apply(mem, &[carrier, set])])
            }
            Subset::Initial(limit) => {
                // Inside the predicate the bound is one binder further out.
                let i = self.b.node(Expr::BVar(0));
                let n = self.limit(limit, len + 1)?;
                let lt = self.b.order_relation(self.nat, true)?;
                let body = self.b.apply(lt, &[i, n]);
                let pred = self
                    .b
                    .binder(NameId(0), self.nat, body, BinderInfo::Default, true);
                Ok([self.nat, pred])
            }
        }
    }

    fn parse<'t>(&mut self, input: &mut &'t [ProofPath], depth: usize) -> Result<Term<'t>> {
        ensure!(depth < 32, "set expression nesting limit exceeded");
        let (head, rest) = input.split_first().context("missing set argument")?;
        *input = rest;
        let text = head.text.as_str();
        let (ty, value) = match (text, head.arity) {
            (".val", 1) => {
                let x = self.parse(input, depth + 1)?;
                let ty = match x.ty {
                    Ty {
                        base: Base::Subtype(slot),
                        sets: 0,
                    } => self.subtype_element(slot)?,
                    Ty {
                        base: Base::Fin(_),
                        sets: 0,
                    } => self.natural(),
                    _ => anyhow::bail!("expected a subtype value or Fin index"),
                };
                (ty, Value::Val(Rc::new(x)))
            }
            ("Fin::mk", 2) => return self.fin_mk(input, depth),
            ("Subtype::mk", 2) => {
                let mut x = self.parse(input, depth + 1)?;
                let (proof, rest) = input.split_first().context("missing membership proof")?;
                *input = rest;
                let (slot, evidence) = if proof.text == ".property" && proof.arity == 1 {
                    let s = self.parse(input, depth + 1)?;
                    let Ty {
                        base: Base::Subtype(slot),
                        sets: 0,
                    } = s.ty
                    else {
                        anyhow::bail!("expected a subtype value");
                    };
                    (slot, Membership::Property(Rc::new(s)))
                } else {
                    ensure!(proof.arity == 0, "expected a membership hypothesis");
                    let (i, ty) = self
                        .local(&proof.text)
                        .context("expected a membership hypothesis")?;
                    (self.membership_set(ty, i)?, Membership::Hypothesis(i))
                };
                x.resolve(self.subtype_element(slot)?)?;
                (
                    Ty {
                        base: Base::Subtype(slot),
                        sets: 0,
                    },
                    Value::SubtypeMk(Rc::new(x), evidence),
                )
            }
            (_, 1..) if let Some((slot, domain)) = self.local(text) => {
                let ty = self.data_type(domain, slot, 0)?;
                let mut value = Term {
                    ty,
                    value: Value::Local(slot),
                };
                for _ in 0..head.arity {
                    let arg = self.parse(input, depth + 1)?;
                    value = self.call(&value, &arg)?;
                }
                return Ok(value);
            }
            ("Set::range", 1) => {
                let f = self.parse(input, depth + 1)?;
                let (_, b) = self.signature(f.ty)?;
                (b.set(), Value::Range(Rc::new(f)))
            }
            ("Set::prod", 2) => {
                let a = self.parse(input, depth + 1)?;
                let b = self.parse(input, depth + 1)?;
                ensure!(
                    a.ty.base != Base::Infer && b.ty.base != Base::Infer,
                    "cannot infer element type of Set::prod operand"
                );
                let pair = self.product(a.ty.element()?, b.ty.element()?);
                (pair.set(), Value::Cartesian(Rc::new(a), Rc::new(b)))
            }
            ("graph", 1) => {
                let f = self.parse(input, depth + 1)?;
                let (a, b) = self.signature(f.ty)?;
                (self.product(a, b).set(), Value::Graph(Rc::new(f)))
            }
            ("image" | "inverse_image", 1) => {
                let f = self.parse(input, depth + 1)?;
                let (a, b) = self.signature(f.ty)?;
                let ty = if text == "inverse_image" {
                    self.arrow(b.set(), a.set())
                } else {
                    self.arrow(a.set(), b.set())
                };
                (ty, Value::SetMap(text, Rc::new(f)))
            }
            ("image" | "inverse_image" | "closed_supersets", 2) => {
                let (function, mut arg) = self.image_arguments(input, depth + 1)?;
                let (a, b) = self.signature(function.ty)?;
                let function = Rc::new(function);
                let (domain, result) = if text == "inverse_image" {
                    (b, a)
                } else {
                    (a, b)
                };
                ensure!(
                    arg.ty.common(domain.set()) == Some(domain.set()),
                    "set does not match the function type"
                );
                arg.resolve(domain.set())?;
                let set = Rc::new(arg);
                match text {
                    "image" => (result.set(), Value::Image(function, set)),
                    "inverse_image" => (result.set(), Value::Preimage(function, set)),
                    _ => {
                        ensure!(
                            a == b || self.signature(b).ok() == Some((a, a)),
                            "closed_supersets requires fn(A) -> A or fn(A, A) -> A"
                        );
                        (a.set().set(), Value::ClosedSupersets(function, set))
                    }
                }
            }
            (ProofPath::PAIR, 2) => {
                let x = self.parse(input, depth + 1)?;
                let y = self.parse(input, depth + 1)?;
                return self.pair(x, y);
            }
            (".0" | ".1", 1) => {
                let p = self.parse(input, depth + 1)?;
                return self.coordinate(&p, usize::from(text == ".1"));
            }
            ("Set::ofPred", 1) => {
                let (p, rest) = input.split_first().context("missing predicate")?;
                *input = rest;
                let (slot, domain) = self.local(&p.text).context("expected a local predicate")?;
                let Expr::Forall(f) = &self.b.exprs[domain.0] else {
                    anyhow::bail!("Set::ofPred expects a predicate")
                };
                ensure!(
                    p.arity == 0 && matches!(self.b.exprs[f.body.0], Expr::Sort(LevelId(0))),
                    "Set::ofPred expects a unary predicate"
                );
                (
                    self.data_type(f.domain, slot, 0)?.set(),
                    Value::Predicate(slot),
                )
            }
            ("extension" | "classes", 1) | ("equiv_class", 2) => {
                let (predicate, rest) = input.split_first().context("missing relation")?;
                *input = rest;
                ensure!(predicate.arity == 0, "extension expects a binary predicate");
                let (slot, a, b) = self.predicate(&predicate.text)?;
                if text == "extension" {
                    (self.product(a, b).set(), Value::Extension(slot))
                } else {
                    ensure!(a == b, "equivalence classes require a relation on one type");
                    if text == "classes" {
                        (a.set().set(), Value::Classes(slot))
                    } else {
                        let x = self.parse(input, depth + 1)?;
                        ensure!(x.ty == a, "wrong representative type");
                        (a.set(), Value::Class(slot, Rc::new(x)))
                    }
                }
            }
            ("inv" | "dom" | "ran", 1) => {
                let relation = self.parse(input, depth + 1)?;
                let (a, b) = self.components(relation.ty.element()?)?;
                match text {
                    "inv" => (self.product(b, a).set(), Value::Inverse(Rc::new(relation))),
                    "dom" => (a.set(), Value::Side(0, Rc::new(relation))),
                    _ => (b.set(), Value::Side(1, Rc::new(relation))),
                }
            }
            ("Function::id" | "Set::univ", 1) => {
                let mut sets = 0;
                while let Some((head, rest)) = input.split_first()
                    && head.text == ProofPath::SET
                    && head.arity == 1
                {
                    sets += 1;
                    ensure!(sets <= 32, "set type nesting limit exceeded");
                    *input = rest;
                }
                let (arg, rest) = input.split_first().context("missing type argument")?;
                *input = rest;
                let (slot, domain) = self.local(&arg.text).context("expected a type parameter")?;
                ensure!(
                    arg.arity == 0
                        && matches!(self.b.exprs[domain.0], Expr::Sort(l)
                    if matches!(self.b.levels[l.0], Level::Succ(_))),
                    "expected Type"
                );
                let ty = Ty {
                    base: Base::Generic(slot),
                    sets,
                };
                if text == "Set::univ" {
                    (ty.set(), Value::Universal)
                } else {
                    (self.arrow(ty, ty), Value::Identity)
                }
            }
            ("comp", 2) => {
                let s = self.parse(input, depth + 1)?;
                let r = self.parse(input, depth + 1)?;
                if r.ty.sets == 0
                    && let Base::Function(_) = r.ty.base
                {
                    let (a, b) = self.signature(r.ty)?;
                    let (mid, c) = self.signature(s.ty)?;
                    ensure!(mid == b, "comp requires matching intermediate types");
                    return Ok(Term {
                        ty: self.arrow(a, c),
                        value: Value::Composition(Rc::new(s), Rc::new(r)),
                    });
                }
                let (a, b) = self.components(r.ty.element()?)?;
                let (mid, c) = self.components(s.ty.element()?)?;
                ensure!(b == mid, "comp requires matching intermediate types");
                (
                    self.product(a, c).set(),
                    Value::Composition(Rc::new(s), Rc::new(r)),
                )
            }
            ("union" | "inter" | "diff" | "symmDiff", 2) => {
                let a = self.parse(input, depth + 1)?;
                let b = self.parse(input, depth + 1)?;
                let ty =
                    a.ty.common(b.ty)
                        .filter(|ty| ty.sets > 0)
                        .with_context(|| format!("{text} expects two sets of the same type"))?;
                (ty, Value::Binary(text, Rc::new(a), Rc::new(b)))
            }
            ("Set::ite", 3) => {
                let s = self.parse(input, depth + 1)?;
                let a = self.parse(input, depth + 1)?;
                let b = self.parse(input, depth + 1)?;
                let ty =
                    s.ty.common(a.ty)
                        .and_then(|ty| ty.common(b.ty))
                        .filter(|ty| ty.sets > 0)
                        .context("Set::ite expects three sets of the same type")?;
                (ty, Value::Ite(Rc::new(s), Rc::new(a), Rc::new(b)))
            }
            ("compl", 1) => {
                let a = self.parse(input, depth + 1)?;
                ensure!(a.ty.sets > 0, "compl expects a set");
                (a.ty, Value::Complement(Rc::new(a)))
            }
            ("powerset", 1) => {
                let a = self.parse(input, depth + 1)?;
                ensure!(a.ty.sets > 0, "powerset expects a set");
                (a.ty.set(), Value::Power(Rc::new(a)))
            }
            ("insert", 2) => {
                let x = self.parse(input, depth + 1)?;
                let s = self.parse(input, depth + 1)?;
                let ty =
                    x.ty.set()
                        .common(s.ty)
                        .context("insert expects an element and a set of that element type")?;
                let single = Term {
                    ty,
                    value: Value::Singleton(Rc::new(x)),
                };
                (ty, Value::Binary("union", Rc::new(single), Rc::new(s)))
            }
            ("singleton", 1) => {
                let a = self.parse(input, depth + 1)?;
                ensure!(
                    a.ty.base != Base::Infer,
                    "cannot infer singleton element type"
                );
                (a.ty.set(), Value::Singleton(Rc::new(a)))
            }
            ("initial", 1) => {
                let n = self.parse(input, depth + 1)?;
                self.initial(n)?
            }
            (_, 2) if let Some(op) = nat_binary(head) => {
                let a = self.parse(input, depth + 1)?;
                let b = self.parse(input, depth + 1)?;
                ensure!(
                    a.ty == b.ty && a.ty == self.natural(),
                    "expected Nat arguments to {text}"
                );
                (a.ty, Value::NatBinary(op, Rc::new(a), Rc::new(b)))
            }
            ("Nat::zero" | "Nat::Zero", 0) => (self.natural(), Value::Number("0")),
            ("Nat::succ" | "Nat::Succ", 1) => {
                let n = self.parse(input, depth + 1)?;
                ensure!(
                    n.ty.sets == 0 && n.ty.base == Base::Data(self.nat),
                    "Nat::succ expects a natural number"
                );
                (n.ty, Value::Successor(Rc::new(n)))
            }
            ("s_union" | "s_inter", 1) => {
                let mut f = self.parse(input, depth + 1)?;
                if f.ty.base == Base::Infer {
                    f.ty.sets = f.ty.sets.max(2);
                }
                ensure!(f.ty.sets >= 2, "{text} expects a family of sets");
                let kind = if text == "s_union" {
                    Quantifier::Exists
                } else {
                    Quantifier::Forall
                };
                (f.ty.element()?, Value::Family(kind, Rc::new(f)))
            }
            ("Set::empty", 0) => (
                Ty {
                    base: Base::Infer,
                    sets: 1,
                },
                Value::Empty,
            ),
            (_, 0) if text.as_bytes().first().is_some_and(u8::is_ascii_digit) => (
                Ty {
                    base: Base::Data(self.nat),
                    sets: 0,
                },
                Value::Number(text),
            ),
            (_, 0) => {
                let (slot, domain) = self
                    .local(text)
                    .with_context(|| format!("unknown set or element {text}"))?;
                let ty = self
                    .data_type(domain, slot, 0)
                    .map_err(|_| anyhow::anyhow!("expected a set or element, got {text}"))?;
                (ty, Value::Local(slot))
            }
            _ => anyhow::bail!(
                "invalid set expression {text} with {} arguments",
                head.arity
            ),
        };
        Ok(Term { ty, value })
    }

    fn domain(&mut self, ty: Ty, len: usize) -> Result<ExprId> {
        self.domain_at(ty, len, 0)
    }

    fn domain_at(&mut self, ty: Ty, len: usize, depth: usize) -> Result<ExprId> {
        // A subtype can refer to an earlier set of subtypes. Follow those
        // dependencies within the same depth and term bounds as inline types.
        ensure!(depth <= 32, "data type nesting limit exceeded");
        ensure!(
            self.b.source_terms() < kernel::TERM_LIMIT,
            "proof term limit exceeded"
        );
        let mut id = match ty.base {
            Base::Data(id) => id,
            Base::Fin(bound) => {
                let n = self.limit(bound, len)?;
                let fin = self.b.path("Fin")?;
                let fin = self.b.node(Expr::Const(fin, Box::new([])));
                self.b.apply(fin, &[n])
            }
            Base::Subtype(slot) => {
                let args = self.subtype_parameters(slot, len, depth)?;
                let subtype = self.sort_const("Subtype", ty)?;
                self.b.apply(subtype, &args)
            }
            Base::Generic(slot) => self.b.node(Expr::BVar((len - 1 - slot) as u64)),
            Base::Function(i) => {
                let (arg, ret) = self.types[i];
                let arg = self.domain_at(arg, len, depth + 1)?;
                let ret = self.domain_at(ret, len + 1, depth + 1)?;
                let name = self.b.name(NameId(0), ProofPath::FUNCTION);
                self.b.pi(name, arg, ret)
            }
            Base::Product(i) => {
                let (a, b) = self.types[i];
                let prod = self.product_operation("Prod", a, b)?;
                let a = self.domain_at(a, len, depth + 1)?;
                let b = self.domain_at(b, len, depth + 1)?;
                self.b.apply(prod, &[a, b])
            }
            Base::Infer => anyhow::bail!("unresolved set element type"),
        };
        for _ in 0..ty.sets {
            let set = self.set_operation("Set", ty)?;
            id = self.b.node(Expr::App(set, id));
        }
        Ok(id)
    }

    fn bind(&mut self, ty: Ty) -> NameId {
        self.bind_as(if ty.sets == 0 { "x" } else { "A" })
    }

    fn bind_as(&mut self, base: &str) -> NameId {
        let mut name = base.to_owned();
        let mut n = 0;
        while self.locals.contains_key(&name)
            || self.scope.iter().flatten().any(|(s, _)| *s == name)
            || self.bound.contains(&name)
        {
            n += 1;
            name = format!("{base}{n}");
        }
        let id = self.b.name(NameId(0), &name);
        self.bound.push(name);
        id
    }

    fn connective(&mut self, op: &str, lhs: ExprId, rhs: ExprId) -> Result<ExprId> {
        let id = self.b.path(op)?;
        let head = self.b.node(Expr::Const(id, Box::new([])));
        Ok(self.b.apply(head, &[lhs, rhs]))
    }

    fn subset(&mut self, a: &Term, b: &Term, len: usize) -> Result<ExprId> {
        ensure!(a.ty == b.ty, "subset expects two sets of the same type");
        let ty = a.ty.element()?;
        let x = Term {
            ty,
            value: Value::Local(len),
        };
        let domain = self.domain(ty, len)?;
        let name = self.bind(ty);
        let lhs = self.member(&x, a, len + 1)?;
        let rhs = self.member(&x, b, len + 2)?;
        self.bound.pop();
        let arrow = self.b.pi(NameId(0), lhs, rhs);
        Ok(self.b.pi(name, domain, arrow))
    }

    fn subtype_field(&mut self, field: &str, x: &Term, len: usize) -> Result<ExprId> {
        let Ty {
            base: Base::Subtype(subset),
            sets: 0,
        } = x.ty
        else {
            anyhow::bail!("expected a subtype element");
        };
        let [a, pred] = self.subtype_parameters(subset, len, 0)?;
        let value = self.value(x, len)?;
        let op = self.sort_const(field, x.ty)?;
        Ok(self.b.apply(op, &[a, pred, value]))
    }

    fn value(&mut self, x: &Term, len: usize) -> Result<ExprId> {
        Ok(match x.value {
            Value::Local(j) => self.b.node(Expr::BVar((len - 1 - j) as u64)),
            Value::Number(n) => self.b.nat_literal(n)?,
            Value::NatBinary(op, ref a, ref b) => {
                let a = self.value(a, len)?;
                let b = self.value(b, len)?;
                let name = self.b.path(op)?;
                let op = self.b.node(Expr::Const(name, Box::new([])));
                self.b.apply(op, &[a, b])
            }
            Value::Successor(ref n) => {
                let value = self.value(n, len)?;
                let name = self.b.path("Nat.succ")?;
                let op = self.b.node(Expr::Const(name, Box::new([])));
                self.b.node(Expr::App(op, value))
            }
            Value::Identity | Value::Composition(..) if x.ty.sets == 0 => {
                let (ty, _) = self.signature(x.ty)?;
                let domain = self.domain(ty, len)?;
                let bound = self.b.node(Expr::BVar(0));
                let body = self.applied_value(x, bound, len + 1)?;
                self.b
                    .binder(NameId(0), domain, body, BinderInfo::Default, true)
            }
            Value::SetMap(op, ref f) => {
                // A partially applied image or preimage binds just the set.
                // The function keeps its original telescope and universes.
                let (input, ty) = self.signature(x.ty)?;
                let domain = self.domain(input, len)?;
                let set = Rc::new(Term {
                    ty: input,
                    value: Value::Local(len),
                });
                let value = if op == "inverse_image" {
                    Value::Preimage(f.clone(), set)
                } else {
                    Value::Image(f.clone(), set)
                };
                let name = self.bind(input);
                let body = self.value(&Term { ty, value }, len + 1)?;
                self.bound.pop();
                self.b.binder(name, domain, body, BinderInfo::Default, true)
            }
            Value::Apply(ref f, ref arg) => {
                let arg = self.value(arg, len)?;
                self.applied_value(f, arg, len)?
            }
            Value::Pair(ref a, ref b) => {
                let pair = self.product_operation("Prod.mk", a.ty, b.ty)?;
                let left = self.domain(a.ty, len)?;
                let right = self.domain(b.ty, len)?;
                let a = self.value(a, len)?;
                let b = self.value(b, len)?;
                self.b.apply(pair, &[left, right, a, b])
            }
            Value::FinMk(ref elem, ref proof) => {
                let Base::Fin(limit) = x.ty.base else {
                    unreachable!()
                };
                let n = self.limit(limit, len)?;
                let k = self.value(elem, len)?;
                let h = match proof {
                    Membership::Hypothesis(slot) => {
                        self.b.node(Expr::BVar((len - 1 - slot) as u64))
                    }
                    Membership::Property(s) => self.fin_field("Fin.is_lt", s, len)?,
                };
                let mk = self.b.path("Fin.mk")?;
                let mk = self.b.node(Expr::Const(mk, Box::new([])));
                self.b.apply(mk, &[n, k, h])
            }
            Value::SubtypeMk(ref elem, ref proof) => {
                let Base::Subtype(slot) = x.ty.base else {
                    unreachable!()
                };
                let [a, pred] = self.subtype_parameters(slot, len, 0)?;
                let elem = self.value(elem, len)?;
                let h = match proof {
                    Membership::Hypothesis(slot) => {
                        self.b.node(Expr::BVar((len - 1 - slot) as u64))
                    }
                    Membership::Property(s) => self.subtype_field("Subtype.property", s, len)?,
                };
                let op = self.sort_const("Subtype.mk", x.ty)?;
                self.b.apply(op, &[a, pred, elem, h])
            }
            Value::Val(ref p) if matches!(p.ty.base, Base::Fin(_)) => {
                self.fin_field("Fin.val", p, len)?
            }
            Value::Val(ref p) => self.subtype_field("Subtype.val", p, len)?,
            Value::Projection(side, ref p) => {
                let (a, b) = self.components(p.ty)?;
                let left = self.domain(a, len)?;
                let right = self.domain(b, len)?;
                let p = self.value(p, len)?;
                let proj =
                    self.product_operation(if side == 0 { "Prod.fst" } else { "Prod.snd" }, a, b)?;
                self.b.apply(proj, &[left, right, p])
            }
            _ => {
                // A compound set used as an element of a family.
                let of_pred = self.set_operation("Set.ofPred", x.ty)?;
                let inner = x.ty.element()?;
                let domain = self.domain(inner, len)?;
                let name = self.bind(inner);
                let var = Term {
                    ty: inner,
                    value: Value::Local(len),
                };
                let body = self.member(&var, x, len + 1)?;
                self.bound.pop();
                let pred = self.b.binder(name, domain, body, BinderInfo::Default, true);
                self.b.apply(of_pred, &[domain, pred])
            }
        })
    }

    fn member(&mut self, x: &Term, set: &Term, len: usize) -> Result<ExprId> {
        ensure!(
            self.b.source_terms() < kernel::TERM_LIMIT,
            "proof term limit exceeded"
        );
        ensure!(
            x.ty.set() == set.ty,
            "member expects an element and a set of that element type"
        );
        match &set.value {
            Value::Universal | Value::Empty => {
                let id = self.b.path(if matches!(set.value, Value::Universal) {
                    "True"
                } else {
                    "False"
                })?;
                Ok(self.b.node(Expr::Const(id, Box::new([]))))
            }
            Value::Predicate(slot) => {
                let p = self.b.node(Expr::BVar((len - 1 - slot) as u64));
                let x = self.value(x, len)?;
                Ok(self.b.node(Expr::App(p, x)))
            }
            Value::Initial(n) => self.compare("<", x, n, len),
            Value::Power(b) => self.subset(x, b, len),
            Value::Singleton(a) => {
                let ty = self.domain(x.ty, len)?;
                let eq = self.equality(x.ty)?;
                let x = self.value(x, len)?;
                let a = self.value(a, len)?;
                Ok(self.b.apply(eq, &[ty, x, a]))
            }
            Value::Complement(a) => {
                let p = self.member(x, a, len)?;
                self.negate(p)
            }
            Value::Cartesian(s, t) => {
                let a = self.coordinate(x, 0)?;
                let b = self.coordinate(x, 1)?;
                let left = self.member(&a, s, len)?;
                let right = self.member(&b, t, len)?;
                self.connective("And", left, right)
            }
            Value::Binary(op, a, b) => {
                let lhs = self.member(x, a, len)?;
                let mut rhs = self.member(x, b, len)?;
                if *op == "symmDiff" {
                    // (a \\ b) ∪ (b \\ a)
                    let not_rhs = self.negate(rhs)?;
                    let not_lhs = self.negate(lhs)?;
                    let left = self.connective("And", lhs, not_rhs)?;
                    let right = self.connective("And", rhs, not_lhs)?;
                    return self.connective("Or", left, right);
                }
                if *op == "diff" {
                    rhs = self.negate(rhs)?;
                }
                self.connective(if *op == "union" { "Or" } else { "And" }, lhs, rhs)
            }
            Value::Ite(s, a, b) => {
                // Set.ite s a b = (a ∩ s) ∪ (b \\ s).
                let test = self.member(x, s, len)?;
                let negated = self.negate(test)?;
                let yes = self.member(x, a, len)?;
                let no = self.member(x, b, len)?;
                let left = self.connective("And", yes, test)?;
                let right = self.connective("And", no, negated)?;
                self.connective("Or", left, right)
            }
            Value::Family(kind, f) => {
                let ty = set.ty;
                let a = Term {
                    ty,
                    value: Value::Local(len),
                };
                let domain = self.domain(ty, len)?;
                let name = self.bind(ty);
                let lhs = self.member(&a, f, len + 1)?;
                let body = if *kind == Quantifier::Exists {
                    let rhs = self.member(x, &a, len + 1)?;
                    self.connective("And", lhs, rhs)?
                } else {
                    let rhs = self.member(x, &a, len + 2)?;
                    self.b.pi(NameId(0), lhs, rhs)
                };
                self.bound.pop();
                self.b.quantifier(*kind, name, domain, body)
            }
            Value::Graph(_)
            | Value::Range(_)
            | Value::Image(..)
            | Value::Preimage(..)
            | Value::ClosedSupersets(..) => self.function_member(x, set, len),
            Value::Class(slot, rep) => {
                let relation = self.b.node(Expr::BVar((len - 1 - slot) as u64));
                let member = self.value(x, len)?;
                let representative = self.value(rep, len)?;
                Ok(self.b.apply(relation, &[member, representative]))
            }
            Value::Classes(slot) => {
                let ty = x.ty.element()?;
                let domain = self.domain(ty, len)?;
                let name = self.bind(ty);
                let rep = Term {
                    ty,
                    value: Value::Local(len),
                };
                let class = Term {
                    ty: x.ty,
                    value: Value::Class(*slot, Rc::new(rep)),
                };
                let set_ty = self.domain(x.ty, len + 1)?;
                let lhs = self.value(&class, len + 1)?;
                let rhs = self.value(x, len + 1)?;
                let eq = self.b.exists_const("Eq")?;
                let body = self.b.apply(eq, &[set_ty, lhs, rhs]);
                self.bound.pop();
                self.b.quantifier(Quantifier::Exists, name, domain, body)
            }
            Value::Inverse(_) | Value::Side(..) | Value::Composition(..) | Value::Extension(_) => {
                self.relation_member(x, set, len)
            }
            Value::Local(_) | Value::Val(_) | Value::Projection(..) | Value::Apply(..) => {
                let mem = self.set_operation("Set.Mem", x.ty)?;
                let ty = self.domain(x.ty, len)?;
                let s = self.value(set, len)?;
                let elem = self.value(x, len)?;
                Ok(self.b.apply(mem, &[ty, s, elem]))
            }
            Value::Number(_)
            | Value::NatBinary(..)
            | Value::FinMk(..)
            | Value::SubtypeMk(..)
            | Value::Successor(_)
            | Value::Pair(..)
            | Value::SetMap(..)
            | Value::Identity => {
                anyhow::bail!("expected a set")
            }
        }
    }

    fn negate(&mut self, p: ExprId) -> Result<ExprId> {
        let id = self.b.path("False")?;
        let bottom = self.b.node(Expr::Const(id, Box::new([])));
        Ok(self.b.pi(NameId(0), p, bottom))
    }
}

pub(super) fn relation(
    b: &mut Builder,
    tokens: &[ProofPath],
    locals: &IndexMap<String, usize>,
    telescope: &[(NameId, ExprId)],
    scope: &[Binding<'_>],
    nat: ExprId,
    eq: ExprId,
) -> Result<Option<ExprId>> {
    let mut sets = Sets::new(b, nat, locals, telescope, scope);
    let len = locals.len() + scope.len();
    let mut args = &tokens[1..];
    let head = &tokens[0];
    if head.is_refined() {
        let base = if let Some(name) = head.subtype_name() {
            let (slot, _) = sets
                .local(name)
                .with_context(|| format!("unknown set {name}"))?;
            Base::Subtype(Subset::Named(slot))
        } else {
            let limit = sets.bound_expression(args, len)?;
            if head.text == ProofPath::FIN {
                Base::Fin(limit)
            } else {
                Base::Subtype(Subset::Initial(limit))
            }
        };
        return Ok(Some(sets.domain(Ty { base, sets: 0 }, len)?));
    }
    if !head.is_set_relation() {
        // Leave arithmetic and scalar expressions to the ordinary lowering.
        if !args
            .iter()
            .any(|p| p.is_set_operation() || p.is_pair_term())
            && args.iter().any(ProofPath::is_arithmetic_term)
        {
            return Ok(None);
        }
        if matches!(head.text.as_str(), "<" | "<=") {
            if !args
                .iter()
                .any(|p| p.is_set_operation() || p.is_pair_term() || p.text == "Nat::skipAt")
            {
                return Ok(None);
            }
            let a = sets.parse(&mut args, 0)?;
            let b = sets.parse(&mut args, 0)?;
            return Ok(Some(sets.compare(&head.text, &a, &b, len)?));
        }
        if head.text != "==" {
            if !args
                .iter()
                .any(|p| p.is_pair_term() || p.is_set_operation())
            {
                return Ok(None);
            }
            let (slot, _) = sets.local(&head.text).context("unknown predicate")?;
            let pred = sets.b.node(Expr::BVar((len - slot - 1) as u64));
            let mut values = Vec::new();
            for _ in 0..head.arity {
                // A dependent predicate can take the projected proof itself.
                if let [field, rest @ ..] = args
                    && matches!(field.text.as_str(), ".is_lt" | ".property")
                    && field.arity == 1
                {
                    args = rest;
                    let arg = sets.parse(&mut args, 0)?;
                    values.push(if field.text == ".is_lt" {
                        sets.fin_field("Fin.is_lt", &arg, len)?
                    } else {
                        sets.subtype_field("Subtype.property", &arg, len)?
                    });
                } else if let [arg, rest @ ..] = args
                    && arg.arity == 0
                    && let Some((i, _)) = sets.local(&arg.text)
                {
                    args = rest;
                    values.push(sets.b.node(Expr::BVar((len - 1 - i) as u64)));
                } else {
                    let arg = sets.parse(&mut args, 0)?;
                    values.push(sets.value(&arg, len)?);
                }
            }
            ensure!(args.is_empty(), "unexpected predicate argument");
            return Ok(Some(sets.b.apply(pred, &values)));
        }
        if args.iter().any(|p| {
            p.arity > 0
                && !p.is_pair_term()
                && !p.is_set_operation()
                && p.text != ProofPath::SET
                && nat_binary(p).is_none()
                && !matches!(p.text.as_str(), "Nat::succ" | "Nat::Succ")
                && sets.local(&p.text).is_none()
        }) {
            return Ok(None);
        }
    }
    let mut a = sets.parse(&mut args, 0)?;
    if head.text == "Set::Nonempty" {
        ensure!(args.is_empty(), "Set::Nonempty expects one set");
        a.resolve(a.ty)?;
        let ty = a.ty.element()?;
        let domain = sets.domain(ty, len)?;
        let name = sets.bind(ty);
        let x = Term {
            ty,
            value: Value::Local(len),
        };
        let body = sets.member(&x, &a, len + 1)?;
        sets.bound.pop();
        let u = sets.sort(ty)?;
        return Ok(Some(sets.b.quantifier(
            Quantifier::ExistsAt(u),
            name,
            domain,
            body,
        )?));
    }
    let mut b = sets.parse(&mut args, 0)?;
    ensure!(args.is_empty(), "unexpected set argument");
    let op = tokens[0].text.as_str();
    if op == ProofPath::COUNT {
        let (ty, value) = sets.initial(b)?;
        return Ok(Some(sets.equinum(&Term { ty, value }, &a, len)?));
    }
    if op == ProofPath::EQUINUM {
        return Ok(Some(sets.equinum(&a, &b, len)?));
    }
    if op == ProofPath::MEMBER {
        let ty =
            a.ty.set()
                .common(b.ty)
                .context("member expects an element and a set of that element type")?;
        a.resolve(ty.element()?)?;
        b.resolve(ty)?;
    } else if op != "==" || !a.ty.same_index_family(b.ty) {
        let ty =
            a.ty.common(b.ty)
                .filter(|ty| op == "==" || ty.sets > 0)
                .context(if op == "==" && a.ty.sets == 0 {
                    "equality expects two values of the same type"
                } else if op == "==" {
                    "set equality expects two sets of the same type"
                } else {
                    "subset expects two sets of the same type"
                })?;
        a.resolve(ty)?;
        b.resolve(ty)?;
    }
    Ok(Some(match op {
        "==" => {
            let ty = sets.domain(a.ty, len)?;
            let eq = if matches!(
                a.ty.base,
                Base::Generic(_) | Base::Function(_) | Base::Product(_) | Base::Subtype(_)
            ) {
                sets.equality(a.ty)?
            } else {
                eq
            };
            let lhs = sets.value(&a, len)?;
            let rhs = sets.value(&b, len)?;
            sets.b.apply(eq, &[ty, lhs, rhs])
        }
        ProofPath::SUBSET => sets.subset(&a, &b, len)?,
        _ => sets.member(&a, &b, len)?,
    }))
}

// Proof arguments use the same elaboration as statements. Re-read the result
// in the current telescope before unifying it with the requested type.
pub(super) fn data(
    b: &mut Builder,
    args: &[ProofPath],
    locals: &IndexMap<String, usize>,
    telescope: &[(NameId, ExprId)],
    nat: ExprId,
) -> Result<(ExprId, ExprId)> {
    let mut sets = Sets::new(b, nat, locals, telescope, &[]);
    let mut rest = args;
    let mut x = sets.parse(&mut rest, 0)?;
    ensure!(rest.is_empty(), "unexpected pair or set argument");
    // Inside a function argument there is no outer set relation to
    // propagate the common element type into an empty branch.
    if x.ty.sets > 0 {
        x.resolve(x.ty)?;
    }
    let ty = sets.domain(x.ty, locals.len())?;
    let value = sets.value(&x, locals.len())?;
    Ok((ty, value))
}
