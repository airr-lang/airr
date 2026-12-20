//! Keep the type tree intact so each instance prerequisite sees only
//! its own argument, including in e.g. Option<(List<A>, B)>.
use super::{Instances, MAX_DEPTH, part};
use airr_proof_ir::ProofPath;

#[derive(Clone, PartialEq)]
pub(in crate::modules::instances) struct Carrier {
    pub(super) head: String,
    pub(in crate::modules::instances) generic: bool,
    pub(super) children: Vec<Carrier>,
}

impl Carrier {
    pub(in crate::modules::instances) fn simple(name: &str, generic: bool) -> Self {
        Self {
            head: name.into(),
            generic,
            children: vec![],
        }
    }

    pub(super) fn applied(head: &str, children: Vec<Self>) -> Self {
        Self {
            head: head.into(),
            generic: children.iter().any(|c| c.generic),
            children,
        }
    }

    pub(in crate::modules::instances) fn name(&self) -> String {
        match &self.children[..] {
            [key, value] if self.head == "HashMap" => {
                format!("HashMap<{}, {}>", key.name(), value.name())
            }
            [left, right] => format!("({}, {})", left.name(), right.name()),
            [element] => format!("{}<{}>", self.head, element.name()),
            _ => self.head.clone(),
        }
    }

    pub(in crate::modules::instances) fn scalar(&self) -> bool {
        self.children.is_empty()
    }

    pub(in crate::modules::instances) fn from_domain(
        domain: &[ProofPath],
        generics: &[&str],
    ) -> Option<Self> {
        fn read(terms: &mut &[ProofPath], generics: &[&str], depth: usize) -> Option<Carrier> {
            if depth > MAX_DEPTH {
                return None;
            }
            let (p, rest) = terms.split_first()?;
            *terms = rest;
            let name = p.text.as_str();
            let family = match (name, p.arity) {
                (ProofPath::LIST, 1) => "List",
                (ProofPath::ARRAY, 1) => "Array",
                (ProofPath::OPTION, 1) => "Option",
                (ProofPath::HASH_SET, 1) => "HashSet",
                (ProofPath::HASH_MAP, 2) => "HashMap",
                (ProofPath::PRODUCT | ProofPath::PAIR, 2) => "Prod",
                (_, 0) if generics.contains(&name) || p.instance_carrier().is_some() => {
                    return Some(Carrier::simple(name, generics.contains(&name)));
                }
                _ => return None,
            };
            let children = (0..p.arity)
                .map(|_| read(terms, generics, depth + 1))
                .collect::<Option<_>>()?;
            Some(Carrier::applied(family, children))
        }
        let mut terms = domain;
        let ty = read(&mut terms, generics, 0)?;
        terms.is_empty().then_some(ty)
    }

    // Match the declared type against an operand. Each occurrence of a
    // parameter must select the same type, even inside a nested pair.
    pub(super) fn infer_parameters(
        &self,
        actual: Carrier,
        names: &[&str],
        slots: &mut [Option<Carrier>],
    ) -> bool {
        if self.scalar() && self.generic {
            let Some(i) = names.iter().position(|name| *name == self.head) else {
                return false;
            };
            return match &slots[i] {
                Some(known) => known == &actual,
                None => {
                    slots[i] = Some(actual);
                    true
                }
            };
        }
        self.head == actual.head
            && self.children.len() == actual.children.len()
            && self
                .children
                .iter()
                .zip(actual.children)
                .all(|(pattern, value)| pattern.infer_parameters(value, names, slots))
    }

    pub(in crate::modules::instances) fn emit(&self, token: usize, out: &mut Vec<ProofPath>) {
        let marker = match (self.head.as_str(), self.children.len()) {
            ("List", 1) => ProofPath::LIST,
            ("Array", 1) => ProofPath::ARRAY,
            ("Option", 1) => ProofPath::OPTION,
            ("HashMap", 2) => ProofPath::HASH_MAP,
            ("HashSet", 1) => ProofPath::HASH_SET,
            ("Prod", 2) => ProofPath::PRODUCT,
            (name, _) => name,
        };
        out.push(part(marker, self.children.len(), token));
        for child in &self.children {
            child.emit(token, out);
        }
    }
}

impl Instances<'_> {
    pub(in crate::modules) fn explicit_type(&self, args: &[ProofPath]) -> bool {
        let Some(p) = args.first() else { return false };
        if p.text == ProofPath::PAIR {
            return ProofPath::term_len(args)
                .ok()
                .and_then(|n| Carrier::from_domain(&args[..n], &self.generics))
                .is_some();
        }
        p.instance_carrier().is_some()
            || matches!(
                p.text.as_str(),
                ProofPath::LIST
                    | ProofPath::ARRAY
                    | ProofPath::OPTION
                    | ProofPath::PRODUCT
                    | ProofPath::HASH_MAP
                    | ProofPath::HASH_SET
            )
            || self.generics.contains(&p.text.as_str())
    }

    pub(in crate::modules::instances) fn operand_type(
        &self,
        terms: &[ProofPath],
        remaining: usize,
    ) -> Option<Carrier> {
        self.operand_at(terms, remaining, 0)
    }

    fn operand_at(&self, terms: &[ProofPath], remaining: usize, depth: usize) -> Option<Carrier> {
        if depth > MAX_DEPTH {
            return None;
        }
        let (p, rest) = terms.split_first()?;
        if let Some(ty) = self.types.get(&(p.text.as_str(), p.arity + remaining)) {
            return Some(ty.clone());
        }
        if remaining != 0 {
            return None;
        }
        let family = match (p.text.as_str(), p.arity) {
            ("List::get_elem_opt" | "Array::get_elem_opt" | "GetElem::get_elem_opt", 2)
            | ("List::get_elem" | "Array::get_elem" | "GetElem::get_elem", 3)
            | ("List::to_array" | "Array::to_list", 1)
            | ("Array::push", 2)
            | ("Array::extract", 3)
            | ("List::set", 3)
            | ("Array::set", 4) => {
                let arg = &rest[..ProofPath::term_len(rest).ok()?];
                let receiver = self.operand_at(arg, 0, depth + 1)?;
                let (owner, op) = p.text.split_once("::")?;
                if !matches!(receiver.head.as_str(), "List" | "Array")
                    || (owner != "GetElem" && owner != receiver.head)
                {
                    return None;
                }
                return Some(match op {
                    "get_elem" => receiver.children.into_iter().next()?,
                    "get_elem_opt" => Carrier::applied("Option", receiver.children),
                    "to_array" => Carrier::applied("Array", receiver.children),
                    "to_list" => Carrier::applied("List", receiver.children),
                    _ => receiver,
                });
            }
            ("Array::filter" | "List::filter", 2) => {
                let (_, data) = rest.split_at(ProofPath::term_len(rest).ok()?);
                let receiver =
                    self.operand_at(&data[..ProofPath::term_len(data).ok()?], 0, depth + 1)?;
                return (p.text.split_once("::")?.0 == receiver.head).then_some(receiver);
            }
            ("Array::size" | "List::length", 1) => return Some(Carrier::simple("Nat", false)),
            ("HashMap::empty", 2) | ("HashSet::empty", 1) => {
                let mut args = rest;
                let mut children = Vec::new();
                for _ in 0..p.arity {
                    let (ty, tail) = args.split_at(ProofPath::term_len(args).ok()?);
                    children.push(Carrier::from_domain(ty, &self.generics)?);
                    args = tail;
                }
                return Some(Carrier::applied(
                    if p.arity == 2 { "HashMap" } else { "HashSet" },
                    children,
                ));
            }
            ("HashMap::insert", 3 | 4)
            | ("HashMap::erase" | "HashSet::insert" | "HashSet::erase", 2 | 3) => {
                let short = if p.text == "HashMap::insert" { 3 } else { 2 };
                let rest = if p.arity > short {
                    &rest[ProofPath::term_len(rest).ok()?..]
                } else {
                    rest
                };
                let table =
                    self.operand_at(&rest[..ProofPath::term_len(rest).ok()?], 0, depth + 1)?;
                return (p.text.split_once("::")?.0 == table.head).then_some(table);
            }
            ("HashMap::get", 2 | 4) => {
                let mut args = rest;
                for _ in 0..p.arity - 2 {
                    args = &args[ProofPath::term_len(args).ok()?..];
                }
                let map =
                    self.operand_at(&args[..ProofPath::term_len(args).ok()?], 0, depth + 1)?;
                if map.head == "HashMap" {
                    return Some(Carrier::applied(
                        "Option",
                        vec![map.children.into_iter().nth(1)?],
                    ));
                }
                return None;
            }
            ("HashSet::contains", 2 | 4) => return Some(Carrier::simple("Bool", false)),
            (".0" | ".1", 1) => {
                let pair = self.operand_at(rest, 0, depth + 1)?;
                if pair.head != "Prod" {
                    return None;
                }
                return pair.children.into_iter().nth(usize::from(p.text == ".1"));
            }
            (ProofPath::PAIR, 2) => {
                let (left, right) = rest.split_at(ProofPath::term_len(rest).ok()?);
                return Some(Carrier::applied(
                    "Prod",
                    vec![
                        self.operand_at(left, 0, depth + 1)?,
                        self.operand_at(right, 0, depth + 1)?,
                    ],
                ));
            }
            ("Option::some" | "Option::none", 1) => "Option",
            ("List::cons", 2) | ("List::nil", 1) => "List",
            ("Bool::true" | "Bool::false", 0) => return Some(Carrier::simple("Bool", false)),
            ("UInt64::ofNat" | "UInt64::hash" | "Bool::hash", 1)
            | ("mixHash" | "List::hash" | "Option::hash", 2)
            | ("Prod::hash", 3) => {
                return Some(Carrier::simple("UInt64", false));
            }
            ("UInt64::toNat", 1) => return Some(Carrier::simple("Nat", false)),
            (_, 0) if p.text.as_bytes().first().is_some_and(u8::is_ascii_digit) => {
                return Some(Carrier::simple("Nat", false));
            }
            _ => return None,
        };
        let first = &rest[..ProofPath::term_len(rest).ok()?];
        let element = if matches!(p.text.as_str(), "List::nil" | "Option::none") {
            Carrier::from_domain(first, &self.generics)?
        } else {
            self.operand_at(first, 0, depth + 1)?
        };
        Some(Carrier::applied(family, vec![element]))
    }
}
