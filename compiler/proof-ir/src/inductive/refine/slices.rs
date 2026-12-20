//! Elaborate Slice::slice against the container and range types. The proof
//! model stores the selected sequence in Std.Slice. Every further range is
//! relative to that sequence, including an omitted upper bound.
use super::*;
use crate::frontend::ranges::{Bound, INTERVALS};

impl Attempt<'_> {
    pub(super) fn std_container(&mut self, head: Id) -> Result<bool> {
        let head = self.root(head)?;
        if let Part::Leaf(id) = self.parts[head]
            && let Expr::Const(name, _) = self.b.exprs[id.0]
        {
            return Ok(self.b.std_container_name(name));
        }
        Ok(false)
    }

    fn slice_call(&mut self, path: &str, u: LevelId, args: &[Id]) -> Result<Id> {
        let op = self.leaf(Expr::Const(self.global(path)?, Box::new([u])))?;
        self.applications(op, args)
    }

    // Read a slice through the same representation as its size, so a
    // proof about the outer sequence cannot justify an inner read.
    pub(super) fn slice_data(&mut self, value: Id, ty: Id) -> Result<Option<(Id, Id)>> {
        let Some((head, underlying)) = self.application(ty)? else {
            return Ok(None);
        };
        if !self.named_leaf(head, "Std.Slice")? {
            return Ok(None);
        }
        let Some((family, _)) = self.application(underlying)? else {
            bail!(Mismatch("expected a list or array slice".into()));
        };
        if !self.named_leaf(family, "Array")? && !self.named_leaf(family, "List")? {
            bail!(Mismatch("expected a list or array slice".into()));
        }
        let sort = self.carrier_level(underlying)?;
        let Level::Succ(u) = self.b.levels[sort.0] else {
            bail!("expected a slice representation in Type");
        };
        let data = self.slice_call("Std.Slice.internalRepresentation", u, &[underlying, value])?;
        Ok(Some((data, underlying)))
    }

    pub(super) fn fill_slice(
        &mut self,
        site: ApplicationSite<'_>,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        let size = site.text == "Slice::size";
        if size {
            ensure!(site.arity == 1, "Slice::size expects a slice");
        } else {
            ensure!(
                site.arity == 2,
                "Slice::slice expects a sequence and a range"
            );
        }
        let value = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        self.fill(value, ty, terms, 0, false, site.depth + 1, site.locals)?;
        let slice = self.slice_data(value, ty)?;
        ensure!(!size || slice.is_some(), "Slice::size expects a slice");
        let (data, container) = slice.unwrap_or((value, ty));
        let invalid = |a: &Self| Mismatch(format!("no Sliceable instance for {}", a.describe(ty)));
        let Some((family, element)) = self.application(container)? else {
            bail!(invalid(self));
        };
        let array = self.named_leaf(family, "Array")?;
        if !array && !self.named_leaf(family, "List")? {
            bail!(invalid(self));
        }
        let sort = self.carrier_level(element)?;
        let Level::Succ(u) = self.b.levels[sort.0] else {
            bail!("expected a sequence of elements in Type");
        };

        if size {
            let path = if array {
                "AirR.Array.size"
            } else {
                "List.length"
            };
            let n = self.slice_call(path, u, &[element, data])?;
            let nat = self.push(Part::Leaf(self.nat))?;
            self.unify(site.want, nat)?;
            return self.assign(site.slot, n);
        }
        // Rii.mk has no fields to infer the index from. Both supported
        // sequence instances require Nat, even for an empty range.
        let range = self.push(Part::Hole(None))?;
        let nat = self.push(Part::Leaf(self.nat))?;
        let kind = if terms.first().is_some_and(|p| p.text == "Rii::mk") {
            self.slice_call("Std.Rii", LevelId(0), &[nat])?
        } else {
            self.push(Part::Hole(None))?
        };
        self.fill(range, kind, terms, 0, false, site.depth + 1, site.locals)?;
        let Some((head, index)) = self.application(kind)? else {
            bail!(Mismatch(format!(
                "expected a slice range, got {}",
                self.describe(kind)
            )));
        };
        self.unify(nat, index)?;
        let mut shape = None;
        for r in INTERVALS {
            if self.named_leaf(head, r.path)? {
                shape = Some(r);
                break;
            }
        }
        let r = shape.context("expected a standard slice range")?;
        let mut bound = |field: &str, next: bool| -> Result<Id> {
            let path = format!("{}.{field}", r.path);
            let x = self.slice_call(&path, LevelId(0), &[nat, range])?;
            if !next {
                return Ok(x);
            }
            let add = self.leaf(Expr::Const(self.global("Nat.add")?, Box::new([])))?;
            let one = self.leaf(Expr::Nat("1".into()))?;
            self.applications(add, &[x, one])
        };
        let start = (r.lower != Bound::Unbounded)
            .then(|| bound("lower", r.lower == Bound::Open))
            .transpose()?;
        let stop = (r.upper != Bound::Unbounded)
            .then(|| bound("upper", r.upper == Bound::Closed))
            .transpose()?;

        let payload = if array {
            let start = match start {
                Some(x) => x,
                None => self.leaf(Expr::Nat("0".into()))?,
            };
            let stop = match stop {
                Some(y) => y,
                None => self.slice_call("AirR.Array.size", u, &[element, data])?,
            };
            self.slice_call("AirR.Array.extract", u, &[element, data, start, stop])?
        } else {
            let prefix = match stop {
                Some(y) => self.slice_call("AirR.List.take", u, &[element, y, data])?,
                None => data,
            };
            match start {
                Some(x) => self.slice_call("AirR.List.drop", u, &[element, x, prefix])?,
                None => prefix,
            }
        };
        let result = self.slice_call("Std.Slice.mk", u, &[container, payload])?;
        let actual = self.slice_call("Std.Slice", u, &[container])?;
        self.unify(site.want, actual)?;
        self.assign(site.slot, result)
    }
}
