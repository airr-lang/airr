//! A sequence stores whole element identities. A field projection is a
//! function of that identity, shared by every snapshot in the same VC.
use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub(in crate::check::contracts) struct Views {
    layouts: HashMap<String, Ty>,
    pub(in crate::check::contracts) columns: BTreeMap<String, Column>,
    pub(in crate::check::contracts) ranges: Vec<V>,
}

#[derive(Clone, serde::Serialize)]
pub(in crate::check::contracts) struct Column {
    values: V,
    #[serde(skip_serializing_if = "Option::is_none")]
    lengths: Option<V>,
}

impl Views {
    // Keep actual types, including substitutions and module identity.
    // A type parameter with the same spelling as a record stays opaque.
    pub(in crate::check::contracts) fn register(
        &mut self,
        project: &Project<'_>,
        ty: &Ty,
        pos: Position,
    ) -> Result<String, Diagnostic> {
        let key = element_key(project, ty, pos)?;
        if matches!(ty, Ty::Enum(_)) {
            self.layouts
                .entry(key.clone())
                .or_insert_with(|| ty.clone());
        }
        if let Ty::Struct(layout) = ty
            && ty.parameter_name().is_none()
            && !self.layouts.contains_key(&key)
        {
            self.layouts.insert(key.clone(), ty.clone());
            for field in &layout.0.fields {
                let element = field.ty.vector_element();
                let nested = element.as_ref().unwrap_or(&field.ty);
                if matches!(nested, Ty::Struct(_)) {
                    self.register(project, nested, pos)?;
                }
            }
        }
        Ok(key)
    }

    pub(in crate::check::contracts) fn layout(&self, key: &str) -> Option<&Ty> {
        self.layouts.get(key)
    }
}

impl Solver {
    // These maps can be total outside the image of actual record identities.
    // Only the scalar type bounds are known there, never a record invariant.
    fn column(&mut self, name: String, ty: Option<&Ty>) -> Column {
        if let Some(column) = self.views.columns.get(&name) {
            return column.clone();
        }
        let values = self.fresh(Sort::Array);
        let element = ty.and_then(Ty::vector_element);
        let lengths = element.as_ref().map(|_| self.fresh(Sort::Array));
        if let Some(lengths) = &lengths {
            let i = self.fresh(Sort::Int);
            self.views
                .ranges
                .push(i.forall(lengths.read(&i).between(0, i64::MAX)));
        }
        if let Some(cell) = element.as_ref().or(ty)
            && cell.integer_bits().is_some()
        {
            let i = self.fresh(Sort::Int);
            self.views
                .ranges
                .push(i.forall(machine::range(cell, &values.read(&i))));
        }
        let column = Column { values, lengths };
        self.views.columns.insert(name, column.clone());
        column
    }
}

impl Verifier<'_, '_> {
    pub(super) fn projected_record(
        &mut self,
        ty: &Ty,
        id: V,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let (Ty::Struct(layout), Some(Item::Struct(m, i))) = (ty, self.project.nominal_item(ty))
        else {
            return Err(error(pos, "expected a record element"));
        };
        let mut record = Record {
            decl: (m, i),
            arguments: record_arguments(self.project, &layout.0.arguments, pos)?,
            fields: Env::new(),
            identity: Some(id),
        };
        self.bind_element_fields(&mut record, pos)?;
        Ok(Term::Record(Box::new(record)))
    }

    // A concrete formal reads the same snapshot as the indexed expression.
    // A generic formal must keep the opaque identity instead.
    pub(in crate::check::contracts) fn project_record_argument(
        &mut self,
        owner: usize,
        f: &Function<'_>,
        formal: &TypeName,
        arg: &mut Term,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if let Term::Element(key, id) = arg
            && let Some(ty) = self.solver.views.layout(key).cloned()
            && !matches!(formal, TypeName::Named(t) if f.generics.contains(&t.as_str()))
            && declaration(self.project, owner, formal, f.pos)?.is_some()
        {
            *arg = self.projected_record(&ty, id.clone(), pos)?;
        }
        Ok(())
    }

    fn project_field(
        &mut self,
        key: &str,
        id: &V,
        name: &str,
        ty: &Ty,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        if let Some(shape) = self.field_choice(ty, pos)? {
            let mut read = |part: &str, ty: Option<&Ty>| {
                self.solver
                    .column(format!("{key}.{name}#{part}"), ty)
                    .values
                    .read(id)
            };
            let tag = read("tag", None).eqv(1);
            return Ok(shape.term(tag, read));
        }
        let column = self.solver.column(format!("{key}.{name}"), Some(ty));
        if let Some(element) = ty.vector_element() {
            let len = column.lengths.unwrap().read(id);
            // Each identity gets a disjoint interval of mathematical
            // addresses. Valid indices are nonnegative and below 2^63.
            // The offset is never computed by the executable program.
            let data = column.values.offset(id.times(1i128 << 63));
            return Ok(Term::Seq(Seq {
                counts: data.counts(&len),
                data,
                len,
                element: element_key(self.project, &element, pos)?,
            }));
        }
        let value = column.values.read(id);
        Ok(match ty {
            Ty::I64 => Term::Int(value),
            Ty::Bool => Term::Bool(value.eqv(1)),
            t if t.unsigned_bits().is_some() => Term::Word(t.clone(), value),
            Ty::Struct(_) => Term::Element(element_key(self.project, ty, pos)?, value),
            _ => {
                return Err(error(
                    pos,
                    format!("unsupported element field {name}: {ty:?}"),
                ));
            }
        })
    }

    pub(in crate::check::contracts) fn element_field(
        &mut self,
        key: &str,
        id: &V,
        name: &str,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let ty = self.solver.views.layout(key).ok_or_else(|| {
            error(
                pos,
                format!("cannot read field {name} of opaque element {key}"),
            )
        })?;
        self.project.check_field(self.owner, ty, name, pos)?;
        let field = ty
            .fields()
            .and_then(|fs| fs.iter().find(|f| f.name == name))
            .ok_or_else(|| error(pos, format!("unknown field {name}")))?
            .ty
            .clone();
        self.project_field(key, id, name, &field, pos)
    }

    // An immutable proof parameter can also be an element of another
    // parameter. Its ordinary reads must then use the same projections.
    pub(in crate::check::contracts) fn bind_element_fields(
        &mut self,
        record: &mut Record,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if let Some(Term::Element(key, id)) = record.element()
            && let Some(Ty::Struct(layout)) = self.solver.views.layout(&key).cloned()
        {
            for field in &layout.0.fields {
                let term = self.project_field(&key, &id, &field.name, &field.ty, pos)?;
                record.fields.insert(field.name.clone(), term);
            }
        }
        Ok(())
    }
}
