//! Infer the fixed element parameter from the declaration, never from a
//! concrete example. Keep the nominal list and natural families distinct.
use super::{Diagnostic, EnumType, Family, Position, Project, Ty, error, list, list_variants};
use crate::{
    modules::Item,
    parser::{ProofDecl, TypeName},
};
use airr_proof_ir::{
    DataSort, Equation, EquationEvidence, GenericEquation, GenericSymbol, Goal, ListBody,
    ListEnvironment, ProofPath, Term,
};
use indexmap::IndexMap;
use std::collections::HashMap;

#[derive(Default)]
struct Families {
    list: Option<(String, EnumType)>,
    natural: Option<(String, EnumType)>,
}

impl Families {
    fn register(
        &mut self,
        project: &Project<'_>,
        data: &EnumType,
        element: &Ty,
        pos: Position,
    ) -> Result<DataSort, Diagnostic> {
        let invalid =
            |msg: &str| Diagnostic::new("ProofError", pos, format!("{}: {msg}", data.0.name));
        let (slot, sort) = match data.0.arguments.as_slice() {
            [] => (&mut self.natural, DataSort::Natural),
            [x] if x == element => (&mut self.list, DataSort::List),
            _ => return Err(invalid("expected a list with the fixed element type")),
        };
        if let Some((_, prior)) = slot {
            if prior != data {
                return Err(invalid("different data family in equation"));
            }
        } else {
            let owner = project
                .modules
                .iter()
                .position(|m| m.identity == data.0.module)
                .ok_or_else(|| invalid("missing module"))?;
            *slot = Some((project.proof_name(owner, &data.0.name), data.clone()));
        }
        Ok(sort)
    }

    fn environment(
        &self,
        project: &Project<'_>,
        element: &Ty,
    ) -> anyhow::Result<ListEnvironment<'_>> {
        let mut env = ListEnvironment::default();
        if let Some((name, data)) = &self.list {
            env.list = Some((name, list_variants(data, element)?));
        }
        if let Some((name, data)) = &self.natural {
            env.natural = Some((name, Family::new(project, data)?.variants));
        }
        Ok(env)
    }

    fn function(
        &mut self,
        project: &Project<'_>,
        m: usize,
        i: usize,
        element: &Ty,
        pos: Position,
    ) -> Result<ListBody, Diagnostic> {
        let def = list::definition(project, m, i, element)?;
        self.register(project, &def.list, element, pos)?;
        if let Some(n) = def.natural {
            self.register(project, &n, element, pos)?;
        }
        Ok(def.body)
    }
}

#[cfg(feature = "compiler")]
pub(super) fn emit(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<String, Diagnostic> {
    let f = &project.modules[owner].file.functions[index];
    let mut families = Families::default();
    let element = Ty::type_parameter("T");
    let body = families.function(project, owner, index, &element, f.pos)?;
    families
        .environment(project, &element)
        .and_then(|env| env.emit_definition(&project.proof_name(owner, f.name), body))
        .map_err(|e| error(project, owner, f.pos, f.name, e))
}

pub(super) fn open(
    project: &Project<'_>,
    owner: usize,
    decl: &ProofDecl<'_>,
    eq: &Equation<'_>,
    parameter: &str,
) -> Result<(Goal, Option<Term>), Diagnostic> {
    let mut families = Families::default();
    let element = Ty::type_parameter(parameter);
    let bindings = HashMap::from([(parameter.to_owned(), element.clone())]);
    let mut binders = vec![];
    for (&name, param) in &eq.parameters {
        let pos = decl.positions[param.path.token];
        let ty = match param.argument {
            Some(arg) => TypeName::Applied {
                constructor: param.path.text.clone(),
                arguments: vec![TypeName::Named(arg.into())],
            },
            None => TypeName::Named(param.path.text.clone()),
        };
        let sort = match project.bound_type(owner, &ty, &bindings, None, pos)? {
            ty if ty == element => DataSort::Element,
            Ty::Enum(data) => families.register(project, &data, &element, pos)?,
            Ty::Nat => families.register(project, &project.nat_layout(pos)?, &element, pos)?,
            _ => {
                return Err(error(
                    project,
                    owner,
                    pos,
                    eq.name,
                    "expected element, list or natural number",
                ));
            }
        };
        binders.push((name, sort));
    }
    let mut defs: IndexMap<String, (Item, ListBody)> = IndexMap::new();
    let mut expression =
        |paths: &[ProofPath]| -> Result<(Vec<GenericSymbol>, DataSort), Diagnostic> {
            let mut terms = Vec::new();
            let mut output = None;
            for path in paths {
                let pos = decl.positions[path.token];
                let text = &path.text;
                let invalid =
                    |why: &str| error(project, owner, pos, eq.name, format!("{text}: {why}"));
                let arity = |n: usize| {
                    if n == path.arity {
                        Ok(())
                    } else {
                        Err(invalid("wrong number of arguments"))
                    }
                };
                if let Some(i) = eq.parameters.get_index_of(text.as_str()) {
                    arity(0)?;
                    output.get_or_insert(binders[i].1);
                    terms.push(GenericSymbol::Local(i));
                    continue;
                }
                let (name, sort) = match project.resolve_item(owner, text, pos, None)? {
                    Some(Item::Variant(m, index, tag)) => {
                        let data = &project.modules[m].file.enums[index];
                        let args = match data.parameters.len() {
                            0 => vec![],
                            1 => vec![element.clone()],
                            _ => return Err(invalid("expected at most one type parameter")),
                        };
                        let (variant, fields) = &data.variants[tag];
                        arity(fields.len())?;
                        let layout = project.enum_type(m, index, args, &mut vec![])?;
                        let sort = families.register(project, &layout, &element, pos)?;
                        (
                            format!("{}.{variant}", project.proof_name(m, data.name)),
                            sort,
                        )
                    }
                    Some(item @ Item::Function(m, i)) => {
                        let f = &project.modules[m].file.functions[i];
                        arity(f.parameters.len())?;
                        let name = project.proof_name(m, f.name);
                        let body = if let Some(&(prior, body)) = defs.get(&name) {
                            if prior != item {
                                return Err(invalid("ambiguous logical name"));
                            }
                            body
                        } else {
                            let body = families.function(project, m, i, &element, pos)?;
                            defs.insert(name.clone(), (item, body));
                            body
                        };
                        (name, body.output())
                    }
                    _ => return Err(invalid("expected a data expression")),
                };
                output.get_or_insert(sort);
                terms.push(GenericSymbol::Global(name, path.arity));
            }
            Ok((
                terms,
                output
                    .ok_or_else(|| error(project, owner, decl.pos, eq.name, "empty expression"))?,
            ))
        };
    let (lhs, output) = expression(&eq.lhs)?;
    let (rhs, _) = expression(&eq.rhs)?;
    let explicit = match &eq.evidence {
        EquationEvidence::Refl(term) => Some(expression(term)?.0),
        EquationEvidence::Strategy(_) => None,
        EquationEvidence::Apply(_) => unreachable!("imported theorem application"),
    };
    let name = project.proof_name(owner, eq.name);
    let equation = GenericEquation {
        name: &name,
        parameter,
        binders,
        output,
        lhs,
        rhs,
    };
    let definitions = defs.iter().map(|(name, (_, body))| (name.as_str(), *body));
    families
        .environment(project, &element)
        .and_then(|env| env.open(&equation, definitions, explicit.as_deref()))
        .map_err(|e| error(project, owner, decl.pos, eq.name, e))
}
