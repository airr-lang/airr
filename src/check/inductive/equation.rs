//! Resolve data expressions in the declaring module. A parameter shadows
//! globals, and only the defining module supplies the logical name.
use super::{Family, constant_body, function_body};
use crate::{
    diagnostic::{Diagnostic, Position},
    modules::{Item, Project},
    parser::{ProofDecl, TypeName},
    value::{EnumType, Ty},
};
use airr_proof_ir::{
    Equation, EquationEvidence, Goal, IndexedProof, PredicateConstructor, ProofPath, Solution,
    Term, UnaryBody, UnaryEquation, UnarySymbol,
};
use indexmap::IndexMap;

fn numeral(path: &ProofPath, pos: Position) -> Result<usize, Diagnostic> {
    if path.arity == 0
        && let Ok(n) = path.text.parse()
    {
        return Ok(n);
    }
    Err(Diagnostic::new(
        "ProofError",
        pos,
        "expected a bounded Nat literal",
    ))
}

pub(in crate::check) fn prove_indexed(
    project: &Project<'_>,
    owner: usize,
    decl: &ProofDecl<'_>,
    proof: &IndexedProof<'_>,
) -> Result<Solution, Diagnostic> {
    let pos = |path: &ProofPath| decl.positions[path.token];
    let error =
        |pos, reason: &str| Diagnostic::new("ProofError", pos, format!("{}: {reason}", proof.name));
    let head = &proof.target[0];
    if matches!(
        project.resolve_item(owner, &head.text, pos(head), None)?,
        Some(Item::ProofImport(_))
    ) {
        return prove_application(project, owner, decl);
    }
    if !proof.parameters.is_empty() {
        return Err(error(
            decl.pos,
            "indexed proofs currently require a closed statement",
        ));
    }
    let [target, index] = proof.target.as_slice() else {
        return Err(error(decl.pos, "expected a proposition with one Nat index"));
    };
    let Some(Item::Predicate(m, i)) =
        project.resolve_item(owner, &target.text, pos(target), None)?
    else {
        return Err(error(pos(target), "expected an indexed proposition"));
    };
    let p = &project.modules[m].file.predicates[i];
    let nat = p
        .family
        .as_nat()
        .ok_or_else(|| error(pos(target), "expected a Nat-indexed proposition"))?;
    let goal = numeral(index, pos(index))?;
    let mut terms = proof.evidence.iter();
    let mut steps = Vec::new();
    loop {
        let ctor = terms
            .next()
            .ok_or_else(|| error(decl.evidence, "missing proof constructor"))?;
        let Some(Item::ProofConstructor(module, family, tag)) =
            project.resolve_item(owner, &ctor.text, pos(ctor), None)?
        else {
            return Err(error(pos(ctor), "expected a proof constructor"));
        };
        if (module, family) != (m, i) {
            return Err(error(
                pos(ctor),
                "constructor belongs to a different proof family",
            ));
        }
        match nat.constructors[tag] {
            PredicateConstructor::Base(..) if ctor.arity == 0 && terms.len() == 0 => break,
            PredicateConstructor::Step { .. } if ctor.arity == 2 => {
                let arg = terms
                    .next()
                    .ok_or_else(|| error(pos(ctor), "missing step index"))?;
                steps.push(numeral(arg, pos(arg))?);
            }
            _ => {
                return Err(error(
                    pos(ctor),
                    "wrong number of arguments for proof constructor",
                ));
            }
        }
    }
    nat.prove(
        &project.proof_name(m, p.name),
        &project.proof_name(owner, proof.name),
        goal,
        &steps,
    )
    .map_err(|e| {
        error(
            decl.evidence,
            &format!("cannot prove {}({goal}): {}", target.text, e.root_cause()),
        )
    })
}

pub(in crate::check) fn open_equation(
    project: &Project<'_>,
    owner: usize,
    decl: &ProofDecl<'_>,
    eq: &Equation<'_>,
) -> Result<(Goal, Option<Term>), Diagnostic> {
    if let Some(parameter) = eq.generic {
        return super::generic::open(project, owner, decl, eq, parameter);
    }
    let pos = |path: &ProofPath| decl.positions[path.token];
    let error = |pos: Position, message: String| {
        Diagnostic::new("ProofError", pos, format!("{}: {message}", eq.name))
    };
    let mut layout = None;
    let mut unify = |ty: EnumType, path: &ProofPath| {
        let expected = layout.get_or_insert_with(|| ty.clone());
        if *expected != ty {
            return Err(error(
                pos(path),
                format!(
                    "{} belongs to a different data family, expected {}",
                    path.text, expected.0.name
                ),
            ));
        }
        Ok(())
    };
    for param in eq.parameters.values() {
        let path = &param.path;
        let ty = TypeName::Named(path.text.clone());
        let data = match project.resolve_type(owner, &ty, pos(path), None)? {
            Ty::Enum(data) => data,
            Ty::Nat => project.nat_layout(pos(path))?,
            _ => {
                return Err(error(
                    pos(path),
                    format!("expected a data enum, got {}", path.text),
                ));
            }
        };
        unify(data, path)?;
    }
    let mut definitions: IndexMap<String, (Item, UnaryBody)> = IndexMap::new();
    let mut literal = None;
    let mut resolve = |chain: &[ProofPath]| -> Result<Vec<UnarySymbol>, Diagnostic> {
        let mut result = Vec::with_capacity(chain.len());
        for (i, path) in chain.iter().enumerate() {
            let call = i + 1 < chain.len();
            let text = &path.text;
            let arity = || error(pos(path), format!("wrong number of arguments for {text}"));
            if path.arity != usize::from(call) {
                return Err(arity());
            }
            if text.starts_with(|c: char| c.is_ascii_digit()) {
                literal = Some(pos(path));
                if call || !text.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(arity());
                }
                let digits = text.trim_start_matches('0');
                result.push(UnarySymbol::Numeral(
                    if digits.is_empty() { "0" } else { digits }.into(),
                ));
                continue;
            }
            if let Some(local) = eq.parameters.get_index_of(text.as_str()) {
                if call {
                    return Err(arity());
                }
                result.push(UnarySymbol::Local(local));
                continue;
            }
            let item = project.resolve_item(owner, text, pos(path), None)?;
            let name = match item {
                Some(Item::Variant(m, index, tag)) => {
                    let data = &project.modules[m].file.enums[index];
                    if !data.parameters.is_empty() {
                        return Err(error(
                            pos(path),
                            format!("expected a non-generic enum, got {}", data.name),
                        ));
                    }
                    let (variant, fields) = &data.variants[tag];
                    if fields.len() != usize::from(call) {
                        return Err(arity());
                    }
                    unify(project.enum_type(m, index, vec![], &mut vec![])?, path)?;
                    format!("{}.{variant}", project.proof_name(m, data.name))
                }
                Some(item @ (Item::Constant(m, index) | Item::Function(m, index))) => {
                    let file = &project.modules[m].file;
                    let function = matches!(item, Item::Function(..));
                    if call != function {
                        return Err(arity());
                    }
                    let label = if function {
                        file.functions[index].name
                    } else {
                        file.constants[index].name
                    };
                    let name = project.proof_name(m, label);
                    if let Some((prior, _)) = definitions.get(&name) {
                        if *prior != item {
                            return Err(error(pos(path), format!("ambiguous logical name {name}")));
                        }
                    } else {
                        let (data, body) = if function {
                            function_body(project, m, index)?
                        } else {
                            constant_body(project, m, index)?
                        };
                        unify(data, path)?;
                        definitions.insert(name.clone(), (item, body));
                    }
                    name
                }
                _ => {
                    return Err(error(
                        pos(path),
                        format!("expected a data expression, got {text}"),
                    ));
                }
            };
            result.push(UnarySymbol::Global(name));
        }
        Ok(result)
    };
    let name = project.proof_name(owner, eq.name);
    let equation = UnaryEquation {
        name: &name,
        binders: eq.parameters.keys().copied().collect(),
        lhs: resolve(&eq.lhs)?,
        rhs: resolve(&eq.rhs)?,
    };
    let explicit = match &eq.evidence {
        EquationEvidence::Refl(term) => Some(resolve(term)?),
        EquationEvidence::Strategy(_) => None,
        EquationEvidence::Apply(_) => unreachable!("imported theorem application"),
    };
    if let Some(at) = literal {
        let standard = project.nat_layout(at)?;
        if layout.as_ref().is_some_and(|ty| ty != &standard) || project.nat_shadowed(owner, at)? {
            return Err(error(
                at,
                "Nat literal cannot be used with a user-defined family".into(),
            ));
        }
        layout = Some(standard);
    }
    let layout = layout.ok_or_else(|| error(decl.pos, "missing data family".into()))?;
    let family = Family::new(project, &layout).map_err(|e| error(decl.pos, e.to_string()))?;
    let defs = definitions
        .iter()
        .map(|(name, (_, body))| (name.as_str(), body.clone()));
    equation
        .open(&family.path, family.variants, defs, explicit.as_deref())
        .map_err(|e| error(decl.pos, format!("{e:#}")))
}

#[cfg(not(feature = "compiler"))]
pub(in crate::check) fn prove_application(
    _: &Project<'_>,
    _: usize,
    decl: &ProofDecl<'_>,
) -> Result<Solution, Diagnostic> {
    Err(Diagnostic::new(
        "ProofError",
        decl.evidence,
        "external proof libraries require the native compiler",
    ))
}

#[cfg(feature = "compiler")]
pub(in crate::check) fn prove_application(
    project: &Project<'_>,
    owner: usize,
    decl: &ProofDecl<'_>,
) -> Result<Solution, Diagnostic> {
    use airr_proof_ir::{Application, ProofSource, Symbol};
    let name = decl.proof.name();
    let pos = |p: &ProofPath| decl.positions[p.token];
    let error = |position, message: String| {
        Diagnostic::new("ProofError", position, format!("{name}: {message}"))
    };
    let (params, lhs, rhs, terms) = match &decl.proof {
        ProofSource::Indexed(p) => (&p.parameters, &p.target, None, &p.evidence),
        ProofSource::Equation(Equation {
            generic,
            parameters,
            lhs,
            rhs,
            evidence: EquationEvidence::Apply(terms),
            ..
        }) => {
            if generic.is_some() {
                return Err(error(
                    decl.pos,
                    "imported applications currently require concrete parameters".into(),
                ));
            }
            (parameters, lhs, Some(rhs.as_slice()), terms)
        }
        _ => unreachable!("expected imported theorem application"),
    };
    let natural = |path: &ProofPath| {
        let valid = match project.resolve_item(owner, &path.text, pos(path), None)? {
            Some(Item::Enum(m, i)) => project.is_std_enum(m, i, "Nat"),
            None => path.text == "Nat",
            _ => false,
        };
        if !valid {
            return Err(error(pos(path), "expected standard Nat".into()));
        }
        Ok(())
    };
    let mut parameters = vec![];
    for (&name, ty) in params {
        natural(&ty.path)?;
        if let Some(result) = &ty.function_result {
            natural(result)?;
        }
        parameters.push((name, ty.function_result.is_some()));
    }
    let imported = |p: &ProofPath| {
        let Some(Item::ProofImport(id)) = project.resolve_item(owner, &p.text, pos(p), None)?
        else {
            return Err(error(
                pos(p),
                format!("expected an imported proof declaration, got {}", p.text),
            ));
        };
        project
            .proof_symbol(id)
            .map_err(|e| error(pos(p), format!("{e:#}")))
    };
    let (package, source, root) = imported(&terms[0])?;
    let env = project
        .proof_environment(source, root)
        .map_err(|e| error(decl.evidence, format!("{e:#}")))?;
    let expression = |paths: &[ProofPath]| {
        paths
            .iter()
            .map(|p| {
                if let Some(i) = params.get_index_of(p.text.as_str()) {
                    return Ok(Symbol::Local(i, p.arity));
                }
                match p.text.as_str() {
                    "+" => return Ok(Symbol::Add),
                    "*" => return Ok(Symbol::Mul),
                    _ => {}
                }
                if p.arity == 0 && p.text.bytes().all(|b| b.is_ascii_digit()) {
                    return Ok(Symbol::Numeral(p.text.clone()));
                }
                let (origin, file, name) = imported(p)?;
                if package != origin {
                    return Err(error(
                        pos(p),
                        "cannot combine declarations from independent proof packages".into(),
                    ));
                }
                if file != source {
                    let other = project
                        .proof_environment(file, name)
                        .map_err(|e| error(pos(p), format!("{e:#}")))?;
                    let digest = |data: &airr_proof_ir::Pending| {
                        data.graph().find(name).map(|n| n.transitive)
                    };
                    if digest(env).is_none_or(|d| Some(d) != digest(other)) {
                        return Err(error(
                            pos(p),
                            format!("conflicting proof dependency {name}"),
                        ));
                    }
                }
                Ok(Symbol::Global(name.into(), p.arity))
            })
            .collect::<Result<Vec<_>, Diagnostic>>()
    };
    env.prove_application_with_policy(
        &Application {
            name: &project.proof_name(owner, name),
            parameters,
            lhs: expression(lhs)?,
            rhs: rhs.map(expression).transpose()?,
            proof: expression(terms)?,
        },
        project.proof_options(),
    )
    .inspect_err(|e| project.rejected_proof(&project.proof_name(owner, name), e))
    .map_err(|e| error(decl.evidence, format!("{e:#}")))
}
