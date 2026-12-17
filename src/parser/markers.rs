use super::{Parameter, Position, SourceFile, TypeName};
use crate::value::MarkerKind;
use std::collections::{BTreeMap, BTreeSet};

/// A set is the intersection of its inputs' lifetimes. An empty set
/// denotes 'static. Keep these constraints out of the marker's ABI layout.
#[derive(Clone, Default)]
pub struct MarkerLifetimes {
    pub inputs: BTreeMap<usize, BTreeSet<usize>>,
    pub output: Option<BTreeSet<usize>>,
}

impl TypeName {
    // The source annotation refines Ref<T> without changing its storage.
    pub fn marker_annotation(&self) -> Option<(&[String], TypeName)> {
        let Self::Applied {
            constructor,
            arguments,
        } = self
        else {
            return None;
        };
        let [Self::SourcedRef { sources, item }] = arguments.as_slice() else {
            return None;
        };
        let view = Self::Applied {
            constructor: "Ref".into(),
            arguments: vec![item.as_ref().clone()],
        };
        Some((
            sources,
            Self::Applied {
                constructor: constructor.clone(),
                arguments: vec![view],
            },
        ))
    }
}

impl MarkerLifetimes {
    pub fn is_empty(&self) -> bool {
        self.inputs.is_empty() && self.output.is_none()
    }

    pub(super) fn extract(
        params: &mut [Parameter<'_>],
        result: Option<&mut TypeName>,
    ) -> Result<Self, String> {
        let mut lifetimes = Self::default();
        for i in 0..params.len() {
            if let Some((names, ty)) = params[i].ty.as_ref().and_then(TypeName::marker_annotation) {
                lifetimes.inputs.insert(i, Self::resolve(params, names)?);
                params[i].ty = Some(ty);
            }
        }
        if let Some(result) = result {
            if let Some((names, ty)) = result.marker_annotation() {
                lifetimes.output = Some(Self::resolve(params, names)?);
                *result = ty;
            } else if !lifetimes.inputs.is_empty() {
                // A relay may leave Ref<T> elided if all matching marker
                // inputs carry the same lifetime.
                for (&index, sources) in &lifetimes.inputs {
                    if params[index].ty.as_ref() != Some(result) {
                        continue;
                    }
                    if lifetimes
                        .output
                        .as_ref()
                        .is_some_and(|prior| prior != sources)
                    {
                        return Err(
                            "ambiguous marker lifetime. Specify the result with ref[...]".into(),
                        );
                    }
                    lifetimes.output = Some(sources.clone());
                }
            }
        }
        Ok(lifetimes)
    }

    pub fn resolve(params: &[Parameter<'_>], names: &[String]) -> Result<BTreeSet<usize>, String> {
        if names == ["static"] {
            return Ok(BTreeSet::new());
        }
        names
            .iter()
            .map(|name| {
                params
                    .iter()
                    .position(|p| {
                        p.name == name
                            && name != "_"
                            && name != "static"
                            && (p.reference || p.mutable)
                    })
                    .ok_or_else(|| format!("marker source {name} must be a borrowed parameter"))
            })
            .collect()
    }
}

pub struct TypeAlias<'a> {
    pub name: &'a str,
    pub public: bool,
    pub pos: Position,
    pub parameters: Vec<&'a str>,
    pub target: TypeName,
}

impl SourceFile<'_> {
    // Rust module signatures are needed before the project's rustdoc pass.
    // Only canonical standard paths and their explicit imports are available then.
    fn imports_std_type(&self, name: &str, path: &[&str]) -> bool {
        name.split("::").eq(path.iter().copied())
            || self
                .imports
                .iter()
                .any(|i| i.alias == name && i.path == path)
    }

    pub fn phantom_data(&self, name: &str) -> bool {
        self.imports_std_type(name, &["std", "rust", "marker", "PhantomData"])
    }

    pub fn marker_kind(&self, alias: &TypeAlias<'_>) -> Option<MarkerKind> {
        let [parameter] = alias.parameters.as_slice() else {
            return None;
        };
        let TypeName::Applied {
            constructor,
            arguments,
        } = &alias.target
        else {
            return None;
        };
        if !self.phantom_data(constructor) {
            return None;
        }
        let [item] = arguments.as_slice() else {
            return None;
        };
        let param = TypeName::Named((*parameter).into());
        match item {
            t if *t == param => Some(MarkerKind::Covariant),
            TypeName::Applied {
                constructor,
                arguments,
            } if arguments.as_slice() == [param] => {
                if constructor == "#fn" {
                    Some(MarkerKind::Contravariant)
                } else if self.imports_std_type(constructor, &["std", "rust", "cell", "Cell"]) {
                    Some(MarkerKind::Invariant)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}
