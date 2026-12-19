//! An activation suggestion belongs to a particular ProofError. A caught
//! failure, abandoned branch or successful retry cannot leave a global hint.
use super::*;

pub(super) struct Failure {
    pub(super) message: String,
    pub(super) hint: Option<WorkerHint>,
}

impl Failure {
    pub(super) fn plain(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            hint: None,
        }
    }

    pub(super) fn value(self) -> Value {
        let hint = match self.hint {
            Some(hint) => vec![
                Value::String(hint.name.into()),
                Value::String(hint.capability.into()),
                Value::String(hint.strategy.unwrap_or_default().into()),
            ],
            None => vec![],
        };
        Value::Struct(
            error_type(),
            Values(vec![
                Value::String(self.message.into()),
                Value::Vector(Element::String, Values(hint)),
            ]),
        )
    }

    pub(super) fn from_fields(fields: &Values) -> Option<Self> {
        let [Value::String(message), Value::Vector(Element::String, hint)] = &fields.0[..] else {
            return None;
        };
        let hint = match &hint.0[..] {
            [] => None,
            [
                Value::String(name),
                Value::String(capability),
                Value::String(strategy),
            ] => Some(WorkerHint {
                name: name.to_string(),
                device: "cpu".into(),
                capability: capability.to_string(),
                strategy: Some(strategy.to_string()),
            }),
            _ => return None,
        };
        Some(Self {
            message: message.to_string(),
            hint,
        })
    }
}

/// A strategy can describe a capability, never an executable or a command.
/// Only the native compiler offers a binding option.
pub(super) fn suggestion(args: &[&Value], search: &Search) -> Checked<Option<WorkerHint>> {
    let [
        _,
        _,
        Value::String(name),
        Value::String(capability),
        Value::String(strategy),
    ] = args
    else {
        bail!("invalid worker suggestion")
    };
    let bound = search.has_worker(name)?;
    ensure!(
        !capability.trim().is_empty()
            && capability.len() <= 96
            && capability
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b' ' | b'_' | b'-')),
        "expected a short worker capability label"
    );
    ensure!(
        strategy.len() <= 256
            && strategy
                .split("::")
                .all(|part| offload::logical_name(part) && !part.as_bytes()[0].is_ascii_digit()),
        "expected a proof strategy name"
    );
    if bound || !cfg!(all(feature = "compiler", target_os = "linux")) {
        return Ok(None);
    }
    Ok(Some(WorkerHint {
        name: name.to_string(),
        device: "cpu".into(),
        capability: capability.to_string(),
        strategy: Some(strategy.to_string()),
    }))
}
