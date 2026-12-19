//! Link a counter and a private call to a writable prefix. The original
//! verified procedure and all of its call obligations remain mandatory.
use super::*;
#[cfg(feature = "compiler")]
use crate::modules::{FunctionId, Project};
use airr_proof_ir::vc::prefix::Site;
pub(super) use airr_proof_ir::vc::prefix::Access;
#[cfg(feature = "compiler")]
use airr_proof_ir::vc::{
    counting,
    prefix::{Loop, Target},
};

#[derive(Default)]
pub(super) struct Footprint {
    pub in_body: bool,
    pub unsupported: bool,
    pub bindings: HashMap<String, Vec<Position>>,
    pub lengths: Vec<Position>,
    sites: Vec<Site>,
}

impl Footprint {
    pub fn access(&mut self, pos: Position, access: Access) {
        // Tests, preheaders and exits do not have the loop guard in scope.
        self.unsupported |= !self.in_body;
        self.sites.push(Site {
            line: pos.line,
            column: pos.column,
            access,
        });
    }
}

#[cfg(feature = "compiler")]
pub(super) struct Body {
    context: Conditions,
    parameters: Env,
    counter: String,
    round: Loop,
    footprint: Footprint,
    call: Option<(Position, Env)>,
}

#[cfg(feature = "compiler")]
impl Verifier<'_, '_> {
    pub(super) fn prefix_body(
        &mut self,
        r: &recurrence::Recurrence,
        p: &counting::Loop,
    ) -> Option<Box<Body>> {
        let footprint = self.footprint.take()?;
        if footprint.unsupported
            || self.checked.needs_length
            || self
                .checked
                .sites
                .iter()
                .any(|(_, op)| *op == Operator::Slice)
        {
            return None;
        }
        let call = match &self.solver.calls[..] {
            [] => None,
            [c] => Some((c.position, c.arguments.clone())),
            _ => return None,
        };
        let mut context = self.solver.conditions.clone();
        context.goals.clear();
        Some(Box::new(Body {
            context,
            parameters: self.old.clone(),
            counter: r.counter.clone(),
            round: Loop {
                initial: p.initial.clone(),
                head: p.head.clone(),
                guard: p.guard.clone(),
                next: p.next.clone(),
            },
            footprint,
            call,
        }))
    }
}

#[derive(Clone, serde::Serialize)]
pub(crate) struct Rewrite {
    pub caller: String,
    pub buffer: String,
    pub counter: String,
    pub initialize: Position,
    pub update: Position,
    pub call: Position,
    pub helper: String,
    pub definition: Position,
    pub slice: String,
    pub limit: String,
}

#[cfg(feature = "compiler")]
pub(super) struct Request<'a> {
    pub plan: Rewrite,
    pub target: Target,
    pub caller: &'a Conditions,
    pub callee: &'a Conditions,
}

// All dropped expressions must be plain names or the initial length.
// No evaluation of a receiver, index or user comparison may disappear.
#[cfg(feature = "compiler")]
pub(super) fn request<'a>(
    session: &'a ContractSession,
    project: &Project<'_>,
    f: &Function<'_>,
) -> Option<Request<'a>> {
    let source = session.verified(0, f)?;
    let outer = source.prefix.as_deref()?;
    let (at, args) = outer.call.as_ref()?;
    let FunctionId::Free(0, index) = *source.calls.get(at)? else {
        return None;
    };
    let helper = project.modules[0].file.functions.get(index)?;
    let verified = session.verified(0, helper)?;
    let inner = verified.prefix.as_deref()?;
    let ([xs], [slice, limit]) = (&f.parameters[..], &helper.parameters[..]) else {
        return None;
    };
    if !xs.mutable
        || !f.contract.slices.is_empty()
        || helper.is_module_export()
        || !slice.mutable
        || limit.mutable
        || limit.reference
        || !matches!(&limit.ty, Some(TypeName::Named(n)) if n == "i64")
        || !helper.contract.slices.contains_key(slice.name)
        || !ordered_sequence(helper)
        || !ordered_parameter(project, 0, helper, helper.generics[0])
        || !verified.reassigned.is_empty()
        || inner.call.is_some()
        || !inner.footprint.lengths.is_empty()
        || !outer.footprint.sites.is_empty()
        || inner.footprint.sites.is_empty()
    {
        return None;
    }
    let Term::Seq(original) = outer.parameters.get(xs.name)? else {
        return None;
    };
    let Term::Seq(actual) = args.get(slice.name)? else {
        return None;
    };
    if actual.len != original.len {
        return None;
    }
    let Term::Int(argument) = args.get(limit.name)? else {
        return None;
    };
    let Term::Int(bound) = inner.parameters.get(limit.name)? else {
        return None;
    };
    let counter = &outer.counter;
    let [init, update] = outer.footprint.bindings.get(counter)?.as_slice() else {
        return None;
    };
    let [len] = outer.footprint.lengths.as_slice() else {
        return None;
    };
    let initial = f.body.iter().position(|s| s.position() == Some(*init))?;
    let [
        (Expr::Callee { dotted: true, .. }, _),
        (
            Expr::Call {
                dotted: true, name, ..
            },
            pos,
        ),
    ] = &f.body[initial].expression[..]
    else {
        return None;
    };
    if pos != len || name.as_ref() != format!("{}::len", xs.name) {
        return None;
    }
    let statements = f.body[initial + 1..]
        .iter()
        .find_map(|s| match &s.expression[..] {
            [(Expr::While { body, .. }, _)] => Some(body),
            _ => None,
        })?;
    let (call_index, site) = statements.iter().enumerate().find_map(|(i, s)| {
        let c = call::direct(&s.expression)?;
        (c.at == *at).then_some((i, c))
    })?;
    if !matches!(&site.args[..], [(_,[(Expr::Name(a),_)]),(_,[(Expr::Name(b),_)])]
        if a == xs.name && b == counter)
        || !statements[call_index + 1..]
            .iter()
            .any(|s| s.position() == Some(*update) && s.binding_kind == BindingKind::Update)
    {
        return None;
    }
    Some(Request {
        plan: Rewrite {
            caller: f.name.into(),
            buffer: xs.name.into(),
            counter: counter.clone(),
            initialize: *init,
            update: *update,
            call: *at,
            helper: helper.name.into(),
            definition: helper.pos,
            slice: slice.name.into(),
            limit: limit.name.into(),
        },
        target: Target {
            outer: outer.round.clone(),
            length: original.len.clone(),
            argument: argument.clone(),
            inner: inner.round.clone(),
            limit: bound.clone(),
            sites: inner.footprint.sites.clone(),
        },
        caller: &outer.context,
        callee: &inner.context,
    })
}
