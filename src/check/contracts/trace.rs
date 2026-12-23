//! The compiler reconstructs these edges on replay. Counted loops bind
//! the complete runtime event list to a separate certificate.
use super::{Position, V};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy)]
pub(super) enum Origin {
    Precondition { kind: &'static str, slot: usize },
    Goal(usize),
    IntegerTheorem(usize),
    Postcondition { call: usize, slot: usize },
    Invariant(usize),
}

#[derive(Default)]
pub(super) struct Plan {
    pub sites: Vec<Site>,
    // Indices into each goal's ordered facts, preserved across guarded joins.
    pub premises: Vec<BTreeMap<usize, Origin>>,
    pub discharges: HashMap<usize, usize>,
    pub preservation: HashMap<usize, usize>,
    pub loops: Vec<Loop>,
    pub calls: Vec<RuntimeCall>,
    pub path: Vec<V>,
    pub recurrence: Option<Box<super::recurrence::Recurrence>>,
    pub counting: Option<Box<airr_proof_ir::vc::counting::Target>>,
}

// Operation ids refer to the entry, loop head and post-step environments
// in target.locals. Calls use separate indices: one comparison can have
// zero proof obligations and a swap can have several.
#[derive(Serialize)]
pub(super) struct Loop {
    pub position: Position,
    pub path: Vec<V>,
    pub entries: Vec<usize>,
    pub guard: V,
    pub lower_bound: usize,
    pub decrease: usize,
    pub first_call: usize,
    pub body_call: usize,
    pub end_call: usize,
}

#[derive(Serialize)]
pub(super) struct RuntimeCall {
    position: Position,
    pub path: Vec<V>,
    #[serde(flatten)]
    pub relation: Operation,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(super) enum Operation {
    Call {
        call: usize,
    },
    Compare {
        element: String,
        left: V,
        right: V,
        result: V,
    },
    Swap {
        data: V,
        left: V,
        right: V,
    },
}

impl Plan {
    pub fn call(&mut self, position: Position, relation: Operation) {
        self.calls.push(RuntimeCall {
            position,
            path: self.path.clone(),
            relation,
        });
    }
}
// A source operation can require several goals, e.g. arithmetic in
// the argument and both bounds of a swap. Ranges may nest.
#[derive(Serialize)]
pub(super) struct Site {
    pub action: &'static str,
    pub position: super::Position,
    pub first: usize,
    pub end: usize,
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Source {
    Core,
    ReadBound,
    LinearCases,
    TrustedZ3,
}

pub(super) struct Unit {
    pub target: Value,
    pub sources: Vec<Source>,
    pub plan: Option<Plan>,
    pub replayed: Vec<bool>,
    pub reused_lemmas: std::collections::HashSet<usize>,
    pub hints: std::collections::HashSet<usize>,
}

impl Unit {
    fn premise(&self, fact: usize, origin: Origin) -> Value {
        match origin {
            // Callers discharge this slot independently, for their concrete
            // arguments. An uncalled public body is conditional on its contract.
            Origin::Precondition { kind, slot } => {
                json!({"fact":fact,"precondition":{"kind":kind,"slot":slot}})
            }
            Origin::Goal(id) => json!({"fact":fact,"operation":id,"source":self.sources[id]}),
            Origin::IntegerTheorem(id) => json!({"fact":fact,"integer_theorem":id}),
            Origin::Postcondition { call, slot } => {
                json!({"fact":fact,"postcondition":{"call":call,"slot":slot}})
            }
            // These describe the two obligations of induction. Preservation
            // may assume the invariant at the head, never its own conclusion.
            Origin::Invariant(entry) => {
                let step = self.plan.as_ref().unwrap().preservation[&entry];
                json!({"fact":fact,"invariant":{
                    "entry":{"operation":entry,"source":self.sources[entry]},
                    "preservation":{"operation":step,"source":self.sources[step]}
                }})
            }
        }
    }

    pub fn report(&self, unit: usize) {
        let t = &self.target;
        let role = if !t["struct"].is_null() {
            "struct invariant"
        } else if !t["record_law"].is_null() {
            "trait law"
        } else if self.plan.is_none() {
            "device"
        } else if !t["comparison"].is_null() {
            "comparison"
        } else if t["caller"].is_null() {
            "body"
        } else {
            "call"
        };
        // Preserve the original bindings, SSA values and ordered conditions
        // once per unit. Operation numbers are scoped to this unit.
        let sites = self.plan.as_ref().map(|plan| &plan.sites);
        let recurrence = self.plan.as_ref().and_then(|p| p.recurrence.as_deref());
        eprintln!(
            "vc_unit {}",
            json!({"unit":unit,"role":role,"target":t,"sites":sites,
                "loops": self.plan.as_ref().map(|plan| &plan.loops),
                "recurrence": recurrence, "range_sum": recurrence.and_then(|r| r.range_sum()),
                "runtime_calls": self.plan.as_ref().map(|plan| &plan.calls)})
        );
        for (id, source) in self.sources.iter().enumerate() {
            let g = &t["conditions"]["goals"][id];
            let mut dependencies = Vec::new();
            let mut discharges = None;
            if let Some(plan) = &self.plan {
                for (&fact, &origin) in &plan.premises[id] {
                    dependencies.push(self.premise(fact, origin));
                }
                if let Some(slot) = plan.discharges.get(&id) {
                    discharges = Some(json!({"kind":g["kind"],"slot":slot}));
                }
            }
            eprintln!(
                "vc_operation {}",
                json!({
                    "module":t["module"],"function":t["function"],"position":t["position"],
                    "unit":unit,"role":role,"operation":id,"line":g["line"],"column":g["column"],
                    "device_operation":t["goal_operations"][id],
                    "kind":g["kind"],"source":source,"replayed":self.replayed[id],
                    "reused_lemma":self.reused_lemmas.contains(&id),
                    "smt_hint":self.hints.contains(&id),
                    "dependencies":dependencies,"discharges":discharges,
                })
            );
        }
    }
}
