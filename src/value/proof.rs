//! Operations on a proof-local context are interpreted only in a tactic.
use super::*;

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum ProofOp {
    Target,
    GoalTarget,
    Locals,
    FindLocal,
    AsEq,
    DefEq,
    Refl,
    Close,
    Done,
    Fail,
    Save,
    Restore,
    Apply,
    Goals,
    MainGoal,
    Offload,
    CandidateValue,
    NatValue,
    Witness,
    Rewrite,
    Simplify,
    SameTarget,
    Lemma,
    NormalizeNat,
    NatLinearRows,
    NatCombination,
}

fn handle(ty: &Ty, name: &str) -> bool {
    matches!(ty, Ty::Struct(s) if s.0.module == "<proof>" && s.0.name == name)
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum GoalOp {
    Offload,
    NatValue,
    NatLit,
    NatAdd,
    NatMul,
}

impl GoalOp {
    pub(super) fn valid(self, args: &[Ty], output: &EnumType) -> bool {
        let [receiver, rest @ ..] = args else {
            return false;
        };
        let [some, none] = &output.0.variants[..] else {
            return false;
        };
        if !handle(receiver, "Goal")
            || output.0.name != "Option"
            || some.name != "Some"
            || none.name != "None"
            || !none.fields.is_empty()
            || some.fields != output.0.arguments
        {
            return false;
        }
        let expr = |ty| handle(ty, "Expr");
        match (self, rest, &some.fields[..]) {
            (Self::Offload, [Ty::String, Ty::I64, Ty::String], [Ty::I64]) => true,
            (Self::NatValue, [x], [Ty::I64]) => expr(x),
            (Self::NatLit, [Ty::I64], [out]) => expr(out),
            (Self::NatAdd | Self::NatMul, [x, y], [out]) => expr(x) && expr(y) && expr(out),
            _ => false,
        }
    }
}

impl ProofOp {
    pub(super) fn valid(self, args: &[Ty], output: &EnumType) -> bool {
        let [receiver, rest @ ..] = args else {
            return false;
        };
        let [ok, err] = output.0.arguments.as_slice() else {
            return false;
        };
        if output.0.name != "Result"
            || !handle(err, "ProofError")
            || !handle(
                receiver,
                match self {
                    Self::AsEq => "Expr",
                    Self::CandidateValue => "ProofCandidate",
                    _ => "ProofContext",
                },
            )
        {
            return false;
        }
        let expr = |ty| handle(ty, "Expr");
        let list = |name| matches!(ok, Ty::Vector(e) if handle(&e.ty(), name));
        match (self, rest) {
            (Self::Offload, [Ty::String, Ty::I64, Ty::String]) => handle(ok, "ProofCandidate"),
            (Self::CandidateValue, []) => *ok == Ty::I64,
            (Self::NatValue, [x]) => expr(x) && *ok == Ty::I64,
            (Self::Witness, [Ty::I64]) => *ok == Ty::Null,
            (Self::Target, []) => expr(ok),
            (Self::GoalTarget, [id]) => handle(id, "MVarId") && expr(ok),
            (Self::Locals, []) => list("Hypothesis"),
            (Self::Goals, []) => list("MVarId"),
            (Self::MainGoal, []) => handle(ok, "MVarId"),
            (Self::FindLocal, [x]) if expr(x) => {
                matches!(ok, Ty::Enum(e) if e.0.name == "Option" &&
                  matches!(&e.0.arguments[..], [h] if handle(h, "Hypothesis")))
            }
            (Self::AsEq, []) => *ok == Ty::Struct(RecordType::tuple(vec![receiver.clone(); 2])),
            (Self::DefEq, [a, b]) => expr(a) && expr(b) && *ok == Ty::Bool,
            (Self::Rewrite | Self::SameTarget, [x]) => expr(x) && *ok == Ty::Bool,
            (Self::Simplify, []) => *ok == Ty::Bool,
            (Self::Lemma, [Ty::String]) => expr(ok),
            (Self::NormalizeNat, [Ty::Vector(e)]) => expr(&e.ty()) && *ok == Ty::Null,
            (Self::NatLinearRows, []) => *ok == Ty::Vector(Element::I64),
            (Self::NatCombination, [Ty::Vector(e), Ty::Vector(Element::I64)]) => {
                expr(&e.ty()) && *ok == Ty::Null
            }
            (Self::Refl, [x]) => expr(x) && expr(ok),
            (Self::Close | Self::Apply, [x]) => expr(x) && *ok == Ty::Null,
            (Self::Done, []) | (Self::Fail, [Ty::String]) => *ok == Ty::Null,
            (Self::Save, []) => handle(ok, "SavedState"),
            (Self::Restore, [x]) => handle(x, "SavedState") && *ok == Ty::Null,
            _ => false,
        }
    }
}
