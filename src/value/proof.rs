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
    IntegerElimination,
    NatLinearRows,
    NatCombination,
    NatLpCombination,
    NatSos,
    OffloadVector,
    CandidateValues,
    ApplyInferred,
    NatScaledCombination,
    LocalDecls,
    LocalInstances,
    InferType,
    AsApp,
    ConstName,
    MkConst,
    MkNat,
    MkApp,
    ForallDomain,
    ExistsDomain,
    InstantiateForall,
    InstantiateExists,
    MkForall,
    MkLambda,
    InstantiateMVars,
    DefEqReadonly,
    CanUnify,
    UnsolvedGoals,
    Focus,
    FocusAndDone,
    AllGoals,
    OrElse,
    LiftMetaTactic,
    CallbackResult,
    EndScope,
    NewGoal,
    MkMVar,
    CheckedAssign,
    Finish,
    MkFreshExprMVar,
    WithoutModifyingState,
    OffloadBytes,
    CandidateBytes,
    OffloadMatrix,
    CandidateEntry,
    CandidateScaledValues,
    OffloadSparse,
    OffloadExpr,
    CandidateExpr,
    HasWorker,
    FailWithWorker,
    SameGoals,
    HasMVars,
    IntrosAndDone,
    SameRule,
    SearchTree,
    IndexRules,
    SearchNode,
    ResumeNode,
    SimpRule,
    IsSimpRule,
    RulePenalties,
    SearchOption,
    TrySolvers,
    SameTerm,
    NextRule,
    NatPolynomialElimination,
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
    // A meta callback can build and type-check proof expressions. It has
    // neither the tactics that edit the queue nor access to saved states.
    pub(crate) fn requires_meta(self) -> bool {
        matches!(
            self,
            Self::NewGoal
                | Self::MkMVar
                | Self::MkFreshExprMVar
                | Self::CheckedAssign
                | Self::Finish
        )
    }

    pub(crate) fn meta_method(self) -> bool {
        use ProofOp::*;
        self.requires_meta()
            || matches!(
                self,
                GoalTarget
                    | Locals
                    | LocalDecls
                    | LocalInstances
                    | NatValue
                    | Refl
                    | InferType
                    | AsApp
                    | ConstName
                    | MkConst
                    | MkNat
                    | MkApp
                    | ForallDomain
                    | ExistsDomain
                    | InstantiateForall
                    | InstantiateExists
                    | MkForall
                    | MkLambda
                    | InstantiateMVars
                    | DefEqReadonly
                    | Fail
            )
    }

    pub(super) fn valid(self, args: &[Ty], output: &EnumType) -> bool {
        let [receiver, rest @ ..] = args else {
            return false;
        };
        let [ok, err] = output.0.arguments.as_slice() else {
            return false;
        };
        let meta = handle(receiver, "ProofMeta");
        if output.0.name != "Result"
            || !handle(err, "ProofError")
            || (meta && !self.meta_method())
            || (!meta
                && !handle(
                    receiver,
                    match self {
                        Self::AsEq => "Expr",
                        Self::CandidateValue
                        | Self::CandidateValues
                        | Self::CandidateBytes
                        | Self::CandidateEntry
                        | Self::CandidateExpr
                        | Self::CandidateScaledValues => "ProofCandidate",
                        op if op.requires_meta() => "ProofMeta",
                        _ => "ProofContext",
                    },
                ))
        {
            return false;
        }
        let expr = |ty: &Ty| handle(ty, "Expr");
        let list = |name| matches!(ok, Ty::Vector(e) if handle(&e.ty(), name));
        match (self, rest) {
            (Self::Offload, [Ty::String, Ty::I64, Ty::String]) => handle(ok, "ProofCandidate"),
            (Self::OffloadVector, [Ty::String, Ty::Vector(Element::I64)])
            | (Self::OffloadBytes, [Ty::String, Ty::I64, Ty::Vector(Element::U8)]) => {
                handle(ok, "ProofCandidate")
            }
            (Self::CandidateValue, []) => *ok == Ty::I64,
            (Self::HasWorker, [Ty::String]) => *ok == Ty::Bool,
            (Self::FailWithWorker, [Ty::String, Ty::String, Ty::String, Ty::String]) => {
                *ok == Ty::Null
            }
            (Self::OffloadSparse | Self::OffloadExpr, [Ty::String, Ty::I64, Ty::Vector(e)]) => {
                expr(&e.ty()) && handle(ok, "ProofCandidate")
            }
            (Self::CandidateExpr, []) => expr(ok),
            (
                Self::OffloadMatrix,
                [
                    Ty::String,
                    Ty::I64,
                    Ty::Vector(Element::I64),
                    Ty::I64,
                    Ty::I64,
                    shape,
                ],
            ) => {
                *shape == Ty::Struct(RecordType::tuple(vec![Ty::I64; 2]))
                    && handle(ok, "ProofCandidate")
            }
            (Self::CandidateValues | Self::CandidateScaledValues, []) => {
                *ok == Ty::Vector(Element::I64)
            }
            (Self::CandidateEntry, [Ty::I64, Ty::I64]) => {
                *ok == Ty::Struct(RecordType::tuple(vec![Ty::Bool, Ty::Nat, Ty::Nat]))
            }
            (Self::CandidateBytes, []) => *ok == Ty::Vector(Element::U8),
            (Self::NatValue, [x]) => expr(x) && *ok == Ty::I64,
            (Self::Witness, [Ty::I64 | Ty::Nat]) => *ok == Ty::Null,
            (Self::Target, []) => expr(ok),
            (Self::GoalTarget, [id]) => handle(id, "MVarId") && expr(ok),
            (Self::Locals | Self::LocalDecls | Self::LocalInstances, []) => list("Hypothesis"),
            (Self::Goals | Self::UnsolvedGoals, []) => list("MVarId"),
            (Self::MainGoal, []) => handle(ok, "MVarId"),
            (Self::NewGoal, [x]) => expr(x) && handle(ok, "MVarId"),
            (Self::MkFreshExprMVar, [x]) => expr(x) && expr(ok),
            (Self::MkMVar, [g]) => handle(g, "MVarId") && expr(ok),
            (Self::CheckedAssign, [g, t]) => handle(g, "MVarId") && expr(t) && *ok == Ty::Null,
            (Self::Finish, [t]) => expr(t) && list("MVarId"),
            (
                Self::Focus
                | Self::TrySolvers
                | Self::FocusAndDone
                | Self::IntrosAndDone
                | Self::AllGoals
                | Self::OrElse
                | Self::LiftMetaTactic
                | Self::WithoutModifyingState,
                [],
            ) => *ok == Ty::Bool,
            (Self::CallbackResult, [Ty::Enum(result)]) => {
                *ok == Ty::Bool
                    && result.0.name == "Result"
                    && matches!(&result.0.arguments[..], [value, error] if error == err &&
                        (*value == Ty::Null || matches!(value, Ty::Vector(e) if handle(&e.ty(), "MVarId"))))
            }
            (Self::EndScope, []) => *ok == Ty::Null,
            (Self::FindLocal, [x]) if expr(x) => {
                matches!(ok, Ty::Enum(e) if e.0.name == "Option" &&
                  matches!(&e.0.arguments[..], [h] if handle(h, "Hypothesis")))
            }
            (Self::AsEq, []) => *ok == Ty::Struct(RecordType::tuple(vec![receiver.clone(); 2])),
            (
                Self::DefEq
                | Self::DefEqReadonly
                | Self::CanUnify
                | Self::SameRule
                | Self::SameTerm,
                [a, b],
            ) => expr(a) && expr(b) && *ok == Ty::Bool,
            (Self::AsApp, [x]) => {
                expr(x) && *ok == Ty::Struct(RecordType::tuple(vec![x.clone(); 2]))
            }
            (Self::ConstName, [x]) => expr(x) && *ok == Ty::String,
            (Self::MkNat, [Ty::I64 | Ty::Nat]) => expr(ok),
            (
                Self::MkApp
                | Self::MkForall
                | Self::MkLambda
                | Self::InstantiateForall
                | Self::InstantiateExists,
                [a, b],
            ) => expr(a) && expr(b) && expr(ok),
            (Self::Rewrite | Self::SameTarget, [x]) => expr(x) && *ok == Ty::Bool,
            (Self::Simplify, []) => *ok == Ty::Bool,
            (Self::Lemma | Self::MkConst, [Ty::String, Ty::String]) => expr(ok),
            (Self::MkConst, [Ty::String, Ty::String, Ty::Vector(e)]) => expr(&e.ty()) && expr(ok),
            (
                Self::NormalizeNat | Self::IntegerElimination | Self::NatPolynomialElimination,
                [Ty::Vector(e)],
            ) => expr(&e.ty()) && *ok == Ty::Null,
            (Self::NatLinearRows, []) => *ok == Ty::Vector(Element::I64),
            (
                Self::NatCombination | Self::NatScaledCombination,
                [Ty::Vector(e), Ty::Vector(Element::I64)],
            ) => expr(&e.ty()) && *ok == Ty::Null,
            (Self::NatLpCombination | Self::NatSos, [Ty::Vector(e), Ty::String]) => {
                expr(&e.ty()) && *ok == Ty::Null
            }
            (
                Self::Refl
                | Self::InferType
                | Self::ForallDomain
                | Self::ExistsDomain
                | Self::InstantiateMVars,
                [x],
            ) => expr(x) && expr(ok),
            (Self::Close | Self::Apply | Self::ApplyInferred, [x]) => expr(x) && *ok == Ty::Null,
            (Self::Fail, [Ty::String]) if meta => list("MVarId"),
            (Self::Done, []) | (Self::Fail, [Ty::String]) => *ok == Ty::Null,
            (Self::Save, []) => handle(ok, "SavedState"),
            (Self::Restore, [x]) => handle(x, "SavedState") && *ok == Ty::Null,
            (Self::SameGoals, [x]) => handle(x, "SavedState") && *ok == Ty::Bool,
            (Self::HasMVars, [x]) => expr(x) && *ok == Ty::Bool,
            (Self::SearchTree, [Ty::I64, Ty::I64, Ty::I64, Ty::I64]) => *ok == Ty::Bool,
            (Self::RulePenalties, []) => *ok == Ty::Vector(Element::I64),
            (Self::SearchOption, [Ty::String, default]) => {
                matches!(default, Ty::Bool | Ty::I64) && ok == default
            }
            (Self::IndexRules, [Ty::Vector(e), Ty::Vector(Element::Bool), Ty::I64]) => {
                expr(&e.ty()) && *ok == Ty::Null
            }
            (
                Self::IndexRules,
                [
                    Ty::Vector(e),
                    Ty::Vector(Element::Bool),
                    Ty::I64,
                    Ty::Vector(Element::I64),
                    Ty::I64,
                ],
            ) => expr(&e.ty()) && *ok == Ty::Null,
            (Self::NextRule, [Ty::Bool]) => *ok == Ty::I64,
            (Self::SearchNode, [Ty::I64, Ty::I64]) => {
                *ok == Ty::Struct(RecordType::tuple(vec![Ty::I64, Ty::Vector(Element::I64)]))
            }
            (Self::ResumeNode, [Ty::I64]) => *ok == Ty::Null,
            (Self::SimpRule | Self::IsSimpRule, [x]) => expr(x) && *ok == Ty::Bool,
            _ => false,
        }
    }
}
