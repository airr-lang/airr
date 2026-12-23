//! Congruence of ordered, typed GPU scalar formulas. Each input denotes
//! the value at the same arbitrary active element, established by the
//! companion access proof. Arithmetic has binary32 semantics (including
//! signed zero and NaN results), never real or integer algebra.
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

mod conversion;
pub mod nvfp4;
mod products;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize)]
pub enum Format {
    F32,
    BF16,
    FP16,
    E4M3FN,
    E5M2,
    E2M1FN,
    Mask,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize)]
pub enum BlockFold {
    Sum,
    Max,
    Mean,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize)]
pub enum Op {
    Input(usize),
    Bits(u32),
    // A unit-step range binds the current accumulator. Next joins its
    // initial value and one ordered update. Neither body-local terms nor
    // values from one arm of IfBlock may be used outside their region.
    // None binds the one range parameter in the launch signature.
    Limit,
    For(i32, Option<i32>),
    Iteration,
    Next,
    IfBlock(usize, Option<i64>),
    Else,
    EndIf,
    Add,
    Sub,
    Mul,
    Div,
    /// One rounding after the exact product and addition. Kept distinct
    /// from Add(Mul(...), ...) even with identical operands.
    Fma,
    /// Flush the result of the operand to a signed zero if subnormal.
    Ftz,
    MaxPropagateNan,
    MinPropagateNan,
    // These are ordered device intrinsics. Congruence checks their inputs,
    // not the approximation error relative to a real-valued function.
    Neg,
    Abs,
    Ceil,
    Floor,
    Exp,
    Exp2,
    Log,
    Log2,
    Sqrt,
    Rsqrt,
    Sin,
    Cos,
    Tanh,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    Select,
    And,
    Or,
    Not,
    Valid,
    PhiloxKeep(usize),
    Coordinate {
        axis: usize,
        width: usize,
        extent: Option<usize>,
    },
    // Inclusive scan has a fixed axis, identity and direction. CUDA Tile
    // chooses the association of f32 additions inside the scan.
    Scan {
        axis: usize,
        reverse: bool,
        width: usize,
        extent: Option<usize>,
    },
    Prefix {
        axis: usize,
        end: usize,
        extent: usize,
    },
    Extract {
        source: [usize; 2],
        index: [usize; 2],
        shape: [usize; 2],
    },
    Cat {
        source: [usize; 2],
        axis: usize,
    },
    Reshape {
        source: [usize; 2],
        shape: [usize; 2],
    },
    Transpose([usize; 2]),
    // The logical extent determines the active prefix of the last block.
    // The Tile lowering separately checks the actual pair tree for each size.
    Fold {
        op: BlockFold,
        axis: usize,
        width: usize,
        extent: Option<usize>,
    },
    /// Opaque mmaf over A[row, start..end] and B[start..end, col],
    /// padded with positive zeros up to width. No reassociation or
    /// equality to a scalar multiply/add chain is available.
    Mma {
        start: usize,
        end: usize,
        width: usize,
        format: Format,
    },
    Widen,
    RoundEven,
}

#[derive(Serialize)]
pub struct Node {
    pub operation: usize,
    pub op: Op,
    pub dtype: Format,
    pub operands: Vec<usize>,
}

#[derive(Default, Serialize)]
pub struct Formula {
    pub nodes: Vec<Node>,
    pub results: Vec<usize>,
}

#[derive(Serialize)]
pub struct Target {
    pub inputs: BTreeMap<usize, Format>,
    pub stores: Vec<(usize, usize, Format)>,
    pub device: Formula,
    pub reference: Formula,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    device: Vec<usize>,
    reference: Vec<usize>,
    conversions: Vec<conversion::Coverage>,
}

/// Check every active position against the source index array. A scatter
/// also supplies a preimage for every output position. Composing two such
/// inverses with the grid proof gives one writer per matrix element.
pub fn verify_tile_index(
    expected: &[usize],
    extent: usize,
    fallback: usize,
    splits: &[(usize, usize)],
    scatter: bool,
) -> Result<Vec<usize>> {
    ensure!(
        (!scatter || extent == expected.len()) && (1..=256).contains(&expected.len()),
        "invalid Tile index extent"
    );
    let mut inverse = if scatter { vec![None; extent] } else { vec![] };
    for (i, &want) in expected.iter().enumerate() {
        let actual = splits.iter().fold(
            fallback,
            |prior, &(limit, value)| if i < limit { value } else { prior },
        );
        ensure!(
            actual == want && actual < extent,
            "incorrect or out-of-range Tile index at {i}"
        );
        if scatter {
            ensure!(
                inverse[actual].replace(i).is_none(),
                "duplicate Tile writer"
            );
        }
    }
    inverse
        .into_iter()
        .map(|v| v.ok_or_else(|| anyhow::anyhow!("missing Tile writer")))
        .collect()
}

type Classes = BTreeMap<(Op, Format, Vec<usize>), usize>;

impl Target {
    fn classify(
        &self,
        f: &Formula,
        classes: &mut Classes,
        formats: &mut BTreeSet<Format>,
    ) -> Result<Vec<usize>> {
        use Format::{F32, Mask};
        use Op::*;
        use airr_host_std::tensor::{TileMath as M, TileScope};
        let mut scope = TileScope::default();
        let mut ids = Vec::new();
        for n in &f.nodes {
            let args = &n.operands;
            ensure!(args.iter().all(|&a| a < ids.len()), "invalid GPU operand");
            let ty = |id: usize| f.nodes[id].dtype;
            let boundary = match n.op {
                Limit => Some(M::Limit),
                For(lo, hi) => Some(M::For(lo, hi)),
                Iteration => Some(M::Iteration),
                Next => Some(M::Next),
                IfBlock(axis, limit) => Some(M::IfBlock(axis, limit)),
                Else => Some(M::Else),
                EndIf => Some(M::EndIf),
                _ => None,
            };
            scope.step(boundary, args)?;
            let out = n.dtype;
            let block = |[h, w]: [usize; 2]| {
                h.is_power_of_two()
                    && w.is_power_of_two()
                    && h.checked_mul(w).is_some_and(|size| size <= 1 << 20)
            };
            let valid = match (n.op, args.as_slice()) {
                (Input(p), []) => self.inputs.get(&p) == Some(&out),
                (Bits(_) | Limit, []) => out == F32,
                (For(..) | Iteration, &[a]) => ty(a) == F32 && out == F32,
                (IfBlock(..), []) => out == Mask,
                (Else, &[a, b]) => ty(a) == Mask && ty(b) == F32 && out == F32,
                (Next | EndIf, &[a, b]) => ty(a) == F32 && ty(b) == F32 && out == F32,
                (
                    Mma {
                        start,
                        end,
                        width,
                        format,
                    },
                    &[acc],
                ) => {
                    out == F32
                        && ty(acc) == F32
                        && matches!(format, Format::FP16 | Format::BF16)
                        && start < end
                        && end - start <= width
                }
                (
                    Ftz | Neg | Abs | Ceil | Floor | Exp | Exp2 | Log | Log2 | Sqrt | Rsqrt | Sin
                    | Cos | Tanh,
                    &[a],
                ) => ty(a) == F32 && out == F32,
                (Lt | Le | Gt | Ge | Eq | Ne, &[a, b]) => {
                    ty(a) == F32 && ty(b) == F32 && out == Mask
                }
                (And | Or, &[a, b]) => ty(a) == Mask && ty(b) == Mask && out == Mask,
                (Not, &[a]) => ty(a) == Mask && out == Mask,
                (Valid, &[_]) => out == Mask,
                (PhiloxKeep(n), &[a]) => n as u64 <= 1u64 << 32 && ty(a) == F32 && out == Mask,
                (
                    Coordinate {
                        axis,
                        width,
                        extent,
                    },
                    &[_],
                ) => {
                    axis < 2
                        && width.is_power_of_two()
                        && width <= 1 << 20
                        && extent.is_none_or(|n| n <= 1 << 24)
                        && out == F32
                }
                (Scan { axis, width, .. }, &[a]) => {
                    axis < 2
                        && width.is_power_of_two()
                        && width <= 1 << 20
                        && ty(a) == F32
                        && out == F32
                }
                (Prefix { axis, end, extent }, &[a]) => {
                    axis < 2 && end <= extent && ty(a) == F32 && out == Mask
                }
                (Select, &[m, a, b]) => ty(m) == Mask && ty(a) == F32 && ty(b) == F32 && out == F32,
                (
                    Extract {
                        source,
                        index,
                        shape,
                    },
                    &[a],
                ) => {
                    ty(a) == out
                        && block(source)
                        && block(shape)
                        && (0..2).all(|i| index[i] < source[i] / shape[i])
                }
                (Cat { source, axis }, &[a, b]) => {
                    axis < 2
                        && ty(a) == out
                        && ty(b) == out
                        && block(source)
                        && source[0] * source[1] <= 1 << 19
                }
                (Reshape { source, shape }, &[a]) => {
                    ty(a) == out
                        && block(source)
                        && block(shape)
                        && source[0] * source[1] == shape[0] * shape[1]
                }
                (Transpose(source), &[a]) => ty(a) == out && block(source),
                (Fold { axis, width, .. }, &[a]) => {
                    axis < 2
                        && width.is_power_of_two()
                        && width <= 4096
                        && ty(a) == F32
                        && out == F32
                }
                (Add | Sub | Mul | Div | MaxPropagateNan | MinPropagateNan, &[a, b]) => {
                    ty(a) == F32 && ty(b) == F32 && out == F32
                }
                (Fma, &[a, b, c]) => [a, b, c].into_iter().all(|i| ty(i) == F32) && out == F32,
                (Widen, &[a]) if out == F32 && !matches!(ty(a), F32 | Mask) => {
                    formats.insert(ty(a));
                    true
                }
                (RoundEven, &[a]) if ty(a) == F32 && !matches!(out, F32 | Mask) => {
                    formats.insert(out);
                    true
                }
                _ => false,
            };
            ensure!(valid, "ill-typed GPU operation {}", n.operation);
            let key = (n.op, out, args.iter().map(|&i| ids[i]).collect());
            let next = classes.len();
            ids.push(*classes.entry(key).or_insert(next));
        }
        ensure!(
            f.results.len() == self.stores.len(),
            "GPU result count mismatch"
        );
        for (&id, &(_, p, dtype)) in f.results.iter().zip(&self.stores) {
            ensure!(
                id < ids.len() && f.nodes[id].dtype == dtype,
                "GPU result type mismatch for arg={p}"
            );
        }
        scope.finish(&f.results)?;
        Ok(ids)
    }

    /// The proof records the class of every subterm, including common
    /// subexpressions shared differently on either side of the equation.
    pub fn prove(&self) -> Result<Certificate> {
        ensure!(!self.stores.is_empty(), "missing GPU result");
        let mut classes = Classes::new();
        let mut formats = BTreeSet::new();
        let device = self.classify(&self.device, &mut classes, &mut formats)?;
        let reference = self.classify(&self.reference, &mut classes, &mut formats)?;
        for (i, &(op, p, _)) in self.stores.iter().enumerate() {
            ensure!(
                device[self.device.results[i]] == reference[self.reference.results[i]],
                "cannot prove GPU result formula op={op} arg={p} (check inputs, operation order and rounding)"
            );
        }
        let conversions = formats
            .into_iter()
            .map(conversion::check)
            .collect::<Result<_>>()?;
        Ok(Certificate {
            device,
            reference,
            conversions,
        })
    }

    pub fn verify(&self, evidence: &Certificate) -> Result<()> {
        ensure!(
            &self.prove()? == evidence,
            "invalid GPU formula certificate"
        );
        Ok(())
    }
}
