//! Concrete ordered binary32 dot products over already quantized NVFP4
//! operands. This checks the per-element scale order of tile_scaled_matmul,
//! up to the f32 accumulator, before any separate output narrowing. It
//! makes no assumption about an opaque MMA or the original unquantized data.
use super::{Format, Formula, Node, Op, Target, conversion, products::half_units};
use crate::vc::{
    Conditions, V, digest,
    float::{
        self,
        real::{abs, exact},
    },
};
use airr_host_std::tensor::SmallFloat;
use anyhow::{Context, Result, ensure};
use num_rational::BigRational as Q;
use serde::{Deserialize, Serialize};

const F: float::Format = float::Format::F32;

/// A and B share the same 16 consecutive K positions. Each scale byte
/// decodes as nonnegative finite E4M3FN, with no implicit tail padding.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block {
    pub a: [u8; 16],
    pub b: [u8; 16],
    pub scale_a: u8,
    pub scale_b: u8,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dot {
    pub blocks: Vec<Block>,
    pub global_a_bits: u32,
    pub global_b_bits: u32,
    pub bias_bits: u32,
    pub expected_bits: Option<u32>,
    pub max_error_bits: Option<u32>,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    model: String,
    input_digest: String,
    pub quarters: Vec<i32>,
    pub output_bits: u32,
    pub reference: String,
    pub absolute_error: String,
    pub block_scale_error: String,
    pub global_scale_error: String,
    pub product_error: String,
    pub accumulation_error: String,
    pub error_bound: String,
    pub kernel_rne: usize,
}

fn value(bits: u32) -> Result<Q> {
    exact(F, F.rank(bits.into())).context("expected a finite binary32 value")
}

fn scale(raw: u8) -> Result<u32> {
    ensure!(
        raw <= 126 || raw == 128,
        "expected a nonnegative finite E4M3FN scale"
    );
    Ok(SmallFloat::E4M3FN.widen(raw).to_bits())
}

fn node(f: &mut Formula, op: Op, args: Vec<usize>) -> usize {
    let operation = f.nodes.len();
    f.nodes.push(Node {
        operation,
        op,
        dtype: Format::F32,
        operands: args,
    });
    operation
}

// Construct the ordered reference independently of the concrete evaluator.
// Attach each constant by bits so even the sign of zero remains observable.
fn ordered(bias: u32, block: &Block, globals: [u32; 2]) -> Result<Formula> {
    let mut f = Formula::default();
    let mut acc = node(&mut f, Op::Bits(bias), vec![]);
    for (&a, &b) in block.a.iter().zip(&block.b) {
        let mut side = |q, s, g| -> Result<usize> {
            let x = node(
                &mut f,
                Op::Bits(SmallFloat::E2M1FN.widen(q).to_bits()),
                vec![],
            );
            let s = node(&mut f, Op::Bits(scale(s)?), vec![]);
            let g = node(&mut f, Op::Bits(g), vec![]);
            let t = node(&mut f, Op::Mul, vec![x, s]);
            Ok(node(&mut f, Op::Mul, vec![t, g]))
        };
        let x = side(a, block.scale_a, globals[0])?;
        let y = side(b, block.scale_b, globals[1])?;
        let p = node(&mut f, Op::Mul, vec![x, y]);
        acc = node(&mut f, Op::Add, vec![acc, p]);
    }
    f.results.push(acc);
    Ok(f)
}

struct Scalar {
    index: usize,
    rank: i128,
    q: Q,
}

#[derive(Default)]
struct Trace {
    graph: Formula,
    model: float::Model,
    vc: Conditions,
}

impl Trace {
    fn input(&mut self, bits: u32) -> Result<Scalar> {
        Ok(Scalar {
            index: node(&mut self.graph, Op::Bits(bits), vec![]),
            rank: F.rank(bits.into()),
            q: value(bits)?,
        })
    }
    fn binary(&mut self, op: float::Op, a: &Scalar, b: &Scalar) -> Result<Scalar> {
        let gpu = match op {
            float::Op::Mul => Op::Mul,
            float::Op::Add => Op::Add,
            _ => anyhow::bail!("unsupported NVFP4 step"),
        };
        let index = node(&mut self.graph, gpu, vec![a.index, b.index]);
        let result = self.model.binary(
            &mut self.vc,
            (1, index + 1),
            F,
            op,
            V::from(a.rank),
            V::from(b.rank),
        );
        let crate::vc::Node::Int(rank) = result.node() else {
            anyhow::bail!("open dot operand")
        };
        Ok(Scalar {
            index,
            rank: *rank,
            q: exact(F, *rank).context("nonfinite intermediate in NVFP4 dot")?,
        })
    }
}

impl Dot {
    pub fn prove(&self) -> Result<Certificate> {
        ensure!(
            !self.blocks.is_empty(),
            "expected at least one aligned block of 16"
        );
        conversion::check(Format::E2M1FN)?;
        conversion::check(Format::E4M3FN)?;
        let globals = [self.global_a_bits, self.global_b_bits];
        let gain = value(globals[0])? * value(globals[1])?;
        let mut output_bits = self.bias_bits;
        let mut reference = value(output_bits)?;
        let mut quarters = Vec::new();
        let mut block_error = Q::default();
        let mut global_error = Q::default();
        let mut product_error = Q::default();
        let mut accumulation_error = Q::default();
        let mut kernel_rne = 0;
        for (j, block) in self.blocks.iter().enumerate() {
            let mut trace = Trace::default();
            let mut acc = trace.input(output_bits)?;
            let sa = trace.input(scale(block.scale_a)?)?;
            let sb = trace.input(scale(block.scale_b)?)?;
            let ga = trace.input(globals[0])?;
            let gb = trace.input(globals[1])?;
            let factor = &sa.q * &sb.q;
            let mut sum = 0i32;
            for (&a, &b) in block.a.iter().zip(&block.b) {
                let term = half_units(a)? * half_units(b)?;
                sum += term;
                ensure!(sum.abs() <= 2304, "FP4 partial sum out of range");
                let x = trace.input(SmallFloat::E2M1FN.widen(a).to_bits())?;
                let y = trace.input(SmallFloat::E2M1FN.widen(b).to_bits())?;
                use float::Op::{Add, Mul};
                let u = trace.binary(Mul, &x, &sa)?;
                let v = trace.binary(Mul, &y, &sb)?;
                let scaled = &u.q * &v.q;
                let expected = Q::new(term.into(), 4.into()) * &factor;
                block_error += abs(&((&scaled - expected) * &gain));
                let x = trace.binary(Mul, &u, &ga)?;
                let y = trace.binary(Mul, &v, &gb)?;
                let ideal = &x.q * &y.q;
                global_error += abs(&(&ideal - scaled * &gain));
                let product = trace.binary(Mul, &x, &y)?;
                product_error += abs(&(&product.q - ideal));
                let next = trace.binary(Add, &acc, &product)?;
                accumulation_error += abs(&(&next.q - &acc.q - &product.q));
                acc = next;
            }
            quarters.push(sum);
            reference += Q::new(sum.into(), 4.into()) * factor * &gain;
            trace.graph.results.push(acc.index);
            let target = Target {
                inputs: Default::default(),
                stores: vec![(acc.index, 0, Format::F32)],
                device: trace.graph,
                reference: ordered(output_bits, block, globals)?,
            };
            target
                .prove()
                .with_context(|| format!("block {j} operation order"))?;
            kernel_rne += trace
                .model
                .check_closed(|_, _| {})
                .with_context(|| format!("block {j} rounding"))?;
            output_bits = F.representative(acc.rank) as u32;
        }
        let absolute_error = abs(&(value(output_bits)? - &reference));
        let bound = &block_error + &global_error + &product_error + &accumulation_error;
        ensure!(absolute_error <= bound, "inconsistent NVFP4 error bound");
        if let Some(expected) = self.expected_bits {
            ensure!(output_bits == expected, "NVFP4 accumulator bits differ");
        }
        if let Some(limit) = self.max_error_bits {
            ensure!(bound <= value(limit)?, "NVFP4 error bound exceeds limit");
        }
        Ok(Certificate {
            model: format!("nvfp4-ordered-f32-v1/{}", float::Model::VERSION),
            input_digest: digest(&serde_json::to_vec(self)?),
            quarters,
            output_bits,
            reference: reference.to_string(),
            absolute_error: absolute_error.to_string(),
            block_scale_error: block_error.to_string(),
            global_scale_error: global_error.to_string(),
            product_error: product_error.to_string(),
            accumulation_error: accumulation_error.to_string(),
            error_bound: bound.to_string(),
            kernel_rne,
        })
    }

    pub fn verify(&self, proof: &Certificate) -> Result<()> {
        ensure!(self.prove()? == *proof, "NVFP4 dot certificate mismatch");
        Ok(())
    }
}
