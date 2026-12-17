//! Synchronous K blocking. Strict products widen each valid pair, multiply
//! and then add in f32. Hardware mmaf is a separate, explicit operation.
use super::{Error, tile_expr::convert, tile_matrix::TileView};
use std::fmt::Write;

#[path = "tensor_tile_groups.rs"]
mod groups;
#[path = "tensor_tile_grouped_runtime.rs"]
mod runtime;
#[path = "tensor_tile_counted.rs"]
mod counted;
pub use groups::{TileGroup, TileGrouping};

#[derive(Clone, Copy, Debug)]
pub struct TileProduct<'a> {
    /// Consecutive (M,N,K) triples for packed heterogeneous groups.
    pub groups: &'a [usize],
    pub batch: &'a [usize],
    pub post: super::TileExpr<'a>,
    pub m: usize,
    pub n: usize,
    pub k: usize,
    pub block: [usize; 3],
    pub mma: bool,
}

fn dtype(s: &str) -> Result<&'static str, Error> {
    match s {
        "BF16" => Ok("bf16"),
        "FP16" => Ok("f16"),
        "f32" => Ok("f32"),
        _ => Err(Error::Shape(
            "Tile product expects BF16, FP16 or f32".into(),
        )),
    }
}

struct Carry {
    sum: String,
    token: String,
}

impl TileProduct<'_> {
    pub fn shape(self, rows: usize, cols: usize) -> Vec<i64> {
        self.batch
            .iter()
            .copied()
            .chain([rows, cols])
            .map(|n| n as i64)
            .collect()
    }

    pub(super) fn check_shapes(self, a: &[i64], b: &[i64], bias: &[i64]) -> Result<(), Error> {
        if !self.groups.is_empty() {
            return self.group_layout()?.check_shapes(a, b, bias);
        }
        if a != self.shape(self.m, self.k)
            || b != self.shape(self.k, self.n)
            || bias != self.shape(self.m, self.n)
        {
            return Err(Error::Shape(
                "Tile product expects [M,K], [K,N] and [M,N] with equal batch dimensions".into(),
            ));
        }
        Ok(())
    }

    fn accumulate(
        self,
        ir: &mut String,
        src: &str,
        group: &str,
        lanes: Option<usize>,
        mut carry: Carry,
    ) -> Carry {
        let [h, w, d] = self.block;
        let acc = format!("tile<{h}x{w}xf32>");
        for (p, axes, shape, block) in [
            ("a", ["bx", group], [self.m, self.k], [h, d]),
            ("b", [group, "by"], [self.k, self.n], [d, w]),
        ] {
            let key = format!("{p}_{group}");
            let size = format!("{}x{}x", block[0], block[1]);
            if lanes.is_some() {
                TileView {
                    pointer: p,
                    dtype: src,
                    axes,
                    shape,
                    block,
                    stride: shape[1],
                    offset: 0,
                }
                .address(ir, &key);
            } else {
                runtime::operand_address(ir, &key, p, src, block);
            }
            writeln!(ir,"    %{key}_pad = constant <{src}: 0.0> : tile<{size}{src}>
    %{key}, %{key}_done = load_ptr_tko weak %{key}_addr, %{key}_mask, %{key}_pad token=%{} : tile<{size}ptr<{src}>>, tile<{size}i1>, tile<{size}{src}> -> tile<{size}{src}>, token",carry.token).unwrap();
            carry.token = format!("{key}_done");
            if !self.mma {
                convert(ir, &format!("wide{key}"), &key, src, "f32", &size);
            }
        }
        if self.mma {
            writeln!(ir,"    %sum_{group} = mmaf %a_{group}, %b_{group}, %{} : tile<{h}x{d}x{src}>, tile<{d}x{w}x{src}>, {acc}",carry.sum).unwrap();
            carry.sum = format!("sum_{group}");
        } else {
            let prefix = if src == "f32" { "" } else { "wide" };
            let zero = if lanes.is_some() {
                "zero"
            } else {
                "extract_zero"
            };
            for k in 0..lanes.unwrap_or(d.min(4096)) {
                let key = format!("{group}_{k}");
                writeln!(
                    ir,
                    "    %idx{key} = constant <i32: {k}> : tile<i32>
    %col{key} = extract %{prefix}a_{group}[%{zero}, %idx{key}] : tile<{h}x{d}xf32> -> tile<{h}x1xf32>
    %row{key} = extract %{prefix}b_{group}[%idx{key}, %{zero}] : tile<{d}x{w}xf32> -> tile<1x{w}xf32>
    %lhs{key} = broadcast %col{key} : tile<{h}x1xf32> -> {acc}
    %rhs{key} = broadcast %row{key} : tile<1x{w}xf32> -> {acc}
    %product{key} = mulf %lhs{key}, %rhs{key} rounding<nearest_even> : {acc}
    %acc{key} = addf %{}, %product{key} rounding<nearest_even> : {acc}",
                    carry.sum
                )
                .unwrap();
                if lanes.is_some() {
                    carry.sum = format!("acc{key}");
                } else {
                    // K padding must preserve the carry, even if it is -0.
                    writeln!(ir,"    %lane{key} = extract %a_cok[%{zero}, %idx{key}] : tile<{h}x{d}xi1> -> tile<1x1xi1>
    %live{key} = broadcast %lane{key} : tile<1x1xi1> -> tile<{h}x{w}xi1>
    %keep{key} = select %live{key}, %acc{key}, %{} : tile<{h}x{w}xi1>, {acc}",carry.sum).unwrap();
                    carry.sum = format!("keep{key}");
                }
            }
        }
        carry
    }

    /// Specialize the K loop to the actual operands before compilation.
    pub fn bind_k(mut self, a: &[i64], b: &[i64], bias: &[i64]) -> Result<Self, Error> {
        if !self.groups.is_empty() {
            return Err(Error::Shape("grouped Tile products specify each K".into()));
        }
        let fail = || Error::Shape("Tile product expects [M,K], [K,N] and [M,N]".into());
        self.k = usize::try_from(*a.last().ok_or_else(fail)?).map_err(|_| fail())?;
        self.grid()?;
        self.check_shapes(a, b, bias)?;
        Ok(self)
    }

    pub fn grid(self) -> Result<[u32; 3], Error> {
        if !self.groups.is_empty() {
            return Ok(self.group_layout()?.grid);
        }
        let [h, w, d] = self.block;
        if !self.block.iter().all(|n| n.is_power_of_two())
            || [(h, w), (h, d), (d, w)]
                .iter()
                .any(|&(a, b)| a.checked_mul(b).is_none_or(|n| n > 1 << 20))
        {
            return Err(Error::Shape("invalid power-of-two product block".into()));
        }
        let (m, n, k) = (self.m, self.n, self.k);
        if k.div_ceil(d) > 256 || !self.mma && k > 4096 {
            return Err(Error::Shape(
                "Tile product exceeds the verified K range".into(),
            ));
        }
        let x = m.div_ceil(h);
        let y = n.div_ceil(w);
        let batch = self
            .batch
            .iter()
            .try_fold(1usize, |acc, &dim| {
                acc.checked_mul(dim).filter(|_| dim <= i64::MAX as usize)
            })
            .ok_or(Error::Overflow("Tile batch count"))?;
        if batch > 65535
            || x > i32::MAX as usize
            || y > 65535
            || [(m, n), (m, k), (k, n)].iter().any(|&(a, b)| {
                a.checked_mul(b)
                    .and_then(|n| n.checked_mul(batch.max(1)))
                    .is_none_or(|n| n > i64::MAX as usize / 4)
            })
        {
            return Err(Error::Overflow("Tile product grid or bytes"));
        }
        Ok([x as u32, y as u32, batch as u32])
    }

    /// Half-open prefixes consumed by the device loop after each group.
    pub fn prefixes(self) -> Result<Vec<usize>, Error> {
        if !self.groups.is_empty() {
            return Err(Error::Shape(
                "expected one Tile group for K prefixes".into(),
            ));
        }
        self.grid()?;
        let d = self.block[2];
        Ok((1..=self.k.div_ceil(d))
            .map(|i| (i * d).min(self.k))
            .collect())
    }

    pub fn mlir(self, input: &str, output: &str) -> Result<String, Error> {
        self.grid()?;
        let (src, dst) = (dtype(input)?, dtype(output)?);
        if self.mma && src == "f32" {
            return Err(Error::Shape("mmaf requires BF16 or FP16 input".into()));
        }
        if !self.groups.is_empty() {
            return self.grouped_mlir(src, dst);
        }
        let base = if self.batch.is_empty() { "" } else { "base_" };
        let mut ir = format!(
            "cuda_tile.module @kernels {{\n  entry @airr_tile(%{base}a: !cuda_tile.tile<ptr<{src}>>, %{base}b: !cuda_tile.tile<ptr<{src}>>, %{base}bias: !cuda_tile.tile<ptr<f32>>, %{base}dst: !cuda_tile.tile<ptr<{dst}>>) {{\n    %bx, %by, %z = get_tile_block_id : tile<i32>\n    %t0 = make_token : token\n    %zero = constant <i32: 0> : tile<i32>\n"
        );
        if !self.batch.is_empty() {
            ir.push_str("    %batch = exti %z signed : tile<i32> -> tile<i64>\n");
            for (p, ty, stride) in [
                ("a", src, self.m * self.k),
                ("b", src, self.k * self.n),
                ("bias", "f32", self.m * self.n),
                ("dst", dst, self.m * self.n),
            ] {
                if self.k == 0 && matches!(p, "a" | "b") {
                    continue;
                }
                writeln!(
                    ir,
                    "    %{p}_plane = constant <i64: {stride}> : tile<i64>
    %{p}_start = muli %batch, %{p}_plane : tile<i64>
    %{p} = offset %base_{p}, %{p}_start : tile<ptr<{ty}>>, tile<i64> -> tile<ptr<{ty}>>"
                )
                .unwrap();
            }
        }
        self.body(&mut ir, src, dst, "t0")?;
        ir.push_str("    return\n  }\n}\n");
        Ok(ir)
    }

    fn body(self, ir: &mut String, src: &str, dst: &str, before: &str) -> Result<(), Error> {
        let [h, w, d] = self.block;
        let s = format!("{h}x{w}x");
        let acc = format!("tile<{s}f32>");
        let out = TileView {
            pointer: "dst",
            dtype: dst,
            axes: ["bx", "by"],
            shape: [self.m, self.n],
            block: [h, w],
            stride: self.n,
            offset: 0,
        };
        TileView {
            pointer: "bias",
            dtype: "f32",
            ..out
        }
        .address(ir, "bias");
        writeln!(ir,"    %pad = constant <f32: 0.0> : {acc}
    %acc0, %t1 = load_ptr_tko weak %bias_addr, %bias_mask, %pad token=%{before} : tile<{s}ptr<f32>>, tile<{s}i1>, {acc} -> {acc}, token").unwrap();
        let groups = self.k / d;
        let mut carry = Carry {
            sum: "acc0".into(),
            token: "t1".into(),
        };
        if groups >= 2 {
            writeln!(ir,"    %one = constant <i32: 1> : tile<i32>
    %limit = constant <i32: {groups}> : tile<i32>
    %prefix, %ready = for %g in (%zero to %limit, step %one) : tile<i32> iter_values(%prior = %acc0, %before = %t1) -> ({acc}, token) {{").unwrap();
            let step = self.accumulate(
                ir,
                src,
                "g",
                Some(d),
                Carry {
                    sum: "prior".into(),
                    token: "before".into(),
                },
            );
            writeln!(
                ir,
                "    continue %{}, %{} : {acc}, token\n    }}",
                step.sum, step.token
            )
            .unwrap();
            carry = Carry {
                sum: "prefix".into(),
                token: "ready".into(),
            };
        } else if groups == 1 {
            carry = self.accumulate(ir, src, "zero", Some(d), carry);
        }
        // Keep the short group outside the loop. A strict product never
        // adds a padded zero to an existing accumulator (including -0).
        if !self.k.is_multiple_of(d) {
            writeln!(ir, "    %tail = constant <i32: {groups}> : tile<i32>").unwrap();
            carry = self.accumulate(ir, src, "tail", Some(self.k % d), carry);
        }
        out.address(ir, "dst");
        self.finish(ir, dst, carry, Some([self.m, self.n]))
    }

    fn finish(
        self,
        ir: &mut String,
        dst: &str,
        carry: Carry,
        logical: Option<[usize; 2]>,
    ) -> Result<(), Error> {
        let [h, w, _] = self.block;
        let s = format!("{h}x{w}x");
        let acc = format!("tile<{s}f32>");
        let Carry {
            sum: mut wide,
            token,
        } = carry;
        let post = self.post;
        if !post.indices.is_empty() || post.needs_key() || post.needs_limit() {
            return Err(Error::Shape(
                "product epilogue cannot use indexed memory or a random key".into(),
            ));
        }
        let types = match logical {
            Some(shape) => super::tile_types([h, w], shape, 1, post.nodes, post.result)?,
            None => post.dense_types(1, [h, w])?,
        };
        if !post.nodes.is_empty() && logical.is_none_or(|s| !s.contains(&0)) {
            if logical.is_some() {
                ir.push_str("    %x = exti %bx signed : tile<i32> -> tile<i64>\n    %y = exti %by signed : tile<i32> -> tile<i64>\n");
            }
            writeln!(ir, "    %v0 = reshape %{wide} : {acc} -> {acc}").unwrap();
            super::tile_expr::emit(ir, &types, post.nodes, logical)?;
            wide = format!("v{}", post.result);
        }
        convert(ir, "narrow", &wide, "f32", dst, &s);
        let result = if dst == "f32" {
            wide.as_str()
        } else {
            "narrow"
        };
        writeln!(ir,"    %done = store_ptr_tko weak %dst_addr, %{result}, %dst_mask token=%{token} : tile<{s}ptr<{dst}>>, tile<{s}{dst}>, tile<{s}i1> -> token").unwrap();
        Ok(())
    }
}
