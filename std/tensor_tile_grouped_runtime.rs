//! One kernel for all group tables. Only the host constructs offsets and
//! loop counts. No address supplied by the caller is trusted by the kernel.
use super::super::tile_dense::dense_offset;
#[cfg(feature = "cutile")]
use super::super::{Tensor, TileMath};
use super::{Carry, Error, TileProduct, dtype};
use std::fmt::Write;

const FIELDS: [&str; 7] = [
    "rows",
    "cols",
    "k",
    "a_start",
    "b_start",
    "out_start",
    "steps",
];

impl TileProduct<'_> {
    #[cfg(feature = "cutile")]
    pub(in super::super) fn bind_groups(
        self,
        table: &Tensor<i64>,
        a: &[i64],
        b: &[i64],
        bias: &[i64],
    ) -> Result<([u32; 3], Vec<i64>), Error> {
        if !matches!(table.shape(), [1..=65535, 3]) {
            return Err(Error::Shape(
                "groups expects a host i64 tensor of shape [1..65535, 3]".into(),
            ));
        }
        let triples = table
            .host_slice()?
            .iter()
            .map(|&v| {
                usize::try_from(v)
                    .map_err(|_| Error::Shape("group dimensions must be nonnegative".into()))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let layout = TileProduct {
            groups: &triples,
            ..self
        }
        .group_layout()?;
        layout.check_shapes(a, b, bias)?;
        let mut data = Vec::with_capacity(layout.groups.len() * FIELDS.len());
        for group in layout.groups {
            let [m, n, k] = group.shape;
            for step in self.post.nodes {
                if let TileMath::Coord(axis) = step.op
                    && [m, n].get(axis).is_none_or(|&n| n > 1 << 24)
                {
                    return Err(Error::Shape(
                        "tile.coord requires an axis of at most 2^24 elements".into(),
                    ));
                }
            }
            let [a, b, out] = group.offsets;
            let fields: [usize; FIELDS.len()] = [m, n, k, a, b, out, k.div_ceil(self.block[2])];
            data.extend(fields.map(|v| v as i64));
        }
        Ok((layout.grid, data))
    }

    pub fn runtime_group_mlir(self, input: &str, output: &str) -> Result<String, Error> {
        let (src, dst) = self.group_types(input, output)?;
        let [h, w, _] = self.block;
        let mut ir=format!("cuda_tile.module @kernels {{
  entry @airr_tile(%a: !cuda_tile.tile<ptr<{src}>>, %b: !cuda_tile.tile<ptr<{src}>>, %bias: !cuda_tile.tile<ptr<f32>>, %table: !cuda_tile.tile<ptr<i64>>, %dst: !cuda_tile.tile<ptr<{dst}>>) {{
    %bx, %by, %z = get_tile_block_id : tile<i32>
    %x = exti %bx signed : tile<i32> -> tile<i64>
    %y = exti %by signed : tile<i32> -> tile<i64>
    %plane = exti %z signed : tile<i32> -> tile<i64>
    %t0 = make_token : token
    %start = constant <i64: 0> : tile<i64>
    %step = constant <i64: 1> : tile<i64>
    %valid = constant <i1: true> : tile<i1>
    %stride = constant <i64: {}> : tile<i64>
    %record = muli %plane, %stride : tile<i64>\n",FIELDS.len());
        for (i, key) in FIELDS.iter().enumerate() {
            writeln!(ir,"    %field{i} = constant <i64: {i}> : tile<i64>
    %slot{i} = addi %record, %field{i} : tile<i64>
    %ptr{i} = offset %table, %slot{i} : tile<ptr<i64>>, tile<i64> -> tile<ptr<i64>>
    %{key}, %t{} = load_ptr_tko weak %ptr{i}, %valid, %start token=%t{i} : tile<ptr<i64>>, tile<i1>, tile<i64> -> tile<i64>, token",i+1).unwrap();
        }
        writeln!(
            ir,
            "    %height = constant <i64: {h}> : tile<i64>
    %width = constant <i64: {w}> : tile<i64>
    %top = muli %x, %height : tile<i64>
    %left = muli %y, %width : tile<i64>
    %inside_x = cmpi less_than %top, %rows, signed : tile<i64> -> tile<i1>
    %inside_y = cmpi less_than %left, %cols, signed : tile<i64> -> tile<i1>
    %run = andi %inside_x, %inside_y : tile<i1>
    %after = if %run -> (token) {{"
        )
        .unwrap();
        self.group_body(&mut ir, src, dst, &format!("t{}", FIELDS.len()))?;
        writeln!(ir,"    yield %done : token\n    }} else {{\n    yield %t{} : token\n    }}\n    return\n  }}\n}}",FIELDS.len()).unwrap();
        Ok(ir)
    }

    pub(super) fn group_types(
        self,
        input: &str,
        output: &str,
    ) -> Result<(&'static str, &'static str), Error> {
        if !self.groups.is_empty() || !self.batch.is_empty() || [self.m, self.n, self.k] != [0; 3] {
            return Err(Error::Shape(
                "runtime groups supply all product dimensions".into(),
            ));
        }
        self.grid()?;
        let (src, dst) = (dtype(input)?, dtype(output)?);
        if self.mma && src == "f32" {
            return Err(Error::Shape("mmaf requires BF16 or FP16 input".into()));
        }
        Ok((src, dst))
    }

    pub(super) fn group_body(
        self,
        ir: &mut String,
        src: &str,
        dst: &str,
        before: &str,
    ) -> Result<(), Error> {
        let [h, w, _] = self.block;
        let s = format!("{h}x{w}x");
        let acc = format!("tile<{s}f32>");
        dense_offset(ir, "", ["x", "y"], ["rows", "cols"], [h, w]);
        address(ir, "bias", "bias", "f32", "out", "", [h, w]);
        writeln!(ir,"    %pad = constant <f32: 0.0> : {acc}
    %acc0, %tbias = load_ptr_tko weak %bias_addr, %active, %pad token=%{before} : tile<{s}ptr<f32>>, tile<{s}i1>, {acc} -> {acc}, token
    %extract_zero = constant <i32: 0> : tile<i32>
    %prefix, %ready = for %g in (%start to %steps, step %step) : tile<i64> iter_values(%prior = %acc0, %before = %tbias) -> ({acc}, token) {{").unwrap();
        let step = self.accumulate(
            ir,
            src,
            "g",
            None,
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
        address(ir, "dst", "dst", dst, "out", "", [h, w]);
        self.finish(
            ir,
            dst,
            Carry {
                sum: "prefix".into(),
                token: "ready".into(),
            },
            None,
        )?;
        Ok(())
    }
}



pub(super) fn operand_address(ir: &mut String, key: &str, p: &str, src: &str, block: [usize; 2]) {
    let (axes, dims) = if p == "a" {
        (["x", "g"], ["rows", "k"])
    } else {
        (["g", "y"], ["k", "cols"])
    };
    let prefix = format!("{p}_");
    dense_offset(ir, &prefix, axes, dims, block);
    address(ir, key, p, src, p, &prefix, block);
}

fn address(
    ir: &mut String,
    key: &str,
    p: &str,
    dtype: &str,
    base: &str,
    prefix: &str,
    [h, w]: [usize; 2],
) {
    let ptr = format!("tile<{h}x{w}xptr<{dtype}>>");
    writeln!(ir,"    %{key}_first = offset %{p}, %{base}_start : tile<ptr<{dtype}>>, tile<i64> -> tile<ptr<{dtype}>>
    %{key}_one = reshape %{key}_first : tile<ptr<{dtype}>> -> tile<1x1xptr<{dtype}>>
    %{key}_ptr = broadcast %{key}_one : tile<1x1xptr<{dtype}>> -> {ptr}
    %{key}_addr = offset %{key}_ptr, %{prefix}offset : {ptr}, tile<{h}x{w}xi64> -> {ptr}").unwrap();
    if key != "bias" {
        writeln!(
            ir,
            "    %{key}_mask = reshape %{prefix}active : tile<{h}x{w}xi1> -> tile<{h}x{w}xi1>"
        )
        .unwrap();
    }
}
