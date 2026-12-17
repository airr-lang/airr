//! Packed rows, fixed K and N, and one untrusted count per expert.
//! Only the bounded offsets produced by the first kernel reach the GEMM.
//! An unused suffix of the output is zeroed before any expert writes.
use super::super::{TileMath, tile_expr};
use super::{Error, TileProduct};
use std::fmt::Write;

impl TileProduct<'_> {
    pub const COUNT_WIDTH: usize = 128;
    pub const MAX_COUNT: usize = 1 << 24;

    pub fn count_grid(
        self,
        a: &[i64],
        b: &[i64],
        bias: &[i64],
        counts: &[i64],
    ) -> Result<[u32; 3], Error> {
        let bad = || {
            Error::Shape(
                "group_counts expects [R,K], [G,K,N], [R,N] and [G], with 1 to 65535 groups".into(),
            )
        };
        let (&[r, k], &[g, bk, n], &[rows, cols], &[ng]) = (a, b, bias, counts) else {
            return Err(bad());
        };
        if [r, k, n].iter().any(|&v| v < 0)
            || !(1..=65535).contains(&g)
            || (bk, rows, cols, ng) != (k, r, n, g)
            || !self.groups.is_empty()
            || !self.batch.is_empty()
            || [self.m, self.n, self.k] != [0; 3]
        {
            return Err(bad());
        }
        let (m, k, n, g) = (r as usize, k as usize, n as usize, g as usize);
        let [x, y, _] = TileProduct { m, k, n, ..self }.grid()?;
        // grid() bounds the two row buffers and one matrix of weights.
        // Check the whole bank before forming plane*K*N on the device.
        if (k * n)
            .checked_mul(g)
            .is_none_or(|len| len > i64::MAX as usize / 4)
        {
            return Err(Error::Overflow("Tile expert weights"));
        }
        for step in self.post.nodes {
            if let TileMath::Coord(axis) = step.op
                && [m.min(Self::MAX_COUNT), n]
                    .get(axis)
                    .is_none_or(|&v| v > 1 << 24)
            {
                return Err(Error::Shape(
                    "tile.coord requires an axis of at most 2^24 elements".into(),
                ));
            }
        }
        // Give every group a share of the row grid. An expert with more
        // rows takes additional iterations of the strided outer loop.
        let share = x.div_ceil(g as u32);
        let parallel = 128u32.div_ceil(g as u32 * y.max(1));
        Ok([x.min(share.max(parallel)), y, g as u32])
    }

    /// Build G+1 monotone row boundaries. Scan in i64 so cumulative
    /// offsets remain exact even when the sum of f32 counts exceeds 2^24.
    pub fn count_prefix_mlir() -> String {
        let w = Self::COUNT_WIDTH;
        let mut ir=format!("cuda_tile.module @kernels {{
  entry @airr_tile(%counts: !cuda_tile.tile<ptr<f32>>, %ends: !cuda_tile.tile<ptr<i64>>, %groups: !cuda_tile.tile<i64>, %capacity: !cuda_tile.tile<i64>, %chunks: !cuda_tile.tile<i64>) {{
    %start = constant <i64: 0> : tile<i64>
    %step = constant <i64: 1> : tile<i64>
    %valid = constant <i1: true> : tile<i1>
    %t0 = make_token : token
    %t1 = store_ptr_tko weak %ends, %start, %valid token=%t0 : tile<ptr<i64>>, tile<i64>, tile<i1> -> token
    %base = offset %ends, %step : tile<ptr<i64>>, tile<i64> -> tile<ptr<i64>>
    %last = constant <i32: {}> : tile<i32>
    %zero = constant <i64: 0> : tile<{w}xi64>
    %pad = constant <f32: 0.0> : tile<{w}xf32>
    %max = constant <f32: {}.0> : tile<{w}xf32>\n",w-1,Self::MAX_COUNT);
        for (name, ty) in [
            ("counts", "ptr<f32>"),
            ("base", "ptr<i64>"),
            ("groups", "i64"),
            ("capacity", "i64"),
        ] {
            writeln!(
                ir,
                "    %{name}1 = reshape %{name} : tile<{ty}> -> tile<1x{ty}>
    %{name}_all = broadcast %{name}1 : tile<1x{ty}> -> tile<{w}x{ty}>"
            )
            .unwrap();
        }
        writeln!(ir,"    %total, %done = for %chunk in (%start to %chunks, step %step) : tile<i64> iter_values(%prior = %start, %before = %t1) -> (tile<i64>, token) {{").unwrap();
        tile_expr::coordinate(&mut ir, "i", "chunk", w);
        let int = format!("tile<{w}xi64>");
        let flt = format!("tile<{w}xf32>");
        let mask = format!("tile<{w}xi1>");
        let src = format!("tile<{w}xptr<f32>>");
        let dst = format!("tile<{w}xptr<i64>>");
        writeln!(ir,"    %live = cmpi less_than %iidx, %groups_all, signed : {int} -> {mask}
    %idx = select %live, %iidx, %zero : {mask}, {int}
    %in = offset %counts_all, %idx : {src}, {int} -> {src}
    %raw, %loaded = load_ptr_tko weak %in, %live, %pad token=%before : {src}, {mask}, {flt} -> {flt}, token
    %floor = floor %raw : {flt}
    %whole = cmpf equal ordered %raw, %floor : {flt} -> {mask}
    %lo = cmpf greater_than_or_equal ordered %raw, %pad : {flt} -> {mask}
    %hi = cmpf less_than_or_equal ordered %raw, %max : {flt} -> {mask}
    %range = andi %lo, %hi : {mask}
    %ok = andi %whole, %range : {mask}
    %checked = select %ok, %raw, %pad : {mask}, {flt}
    %count = ftoi %checked signed : {flt} -> {int}
    %local = scan %count dim=0 reverse=false identities=[0 : i64] : {int} -> {int}
    (%left: !cuda_tile.tile<i64>, %right: !cuda_tile.tile<i64>) {{
      %pair = addi %left, %right : tile<i64>
      yield %pair : tile<i64>
    }}
    %prior1 = reshape %prior : tile<i64> -> tile<1xi64>
    %carry = broadcast %prior1 : tile<1xi64> -> {int}
    %end = addi %carry, %local : {int}
    %fits = cmpi less_than %end, %capacity_all, signed : {int} -> {mask}
    %bounded = select %fits, %end, %capacity_all : {mask}, {int}
    %out = offset %base_all, %idx : {dst}, {int} -> {dst}
    %ready = store_ptr_tko weak %out, %bounded, %live token=%loaded : {dst}, {int}, {mask} -> token
    %next1 = extract %bounded[%last] : {int} -> tile<1xi64>
    %next = reshape %next1 : tile<1xi64> -> tile<i64>
    continue %next, %ready : tile<i64>, token
    }}
    return
  }}
}}").unwrap();
        ir
    }

    pub fn counted_mlir(self, input: &str, output: &str) -> Result<String, Error> {
        let (src, dst) = self.group_types(input, output)?;
        let h = self.block[0];
        let mut ir=format!("cuda_tile.module @kernels {{
  entry @airr_tile(%a: !cuda_tile.tile<ptr<{src}>>, %b: !cuda_tile.tile<ptr<{src}>>, %bias: !cuda_tile.tile<ptr<f32>>, %ends: !cuda_tile.tile<ptr<i64>>, %dst: !cuda_tile.tile<ptr<{dst}>>, %k: !cuda_tile.tile<i64>, %cols: !cuda_tile.tile<i64>, %steps: !cuda_tile.tile<i64>, %stride: !cuda_tile.tile<i64>) {{
    %bx, %by, %z = get_tile_block_id : tile<i32>
    %first = exti %bx signed : tile<i32> -> tile<i64>
    %y = exti %by signed : tile<i32> -> tile<i64>
    %plane = exti %z signed : tile<i32> -> tile<i64>
    %t0 = make_token : token
    %start = constant <i64: 0> : tile<i64>
    %step = constant <i64: 1> : tile<i64>
    %neg = constant <i64: -1> : tile<i64>
    %valid = constant <i1: true> : tile<i1>
    %next_plane = addi %plane, %step : tile<i64>
    %lo = offset %ends, %plane : tile<ptr<i64>>, tile<i64> -> tile<ptr<i64>>
    %hi = offset %ends, %next_plane : tile<ptr<i64>>, tile<i64> -> tile<ptr<i64>>
    %begin, %t1 = load_ptr_tko weak %lo, %valid, %start token=%t0 : tile<ptr<i64>>, tile<i1>, tile<i64> -> tile<i64>, token
    %end, %t2 = load_ptr_tko weak %hi, %valid, %start token=%t1 : tile<ptr<i64>>, tile<i1>, tile<i64> -> tile<i64>, token
    %negative = muli %begin, %neg : tile<i64>
    %rows = addi %end, %negative : tile<i64>
    %a_start = muli %begin, %k : tile<i64>
    %out_start = muli %begin, %cols : tile<i64>
    %weight_size = muli %k, %cols : tile<i64>
    %b_start = muli %plane, %weight_size : tile<i64>
    %tail = constant <i64: {}> : tile<i64>
    %log_height = constant <i64: {}> : tile<i64>
    %padded = addi %rows, %tail : tile<i64>
    %tiles = shri %padded, %log_height unsigned : tile<i64>
    %after = for %x in (%first to %tiles, step %stride) : tile<i64> iter_values(%current = %t2) -> (token) {{
",h-1,h.ilog2());
        self.group_body(&mut ir, src, dst, "current")?;
        ir.push_str("    continue %done : token\n    }\n    return\n  }\n}\n");
        Ok(ir)
    }
}
