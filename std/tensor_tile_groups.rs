//! Packed, ragged GEMM. One plane of the grid belongs to one group.
//! A plane uses only its own live rectangle and its own K loop.
use super::{Error, TileProduct};
use std::fmt::Write;

#[derive(Clone, Copy, Debug)]
pub struct TileGroup {
    pub shape: [usize; 3],
    pub offsets: [usize; 3],
    pub grid: [u32; 3],
}

#[derive(Debug)]
pub struct TileGrouping {
    pub groups: Vec<TileGroup>,
    pub grid: [u32; 3],
    pub counts: [usize; 3],
}

impl TileGrouping {
    pub(super) fn check_shapes(&self, a: &[i64], b: &[i64], bias: &[i64]) -> Result<(), Error> {
        if [a, b, bias]
            .into_iter()
            .zip(self.counts)
            .any(|(s, n)| s != [n as i64])
        {
            return Err(Error::Shape(
                "grouped Tile product requires exact packed vector lengths".into(),
            ));
        }
        Ok(())
    }
}

impl TileProduct<'_> {
    fn member(self, [m, n, k]: [usize; 3]) -> Self {
        Self {
            groups: &[],
            m,
            n,
            k,
            ..self
        }
    }

    pub fn group_layout(self) -> Result<TileGrouping, Error> {
        let (shapes, extra) = self.groups.as_chunks::<3>();
        if !self.batch.is_empty() || !extra.is_empty() || !(1..=65535).contains(&shapes.len()) {
            return Err(Error::Shape(
                "expected 1 to 65535 Tile groups of [M,N,K]".into(),
            ));
        }
        let mut counts = [0usize; 3];
        let mut grid = [0, 0, shapes.len() as u32];
        let mut groups = Vec::with_capacity(shapes.len());
        for &shape in shapes {
            let [m, n, k] = shape;
            let local = self.member(shape).grid()?;
            groups.push(TileGroup {
                shape,
                offsets: counts,
                grid: local,
            });
            if m != 0 && n != 0 {
                grid[0] = grid[0].max(local[0]);
                grid[1] = grid[1].max(local[1]);
            }
            // grid checked each product. The concatenated tensors must
            // also fit in signed byte offsets, including the f32 bias.
            for (sum, len) in counts.iter_mut().zip([m * k, k * n, m * n]) {
                *sum = sum
                    .checked_add(len)
                    .filter(|&v| v <= i64::MAX as usize / 4)
                    .ok_or(Error::Overflow("packed Tile group bytes"))?;
            }
        }
        Ok(TileGrouping {
            groups,
            grid,
            counts,
        })
    }

    pub(super) fn grouped_mlir(self, src: &str, dst: &str) -> Result<String, Error> {
        let layout = self.group_layout()?;
        let mut ir=format!("cuda_tile.module @kernels {{
  entry @airr_tile(%base_a: !cuda_tile.tile<ptr<{src}>>, %base_b: !cuda_tile.tile<ptr<{src}>>, %base_bias: !cuda_tile.tile<ptr<f32>>, %base_dst: !cuda_tile.tile<ptr<{dst}>>) {{
    %bx, %by, %z = get_tile_block_id : tile<i32>
    %t0 = make_token : token
    %zero = constant <i32: 0> : tile<i32>\n");
        let mut token = "t0".to_owned();
        for (i, g) in layout.groups.iter().enumerate() {
            let [x, y, _] = g.grid;
            if x == 0 || y == 0 {
                continue;
            }
            let [a, b, c] = g.offsets;
            writeln!(
                ir,
                "    %group{i} = constant <i32: {i}> : tile<i32>
    %gx{i} = constant <i32: {x}> : tile<i32>
    %gy{i} = constant <i32: {y}> : tile<i32>
    %plane{i} = cmpi equal %z, %group{i}, signed : tile<i32> -> tile<i1>
    %live_x{i} = cmpi less_than %bx, %gx{i}, signed : tile<i32> -> tile<i1>
    %live_y{i} = cmpi less_than %by, %gy{i}, signed : tile<i32> -> tile<i1>
    %rect{i} = andi %live_x{i}, %live_y{i} : tile<i1>
    %run{i} = andi %plane{i}, %rect{i} : tile<i1>
    %after{i} = if %run{i} -> (token) {{"
            )
            .unwrap();
            for (p, ty, offset) in [
                ("a", src, a),
                ("b", src, b),
                ("bias", "f32", c),
                ("dst", dst, c),
            ] {
                if g.shape[2] == 0 && matches!(p, "a" | "b") {
                    continue;
                }
                writeln!(
                    ir,
                    "    %{p}_start = constant <i64: {offset}> : tile<i64>
    %{p} = offset %base_{p}, %{p}_start : tile<ptr<{ty}>>, tile<i64> -> tile<ptr<{ty}>>"
                )
                .unwrap();
            }
            self.member(g.shape).body(&mut ir, src, dst, &token)?;
            writeln!(
                ir,
                "    yield %done : token\n    }} else {{\n    yield %{token} : token\n    }}"
            )
            .unwrap();
            token = format!("after{i}");
        }
        ir.push_str("    return\n  }\n}\n");
        Ok(ir)
    }
}
