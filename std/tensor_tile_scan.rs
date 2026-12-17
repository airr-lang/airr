//! A scan of the entire matrix axis. Each parent holds exactly one
//! inclusive carry per boundary between child blocks, never a padded tail.
use super::{Error, TileExpr, TileMapping, TileMath, TileMatrix, TileStep, tile_expr};
use std::fmt::Write;

#[derive(Clone, Copy, Debug)]
pub struct TileScan {
    pub block: [usize; 2],
    pub axis: usize,
    pub reverse: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct ScanLevel {
    pub shape: [i64; 2],
    pub grid: [u32; 3],
}

impl TileScan {
    fn check(self) -> Result<(), Error> {
        tile_expr::check_block(self.block)?;
        if self.axis > 1 || self.block[self.axis] < 2 {
            return Err(Error::Shape(
                "whole-axis Tile scan requires at least two lanes on its axis".into(),
            ));
        }
        Ok(())
    }

    pub fn levels(self, input: &[i64]) -> Result<Vec<ScanLevel>, Error> {
        self.check()?;
        let &[rows, cols] = input else {
            return Err(Error::Shape(
                "whole-axis Tile scan requires a matrix".into(),
            ));
        };
        if rows < 0 || cols < 0 {
            return Err(Error::Shape("negative Tile scan dimension".into()));
        }
        let mut shape = [rows, cols];
        let mut levels = Vec::new();
        loop {
            let view = TileMatrix {
                shape: shape.map(|n| n as usize),
                block: self.block,
                input: TileMapping::Matrix,
                input_stride: shape[1] as usize,
                output_stride: shape[1] as usize,
                input_offset: 0,
                output_offset: 0,
            };
            let grid = view.bounds()?.grid;
            if shape.contains(&0) {
                break;
            }
            levels.push(ScanLevel { shape, grid });
            if grid[self.axis] == 1 {
                break;
            }
            shape[self.axis] = i64::from(grid[self.axis] - 1);
        }
        Ok(levels)
    }

    pub fn steps(self) -> [TileStep<'static>; 2] {
        [
            TileStep {
                op: TileMath::Scan(self.axis, self.reverse),
                inputs: &[0],
            },
            TileStep {
                op: TileMath::Add,
                inputs: &[1, 0],
            },
        ]
    }

    /// The images do not depend on the input length or number of levels.
    pub fn mlir(self) -> Result<[String; 3], Error> {
        self.check()?;
        let steps = self.steps();
        let scan = TileExpr {
            nodes: &steps[..1],
            result: 1,
            indices: &[],
        };
        let merge = TileExpr {
            nodes: &steps[1..],
            result: 2,
            indices: &[],
        };
        Ok([
            scan.dense_mlir(1, self.block)?,
            scan.dense_kernel(1, self.block, Some(Transfer::Collect(self)))?,
            merge.dense_kernel(2, self.block, Some(Transfer::Distribute(self)))?,
        ])
    }
}

#[derive(Clone, Copy)]
pub(super) enum Transfer {
    Collect(TileScan),
    Distribute(TileScan),
}

impl Transfer {
    // The last input is the adjacent level. Its other dimension is
    // unchanged. Mask BEFORE pointer arithmetic even for the block that
    // has no carry, where the candidate parent index can be -1.
    pub(super) fn address(self, ir: &mut String, int: &str, mask: &str) {
        let (Self::Collect(p) | Self::Distribute(p)) = self;
        let axis = p.axis;
        writeln!(
            ir,
            "    %adj1 = reshape %neighbor : tile<i64> -> tile<1x1xi64>
    %adjlen = broadcast %adj1 : tile<1x1xi64> -> {int}"
        )
        .unwrap();
        match self {
            Self::Collect(_) => {
                // In forward order take the last value before a boundary.
                // In reverse order take the first value after it.
                let coord = ["row", "col"][axis];
                let width = p.block[axis];
                let offset = width - usize::from(!p.reverse);
                writeln!(
                    ir,
                    "    %span = constant <i64: {width}> : {int}
    %shift = constant <i64: {offset}> : {int}
    %start = muli %{coord}, %span : {int}
    %candidate = addi %start, %shift : {int}"
                )
                .unwrap();
            }
            Self::Distribute(_) => {
                let b = ["x", "y"][axis];
                let delta = if p.reverse { 0 } else { -1 };
                writeln!(
                    ir,
                    "    %plane1 = reshape %{b} : tile<i64> -> tile<1x1xi64>
    %plane = broadcast %plane1 : tile<1x1xi64> -> {int}
    %delta = constant <i64: {delta}> : {int}
    %candidate = addi %plane, %delta : {int}"
                )
                .unwrap();
            }
        }
        let (row, col, stride) = if axis == 0 {
            ("adjindex", "col", "clen")
        } else {
            ("row", "adjindex", "adjlen")
        };
        // Unsigned comparison rejects -1 and the one-past-end sentinel.
        writeln!(
            ir,
            "    %inside = cmpi less_than %candidate, %adjlen, unsigned : {int} -> {mask}
    %linked = andi %active, %inside : {mask}
    %adjindex = select %linked, %candidate, %zero : {mask}, {int}
    %adjbase = muli %{row}, %{stride} : {int}
    %adjoffset = addi %adjbase, %{col} : {int}"
        )
        .unwrap();
    }
}
