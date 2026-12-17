//! An output block owns a row or column stripe. Read the contraction
//! dimension in chunks and fold only the valid slices in a fixed binary tree.
use super::{Error, tile_matrix::TileView};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TileFold {
    Sum,
    Max,
    Mean,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TileReduction {
    pub shape: [usize; 2],
    pub axis: usize,
    pub width: usize,
    pub chunk: usize,
    pub op: TileFold,
}

#[derive(Clone, Copy, Debug)]
pub enum FoldStep {
    Slice { block: usize, lane: usize },
    Add(usize, usize),
    Max(usize, usize),
    Mean(usize, usize),
    Zero,
}

/// One vector operation consumes adjacent pairs. A trailing unpaired
/// lane is forwarded unchanged, even for signed zero or NaN.
#[derive(Clone, Copy, Debug)]
pub(super) struct PairLevel {
    pub width: usize,
    pub pairs: usize,
    pub odd: bool,
}

impl TileReduction {
    /// Expand the active lanes of each vector level into the same checked
    /// tree as the scalar lowering. No device code is unrolled per lane.
    pub(super) fn pair_levels(self) -> Result<Vec<PairLevel>, Error> {
        let stage = self.unrolled()?;
        let n = self.shape[self.axis];
        if n == 0 || n > self.chunk {
            return Err(Error::Shape("invalid Tile block reduction extent".into()));
        }
        let mut steps = (0..n)
            .map(|lane| FoldStep::Slice { block: 0, lane })
            .collect::<Vec<_>>();
        let mut live: Vec<_> = (0..n).collect();
        let mut levels = Vec::new();
        let mut width = self.chunk;
        while width > 1 {
            let pairs = live.len() / 2;
            let odd = !live.len().is_multiple_of(2);
            levels.push(PairLevel { width, pairs, odd });
            for j in 0..pairs {
                let (a, b) = (live[2 * j], live[2 * j + 1]);
                live[j] = steps.len();
                steps.push(if self.op == TileFold::Max {
                    FoldStep::Max(a, b)
                } else {
                    FoldStep::Add(a, b)
                });
            }
            if odd {
                live[pairs] = live[2 * pairs];
            }
            live.truncate(pairs + usize::from(odd));
            width /= 2;
        }
        if self.op == TileFold::Mean {
            steps.push(FoldStep::Mean(live[0], n));
        }
        if live.len() != 1 || !stage.valid_tree(n, &steps) {
            return Err(Error::Shape("invalid Tile vector reduction tree".into()));
        }
        Ok(levels)
    }

    /// Bind the axis from the actual tensor. Explicit dimensions constrain it
    /// on every launch, including cache hits and zero-sized results.
    #[doc(hidden)]
    pub fn bind(
        input: &[i64],
        count: i64,
        expected: Option<[i64; 2]>,
        op: TileFold,
        axis: usize,
        [width, chunk]: [usize; 2],
        single: bool,
    ) -> Result<Self, Error> {
        let &[m, n] = input else {
            return Err(Error::Shape(
                "Tile reduction requires a rank-two input".into(),
            ));
        };
        if axis > 1 || m < 0 || n < 0 || expected.is_some_and(|s| s != [m, n]) {
            return Err(Error::Shape("Tile reduction input shape mismatch".into()));
        }
        if count != input[1 - axis] {
            return Err(Error::Shape("Tile reduction out_shape mismatch".into()));
        }
        let shape = [m as usize, n as usize];
        if single && shape[axis] > chunk {
            return Err(Error::Shape(
                "tile.load must cover the reduction axis".into(),
            ));
        }
        let plan = Self {
            shape,
            axis,
            width,
            chunk,
            op,
        };
        plan.grid()?;
        Ok(plan)
    }

    pub fn grid(self) -> Result<[u32; 3], Error> {
        if self.axis > 1
            || !self.width.is_power_of_two()
            || !self.chunk.is_power_of_two()
            || self
                .width
                .checked_mul(self.chunk)
                .is_none_or(|n| n > 1 << 20)
        {
            return Err(Error::Shape(
                "invalid reduction axis or power-of-two block".into(),
            ));
        }
        let length = self.shape[self.axis];
        let count = self.shape[1 - self.axis];
        if length == 0 && self.op != TileFold::Sum && count != 0 {
            return Err(Error::Shape(
                "maximum and mean require a nonempty reduction axis".into(),
            ));
        }
        let grid = count.div_ceil(self.width);
        if grid > i32::MAX as usize
            || count
                .checked_mul(length.max(1))
                .is_none_or(|n| n > i64::MAX as usize / 4)
        {
            return Err(Error::Overflow("Tile reduction grid or bytes"));
        }
        Ok([grid as u32, 1, 1])
    }

    /// Cut only at complete levels of the adjacent-pair tree. A partial
    /// matrix has one row per output, regardless of the original axis.
    #[doc(hidden)]
    pub fn stages(self) -> Result<Vec<ReductionStage>, Error> {
        let stages = self.partition()?;
        check_chain(self, &stages)?;
        Ok(stages)
    }

    fn partition(self) -> Result<Vec<ReductionStage>, Error> {
        let [outer, ..] = self.grid()?;
        let original = self.shape[self.axis];
        if original <= 256 {
            return Ok(vec![self.unrolled()?]);
        }
        let count = self.shape[1 - self.axis];
        let mut input = self;
        let mut stages = Vec::new();
        loop {
            let n = input.shape[input.axis];
            // Bound each pass by 64 leaves and at most 16 physical tile loads.
            input.chunk = input.chunk.min(64);
            let span = (input.chunk * 16).min(64).min(n);
            let parts = n.div_ceil(span).max(1);
            let loads = span.div_ceil(input.chunk);
            // The input tile coordinate is part * loads + local_load in i32.
            if parts
                .checked_mul(loads)
                .is_none_or(|k| k > i32::MAX as usize)
            {
                return Err(Error::Overflow("Tile reduction chunk index"));
            }
            let grid = if parts <= 65535 {
                [outer, parts as u32, 1]
            } else if outer <= 65535 {
                [parts as u32, outer, 1]
            } else {
                return Err(Error::Overflow("Tile reduction partial grid"));
            };
            stages.push(ReductionStage {
                input,
                span,
                parts,
                grid,
                divisor: (parts == 1 && self.op == TileFold::Mean && original > 0)
                    .then_some(original),
            });
            if parts == 1 {
                return Ok(stages);
            }
            input.shape = [count, parts];
            input.axis = 1;
            input.chunk = 64.min((1 << 20) / input.width);
        }
    }

    // Preserve the single-program exporters for callers that request a
    // fully unrolled tree. Normal launches and their proofs use stages().
    fn unrolled(self) -> Result<ReductionStage, Error> {
        let grid = self.grid()?;
        let n = self.shape[self.axis];
        if n > 4096 || n.div_ceil(self.chunk) > 256 {
            return Err(Error::Shape(
                "Tile reduction requires multiple stages".into(),
            ));
        }
        Ok(ReductionStage {
            input: self,
            grid,
            parts: 1,
            span: n.max(1),
            divisor: (self.op == TileFold::Mean && n > 0).then_some(n),
        })
    }

    pub fn mlir(self) -> Result<String, Error> {
        Ok(self.unrolled()?.mlir())
    }

    pub fn steps(self) -> Result<Vec<FoldStep>, Error> {
        Ok(self.unrolled()?.steps(self.shape[self.axis]))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ReductionStage {
    pub input: TileReduction,
    pub span: usize,
    pub parts: usize,
    pub grid: [u32; 3],
    pub divisor: Option<usize>,
}

// Verify the cuts independently of the stage selection heuristic. Each
// nonterminal cut removes complete levels of the adjacent-pair tree.
// The final right subtree may be incomplete but must never be padded.
fn check_chain(plan: TileReduction, stages: &[ReductionStage]) -> Result<(), Error> {
    let original = plan.shape[plan.axis];
    let count = plan.shape[1 - plan.axis];
    let outer = count.div_ceil(plan.width);
    let mut shape = plan.shape;
    let mut axis = plan.axis;
    for (index, &stage) in stages.iter().enumerate() {
        let n = shape[axis];
        let last = index + 1 == stages.len();
        let span = stage.span;
        if stage.input.shape != shape
            || stage.input.axis != axis
            || stage.input.width != plan.width
            || stage.input.op != plan.op
            || stage.input.grid().is_err()
            || !(1..=256).contains(&span)
            || !last
                && (!span.is_power_of_two() || span < 2 || !span.is_multiple_of(stage.input.chunk))
        {
            return Err(Error::Shape("inconsistent Tile reduction stage".into()));
        }
        let parts = n.div_ceil(span).max(1);
        let grid = if parts > 65535 {
            [parts, outer, 1]
        } else {
            [outer, parts, 1]
        };
        let divisor = (last && plan.op == TileFold::Mean && original > 0).then_some(original);
        let end = n - (parts - 1) * span;
        let lengths = std::iter::once(if last { n } else { span })
            .chain((!last && end != span).then_some(end));
        if stage.parts != parts
            || last != (parts == 1)
            || !stage.lengths().eq(lengths)
            || stage.divisor != divisor
            || stage.grid.map(|v| v as usize) != grid
        {
            return Err(Error::Shape(
                "incorrect Tile reduction coverage or divisor".into(),
            ));
        }
        for len in stage.lengths() {
            if !stage.valid_tree(len, &stage.steps(len)) {
                return Err(Error::Shape(
                    "incorrect Tile reduction order or valid count".into(),
                ));
            }
        }
        shape = [count, parts];
        axis = 1;
    }
    if stages.is_empty() {
        return Err(Error::Shape("missing Tile reduction stage".into()));
    }
    Ok(())
}

impl ReductionStage {
    // Check an entire local tree in bounded space, independently of the
    // pairing loop. The largest complete prefix must be its left child.
    fn valid_tree(self, len: usize, steps: &[FoldStep]) -> bool {
        if len == 0 {
            return matches!(steps, [FoldStep::Zero]) && self.divisor.is_none();
        }
        let steps = match (self.divisor, steps.split_last()) {
            (Some(d), Some((&FoldStep::Mean(root, n), rest)))
                if n == d && root.checked_add(1) == Some(rest.len()) =>
            {
                rest
            }
            (None, _) => steps,
            _ => return false,
        };
        let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(steps.len());
        for &step in steps {
            let range = match step {
                FoldStep::Slice { block, lane }
                    if lane < self.input.chunk && block < len.div_ceil(self.input.chunk) =>
                {
                    let k = block * self.input.chunk + lane;
                    if k >= len {
                        return false;
                    }
                    (k, k + 1)
                }
                FoldStep::Add(a, b) | FoldStep::Max(a, b)
                    if matches!(step, FoldStep::Max(..)) == (self.input.op == TileFold::Max) =>
                {
                    let (Some(&(start, mid)), Some(&(next, end))) = (ranges.get(a), ranges.get(b))
                    else {
                        return false;
                    };
                    if mid != next || mid - start != 1 << (end - start - 1).ilog2() {
                        return false;
                    }
                    (start, end)
                }
                _ => return false,
            };
            ranges.push(range);
        }
        ranges.len() == 2 * len - 1 && ranges.last() == Some(&(0, len))
    }

    /// One formula for a complete group and, when needed, another for a
    /// shorter last group. Padding must not change -0, NaN or a negative max.
    pub fn lengths(self) -> impl Iterator<Item = usize> {
        let n = self.input.shape[self.input.axis];
        let tail = n % self.span;
        std::iter::once(n.min(self.span)).chain((self.parts > 1 && tail != 0).then_some(tail))
    }

    pub fn steps(self, n: usize) -> Vec<FoldStep> {
        if n == 0 {
            return vec![FoldStep::Zero];
        }
        let mut steps: Vec<_> = (0..n)
            .map(|k| FoldStep::Slice {
                block: k / self.input.chunk,
                lane: k % self.input.chunk,
            })
            .collect();
        let mut level: Vec<_> = (0..n).collect();
        while level.len() > 1 {
            level = level
                .chunks(2)
                .map(|pair| {
                    let [a, b] = *pair else { return pair[0] };
                    let id = steps.len();
                    steps.push(if self.input.op == TileFold::Max {
                        FoldStep::Max(a, b)
                    } else {
                        FoldStep::Add(a, b)
                    });
                    id
                })
                .collect();
        }
        if let Some(denom) = self.divisor {
            steps.push(FoldStep::Mean(level[0], denom));
        }
        steps
    }

    pub fn mlir(self) -> String {
        let TileReduction {
            shape,
            width,
            chunk,
            axis,
            ..
        } = self.input;
        let count = shape[1 - axis];
        let (outer, part) = if self.parts > 65535 {
            ("y", "x")
        } else {
            ("x", "y")
        };
        let mut ir = String::from(
            "cuda_tile.module @kernels {\n  entry @airr_tile(%src: !cuda_tile.tile<ptr<f32>>, %dst: !cuda_tile.tile<ptr<f32>>) {\n    %x, %y, %z = get_tile_block_id : tile<i32>\n    %t0 = make_token : token\n    %zero = constant <i32: 0> : tile<i32>\n",
        );
        let block = if axis == 1 {
            [width, chunk]
        } else {
            [chunk, width]
        };
        let src = format!("{}x{}x", block[0], block[1]);
        let groups = self.span.min(shape[axis]).div_ceil(chunk);
        if self.parts > 1 {
            writeln!(
                ir,
                "    %groups = constant <i32: {groups}> : tile<i32>
    %group_base = muli %{part}, %groups : tile<i32>"
            )
            .unwrap();
        }
        for b in 0..groups {
            let k = format!("group{b}");
            if self.parts == 1 {
                writeln!(ir, "    %{k} = constant <i32: {b}> : tile<i32>").unwrap();
            } else {
                writeln!(
                    ir,
                    "    %local{b} = constant <i32: {b}> : tile<i32>
    %{k} = addi %group_base, %local{b} : tile<i32>"
                )
                .unwrap();
            }
            TileView {
                pointer: "src",
                dtype: "f32",
                axes: if axis == 1 { [outer, &k] } else { [&k, outer] },
                shape,
                block,
                stride: shape[1],
                offset: 0,
            }
            .address(&mut ir, &format!("part{b}"));
            writeln!(ir,"    %pad{b} = constant <f32: 0.0> : tile<{src}f32>
    %part{b}, %t{} = load_ptr_tko weak %part{b}_addr, %part{b}_mask, %pad{b} token=%t{b} : tile<{src}ptr<f32>>, tile<{src}i1>, tile<{src}f32> -> tile<{src}f32>, token",b+1).unwrap();
        }
        let ty = format!("tile<{width}x1xf32>");
        let mut result = String::new();
        for (variant, length) in self.lengths().enumerate() {
            let prefix = if variant == 0 { "" } else { "tail" };
            let steps = self.steps(length);
            for (i, &step) in steps.iter().enumerate() {
                let v = format!("%{prefix}v{i}");
                let operand = |j| format!("%{prefix}v{j}");
                match step {
                    FoldStep::Slice { block, lane } => {
                        let k = format!("%{prefix}k{i}");
                        writeln!(ir, "    {k} = constant <i32: {lane}> : tile<i32>").unwrap();
                        let source = format!("%part{block}");
                        if axis == 1 {
                            writeln!(
                                ir,
                                "    {v} = extract {source}[%zero, {k}] : tile<{src}f32> -> {ty}"
                            )
                            .unwrap();
                        } else {
                            let col = format!("%{prefix}col{i}");
                            let row = format!("tile<1x{width}xf32>");
                            writeln!(
                                ir,
                                "    {col} = extract {source}[{k}, %zero] : tile<{src}f32> -> {row}"
                            )
                            .unwrap();
                            writeln!(ir, "    {v} = reshape {col} : {row} -> {ty}").unwrap();
                        }
                    }
                    FoldStep::Add(a, b) => {
                        writeln!(
                            ir,
                            "    {v} = addf {}, {} rounding<nearest_even> : {ty}",
                            operand(a),
                            operand(b)
                        )
                        .unwrap();
                    }
                    FoldStep::Max(a, b) => {
                        writeln!(
                            ir,
                            "    {v} = maxf {}, {} propagate_nan : {ty}",
                            operand(a),
                            operand(b)
                        )
                        .unwrap();
                    }
                    FoldStep::Mean(sum, n) => {
                        writeln!(ir, "    %count = constant <f32: {n}.0> : {ty}").unwrap();
                        writeln!(
                            ir,
                            "    {v} = divf {}, %count rounding<nearest_even> : {ty}",
                            operand(sum)
                        )
                        .unwrap();
                    }
                    FoldStep::Zero => {
                        writeln!(ir, "    {v} = constant <f32: 0.0> : {ty}").unwrap();
                    }
                }
            }

            let root = format!("{prefix}v{}", steps.len() - 1);
            if variant == 0 {
                result = root;
            } else {
                let last = self.parts - 1;
                writeln!(
                    ir,
                    "    %last = constant <i32: {last}> : tile<i32>
    %full = cmpi less_than %{part}, %last, signed : tile<i32> -> tile<i1>
    %flag = reshape %full : tile<i1> -> tile<1x1xi1>
    %whole = broadcast %flag : tile<1x1xi1> -> tile<{width}x1xi1>
    %selected = select %whole, %{result}, %{root} : tile<{width}x1xi1>, {ty}"
                )
                .unwrap();
                result = "selected".into();
            }
        }
        TileView {
            pointer: "dst",
            dtype: "f32",
            axes: [outer, if self.parts == 1 { "zero" } else { part }],
            shape: [count, self.parts],
            block: [width, 1],
            stride: self.parts,
            offset: 0,
        }
        .address(&mut ir, "dst");
        writeln!(ir,"    %done = store_ptr_tko weak %dst_addr, %{result}, %dst_mask token=%t{groups} : tile<{width}x1xptr<f32>>, {ty}, tile<{width}x1xi1> -> token\n    return\n  }}\n}}").unwrap();
        ir
    }
}
