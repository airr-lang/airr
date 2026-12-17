//! Static two-axis Tile access plan. Offsets and row strides count elements.
//! Validation and IR emission are shared by the compiler and launch wrapper.
use super::Error;
use std::fmt::Write;

#[derive(Clone, Copy, Debug)]
pub struct TileMatrix {
    pub shape: [usize; 2],
    pub block: [usize; 2],
    pub input_stride: usize,
    pub output_stride: usize,
    pub input_offset: usize,
    pub output_offset: usize,
    pub input: TileMapping,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TileMapping {
    Matrix,
    Scale(usize),
    Transposed,
    Vector(usize),
    Gather(usize, usize),
    /// Source shape and bit mask of axes read from dense i64 vectors.
    Take(usize, usize, usize),
    /// Ordered sum over source rows or columns whose i64 target matches.
    ScatterSum(usize, usize, usize),
    /// (axis, start, length) in logical output coordinates.
    Segment(usize, usize, usize),
}

/// Each entry maps a logical coordinate to an absolute row or column.
/// Empty tables are identity maps. Writes must cover each element once.
pub type TileIndex<'a> = [&'a [usize]; 2];

/// Straight-line lowering of a static axis lookup. Adjacent repeats
/// share one range. The last range also handles masked coordinates.
pub fn tile_lookup(table: &[usize]) -> Option<(usize, Vec<(usize, usize)>)> {
    let fallback = *table.last()?;
    let splits = table
        .windows(2)
        .enumerate()
        .rev()
        .filter(|(_, pair)| pair[0] != pair[1])
        .map(|(i, pair)| (i + 1, pair[0]))
        .collect();
    Some((fallback, splits))
}

#[derive(Default, Clone, Copy, Debug)]
pub struct TileExpr<'a> {
    pub nodes: &'a [super::TileStep<'a>],
    pub result: usize,
    /// Optional tables in load order, followed by the store.
    pub indices: &'a [TileIndex<'a>],
}

impl TileExpr<'_> {
    pub fn needs_limit(self) -> bool {
        self.nodes.iter().any(|n| n.op.needs_limit())
    }

    pub fn needs_key(self) -> bool {
        self.nodes
            .iter()
            .any(|n| matches!(n.op, super::TileMath::Keep(_)))
    }

    pub fn check_indices(&self, views: &[TileMatrix]) -> Result<(), Error> {
        if self.indices.is_empty()
            && views
                .iter()
                .all(|v| !matches!(v.input, TileMapping::Gather(..)))
        {
            return Ok(());
        }
        if views.is_empty() || self.indices.len() != views.len() + 1 {
            return Err(Error::Shape(
                "Tile index table count must match loads and store".into(),
            ));
        }
        for (i, axes) in self.indices.iter().enumerate() {
            let store = i == views.len();
            for (axis, &table) in axes.iter().enumerate() {
                let extent = if store {
                    views[0].shape[axis]
                } else {
                    views[i].input_shape()[axis]
                };
                if table.is_empty() {
                    if !store
                        && matches!(views[i].input, TileMapping::Gather(..))
                        && extent != views[0].shape[axis]
                    {
                        return Err(Error::Shape(
                            "unindexed Tile axis length must match output".into(),
                        ));
                    }
                    continue;
                }
                if !store
                    && !matches!(
                        views[i].input,
                        TileMapping::Matrix | TileMapping::Gather(..)
                    )
                {
                    return Err(Error::Shape(
                        "Tile gather uses unpermuted input axes".into(),
                    ));
                }
                if table.len() != views[0].shape[axis] || table.len() > 256 {
                    return Err(Error::Shape(
                        "Tile index count must equal the axis length and be at most 256".into(),
                    ));
                }
                let mut seen = [false; 256];
                for &v in table {
                    if v >= extent {
                        return Err(Error::Shape("Tile index outside logical axis".into()));
                    }
                    if store && std::mem::replace(&mut seen[v], true) {
                        return Err(Error::Shape("duplicate Tile scatter destination".into()));
                    }
                }
            }
        }
        Ok(())
    }

    fn index(&self, i: usize) -> Option<TileIndex<'_>> {
        self.indices
            .get(i)
            .copied()
            .filter(|axes| axes.iter().any(|t| !t.is_empty()))
    }
}

#[derive(Debug)]
pub struct TileBounds {
    pub grid: [u32; 3],
    pub input_elements: usize,
    pub output_elements: usize,
}

fn span([rows, cols]: [usize; 2], stride: usize, offset: usize) -> Result<usize, Error> {
    if rows == 0 || cols == 0 {
        return Ok(0);
    }
    if stride < cols {
        return Err(Error::Shape(
            "Tile row stride must cover the logical columns".into(),
        ));
    }
    (rows - 1)
        .checked_mul(stride)
        .and_then(|n| n.checked_add(cols))
        .and_then(|n| n.checked_add(offset))
        .filter(|&n| n <= i64::MAX as usize / size_of::<f32>())
        .ok_or(Error::Overflow("Tile last byte"))
}

#[derive(Clone, Copy)]
pub(super) struct TileView<'a> {
    pub pointer: &'a str,
    pub dtype: &'a str,
    pub axes: [&'a str; 2],
    pub shape: [usize; 2],
    pub block: [usize; 2],
    pub stride: usize,
    pub offset: usize,
}
impl TileView<'_> {
    pub fn address(&self, ir: &mut String, prefix: &str) {
        self.indexed_address(ir, prefix, [&[], &[]], [0, 0], None);
    }

    fn indexed_address(
        &self,
        ir: &mut String,
        prefix: &str,
        indices: TileIndex<'_>,
        start: [usize; 2],
        take: Option<&TileMatrix>,
    ) {
        let Self {
            pointer,
            dtype,
            axes: [x, y],
            shape: [m, n],
            block: [h, w],
            stride: strides,
            offset,
        } = *self;
        let shape = format!("{h}x{w}x");
        let addr = format!("tile<{shape}ptr<{dtype}>>");
        let int = format!("tile<{shape}i64>");
        let mask = format!("tile<{shape}i1>");
        for (dim, axis, len, unit, expanded) in [
            ("r", x, m, h, format!("{h}x1")),
            ("c", y, n, w, format!("1x{w}")),
        ] {
            let a = format!("{prefix}_{dim}");
            let skip = start[usize::from(dim == "c")];
            let local = if skip == 0 {
                format!("{a}idx")
            } else {
                format!("{a}local")
            };
            // A negative local index precedes this segment. An unsigned
            // comparison excludes both negatives and positions past its end.
            let (shift, sign) = if skip == 0 {
                (String::new(), "signed")
            } else {
                (
                    format!(
                        "    %{a}skip = constant <i64: -{skip}> : tile<{unit}xi64>\n    %{local} = addi %{a}idx, %{a}skip : tile<{unit}xi64>\n"
                    ),
                    "unsigned",
                )
            };
            writeln!(
                ir,
                "    %{a}b = exti %{axis} signed : tile<i32> -> tile<i64>
    %{a}u = constant <i64: {unit}> : tile<i64>
    %{a}base = muli %{a}b, %{a}u : tile<i64>
    %{a}one = reshape %{a}base : tile<i64> -> tile<1xi64>
    %{a}start = broadcast %{a}one : tile<1xi64> -> tile<{unit}xi64>
    %{a}lane = iota : tile<{unit}xi64>
    %{a}idx = addi %{a}start, %{a}lane : tile<{unit}xi64>
{shift}    %{a}axis = reshape %{local} : tile<{unit}xi64> -> tile<{expanded}xi64>
    %{a} = broadcast %{a}axis : tile<{expanded}xi64> -> {int}
    %{a}n = constant <i64: {len}> : {int}
    %{a}ok = cmpi less_than %{a}, %{a}n, {sign} : {int} -> {mask}"
            )
            .unwrap();
        }
        // Each comparison splits the prefix [0,k) from k..len. The
        // suffix already has its final values when the next split is made.
        let mut mapped = [format!("{prefix}_r"), format!("{prefix}_c")];
        for (axis, &table) in indices.iter().enumerate() {
            let Some((fallback, splits)) = tile_lookup(table) else {
                continue;
            };
            let key = mapped[axis].clone();
            let mut value = format!("{key}last");
            writeln!(ir, "    %{value} = constant <i64: {fallback}> : {int}").unwrap();
            for (limit, selected) in splits {
                let t = format!("{key}map{limit}");
                writeln!(
                    ir,
                    "    %{t}_limit = constant <i64: {}> : {int}
    %{t}_test = cmpi less_than %{key}, %{t}_limit, signed : {int} -> {mask}
    %{t}_value = constant <i64: {}> : {int}
    %{t} = select %{t}_test, %{t}_value, %{value} : {mask}, {int}",
                    limit, selected
                )
                .unwrap();
                value = t;
            }
            mapped[axis] = value;
        }
        let mut valid = [format!("{prefix}_rok"), format!("{prefix}_cok")];
        if let Some(view) = take {
            for axis in view.index_axes() {
                let name = format!("{prefix}_index{axis}");
                let bound = view.input_shape()[axis];
                // A negative i64 is above every legal length as an unsigned
                // integer. Do not compute an address from that lane.
                writeln!(
                    ir,
                    "    %{name}_limit = constant <i64: {bound}> : {int}
    %{name}_ok = cmpi less_than %{name}_values, %{name}_limit, unsigned : {int} -> {mask}
    %{name}_active = andi %{}, %{name}_ok : {mask}",
                    valid[axis]
                )
                .unwrap();
                mapped[axis] = format!("{name}_values");
                valid[axis] = format!("{name}_active");
            }
        }
        let [row, col] = mapped;
        let [row_ok, col_ok] = valid;
        // Mask both coordinates before multiplying by the stride. An
        // inactive lane can never overflow or form an invalid pointer.
        let p = prefix;
        writeln!(
            ir,
            "    %{p}_mask = andi %{row_ok}, %{col_ok} : {mask}
    %{p}_zero = constant <i64: 0> : {int}
    %{p}_row = select %{p}_mask, %{row}, %{p}_zero : {mask}, {int}
    %{p}_col = select %{p}_mask, %{col}, %{p}_zero : {mask}, {int}
    %{p}_stride = constant <i64: {strides}> : {int}
    %{p}_base = constant <i64: {offset}> : {int}
    %{p}_pitch = muli %{p}_row, %{p}_stride : {int}
    %{p}_local = addi %{p}_pitch, %{p}_col : {int}
    %{p}_offset = addi %{p}_base, %{p}_local : {int}
    %{p}_one = reshape %{pointer} : tile<ptr<{dtype}>> -> tile<1x1xptr<{dtype}>>
    %{p}_ptr = broadcast %{p}_one : tile<1x1xptr<{dtype}>> -> {addr}
    %{p}_addr = offset %{p}_ptr, %{p}_offset : {addr}, {int} -> {addr}"
        )
        .unwrap();
    }
}

impl TileMatrix {
    pub fn input_shape(&self) -> [usize; 2] {
        let [m, n] = self.shape;
        match self.input {
            TileMapping::Vector(0) => [m, 1],
            TileMapping::Vector(1) => [1, n],
            TileMapping::Scale(0) => [m.div_ceil(self.block[0].max(1)), n],
            TileMapping::Scale(1) => [m, n.div_ceil(self.block[1].max(1))],
            TileMapping::Transposed => [n, m],
            TileMapping::Gather(h, w)
            | TileMapping::Take(h, w, _)
            | TileMapping::ScatterSum(h, w, _) => [h, w],
            TileMapping::Segment(0, _, len) => [len, n],
            TileMapping::Segment(1, _, len) => [m, len],
            _ => [m, n],
        }
    }

    pub fn index_axes(&self) -> impl Iterator<Item = usize> {
        let axes = match self.input {
            TileMapping::Take(_, _, axes) => axes,
            TileMapping::ScatterSum(_, _, axis) if axis < 2 => 1 << axis,
            _ => 0,
        };
        (0..2).filter(move |axis| axes & (1 << axis) != 0)
    }

    pub fn index_length(&self, axis: usize) -> usize {
        if matches!(self.input, TileMapping::ScatterSum(..)) {
            self.input_shape()[axis]
        } else {
            self.shape[axis]
        }
    }

    pub fn bounds(&self) -> Result<TileBounds, Error> {
        let [h, w] = self.block;
        super::tile_expr::check_block(self.block)?;
        if let TileMapping::Scale(axis) = self.input
            && (axis > 1 || self.input_offset != 0 || self.input_stride != self.input_shape()[1])
        {
            return Err(Error::Shape(
                "tile.block_scale requires a dense scale table and axis 0 or 1".into(),
            ));
        }
        if let TileMapping::ScatterSum(_, _, axis) = self.input {
            if axis >= 2 || self.shape[1 - axis] != self.input_shape()[1 - axis] {
                return Err(Error::Shape(
                    "scatter_sum requires equal lengths on the other axis".into(),
                ));
            }
            if self.index_length(axis) > i32::MAX as usize {
                return Err(Error::Overflow("Tile scatter_sum loop bound"));
            }
        }
        if let TileMapping::Take(_, _, axes) = self.input {
            if !(1..=3).contains(&axes) {
                return Err(Error::Shape("invalid Tile gather axes".into()));
            }
            for axis in 0..2 {
                if axes & (1 << axis) == 0 && self.shape[axis] != self.input_shape()[axis] {
                    return Err(Error::Shape(
                        "unindexed Tile axis length must match output".into(),
                    ));
                }
                if self.shape[axis] > i64::MAX as usize / size_of::<i64>() {
                    return Err(Error::Overflow("Tile index vector bytes"));
                }
            }
        }
        if let TileMapping::Segment(axis, start, len) = self.input
            && (axis > 1
                || start
                    .checked_add(len)
                    .is_none_or(|end| end > self.shape[axis]))
        {
            return Err(Error::Shape("Tile cat segment outside output".into()));
        }
        if let TileMapping::Vector(axis) = self.input
            && (axis >= 2 || self.input_offset != 0 || self.input_stride != self.input_shape()[1])
        {
            return Err(Error::Shape(
                "Tile broadcast requires a contiguous vector and axis 0 or 1".into(),
            ));
        }
        let [m, n] = self.shape;
        if [
            m,
            n,
            self.input_shape()[0],
            self.input_shape()[1],
            self.input_stride,
            self.output_stride,
            self.input_offset,
            self.output_offset,
        ]
        .iter()
        .any(|&v| v > i64::MAX as usize)
        {
            return Err(Error::Overflow("Tile i64 dimensions"));
        }
        let (x, y) = (m.div_ceil(h), n.div_ceil(w));
        if x > i32::MAX as usize || y > 65535 {
            return Err(Error::Overflow("Tile grid dimensions"));
        }
        Ok(TileBounds {
            grid: [x as u32, y as u32, 1],
            input_elements: span(self.input_shape(), self.input_stride, self.input_offset)?,
            output_elements: span(self.shape, self.output_stride, self.output_offset)?,
        })
    }

    pub fn mlir(&self) -> Result<String, Error> {
        // Graph capture calls this two-pointer entry without any index slots.
        if self.index_axes().next().is_some() {
            return Err(Error::Shape(
                "indexed Tile launch requires index buffers".into(),
            ));
        }
        Self::pointwise(std::slice::from_ref(self), TileExpr::default())
    }

    /// The output has its own layout. Each read is indexed in the output
    /// grid and may independently exchange both its block and lane axes.
    #[doc(hidden)]
    pub fn pointwise(views: &[Self], expr: TileExpr<'_>) -> Result<String, Error> {
        let TileExpr { nodes, result, .. } = expr;
        expr.check_indices(views)?;
        let Some(out) = views.first() else {
            return Err(Error::Shape("Tile requires at least one read".into()));
        };
        let [h, w] = out.block;
        let ty = format!("tile<{h}x{w}xf32>");
        let mut ir = String::from("cuda_tile.module @kernels {\n  entry @airr_tile(");
        for (i, view) in views.iter().enumerate() {
            view.bounds()?;
            if view.shape != out.shape
                || view.block != out.block
                || view.output_stride != out.output_stride
                || view.output_offset != out.output_offset
            {
                return Err(Error::Shape("inconsistent Tile output layout".into()));
            }
            write!(ir, "%src{i}: !cuda_tile.tile<ptr<f32>>, ").unwrap();
        }
        for (i, view) in views.iter().enumerate() {
            for axis in view.index_axes() {
                write!(ir, "%src{i}_index{axis}: !cuda_tile.tile<ptr<i64>>, ").unwrap();
            }
        }
        let types = super::tile_types(out.block, out.shape, views.len(), nodes, result)?;
        let key = if expr.needs_key() {
            ", %rng_key: !cuda_tile.tile<i64>"
        } else {
            ""
        };
        let bound = if expr.needs_limit() {
            ", %bound: !cuda_tile.tile<i64>"
        } else {
            ""
        };
        write!(ir, "%dst: !cuda_tile.tile<ptr<f32>>{key}{bound}").unwrap();
        // Static tensor_view dimensions must be positive. Empty launches
        // still validate the complete program and export a no-access entry.
        if out.shape.contains(&0) {
            ir.push_str(") {\n    return\n  }\n}\n");
            return Ok(ir);
        }
        ir.push_str(") {\n    %bx, %by, %z = get_tile_block_id : tile<i32>\n    %x = exti %bx signed : tile<i32> -> tile<i64>\n    %y = exti %by signed : tile<i32> -> tile<i64>\n    %t0 = make_token : token\n");
        // Fresh output storage, no overlapping stores. Tokens order accesses
        // inside this block. Cross-block independence follows from bounds().
        let mut token = 0;
        for (i, v) in views.iter().enumerate() {
            if v.input_shape().contains(&0) {
                // Empty concatenation segments and empty indexed inputs
                // own no addresses and contribute zero.
                writeln!(ir, "    %v{i} = constant <f32: 0.0> : {ty}").unwrap();
                continue;
            }
            if let TileMapping::ScatterSum(_, _, axis) = v.input {
                v.scatter_sum(&mut ir, i, axis, token);
                token += 2;
                continue;
            }
            for axis in v.index_axes() {
                let p = format!("src{i}_index{axis}");
                let (length, width) = (v.shape[axis], v.block[axis]);
                let coord = ["x", "y"][axis];
                let expanded = if axis == 0 {
                    format!("{h}x1")
                } else {
                    format!("1x{w}")
                };
                let view = format!("tensor_view<{length}x1xi64, strides=[1,1]>");
                let part = format!("partition_view<tile=({width}x1), padding_value=zero, {view}>");
                let next = token + 1;
                writeln!(ir,
                    "    %{p}_zero = constant <i64: 0> : tile<i64>
    %{p}_view = make_tensor_view %{p}, shape = [{length}, 1], strides = [1, 1] : {view}
    %{p}_part = make_partition_view %{p}_view : {part}
    %{p}_raw, %t{next} = load_view_tko weak %{p}_part[%{coord}, %{p}_zero] token=%t{token} : {part}, tile<i64> -> tile<{width}x1xi64>, token
    %{p}_lanes = reshape %{p}_raw : tile<{width}x1xi64> -> tile<{expanded}xi64>
    %{p}_values = broadcast %{p}_lanes : tile<{expanded}xi64> -> tile<{h}x{w}xi64>").unwrap();
                token = next;
            }
            let previous = token;
            token += 1;
            if let TileMapping::Scale(axis) = v.input {
                let p = format!("src{i}");
                let mut dims = [h, w];
                dims[axis] = 1;
                let part = partition(&mut ir, &p, v.input_shape(), dims, v.input_stride, 0, true);
                let sub = format!("tile<{}x{}xf32>", dims[0], dims[1]);
                writeln!(ir,"    %scale{i}, %t{token} = load_view_tko weak %{p}_part[%x, %y] token=%t{previous} : {part}, tile<i64> -> {sub}, token
    %v{i} = broadcast %scale{i} : {sub} -> {ty}").unwrap();
                continue;
            }
            if let TileMapping::Vector(axis) = v.input {
                let p = format!("src{i}");
                let zero = format!("{p}_zero");
                writeln!(ir, "    %{zero} = constant <i64: 0> : tile<i64>").unwrap();
                let ([a, b], [x, y]) = if axis == 0 {
                    ([h, 1], ["x", zero.as_str()])
                } else {
                    ([1, w], [zero.as_str(), "y"])
                };
                let part = partition(
                    &mut ir,
                    &p,
                    v.input_shape(),
                    [a, b],
                    v.input_stride,
                    0,
                    true,
                );
                let sub = format!("tile<{a}x{b}xf32>");
                writeln!(ir,"    %vec{i}, %t{} = load_view_tko weak %{p}_part[%{x}, %{y}] token=%t{previous} : {part}, tile<i64> -> {sub}, token
    %v{i} = broadcast %vec{i} : {sub} -> {ty}",token).unwrap();
                continue;
            }
            if expr.index(i).is_some()
                || matches!(v.input, TileMapping::Segment(..) | TileMapping::Take(..))
            {
                let indices = expr.index(i).unwrap_or([&[], &[]]);
                let mut start = [0, 0];
                let mut shape = v.shape;
                if let TileMapping::Segment(axis, s, _) = v.input {
                    shape = v.input_shape();
                    start[axis] = s;
                }
                let p = format!("src{i}");
                TileView {
                    pointer: &p,
                    dtype: "f32",
                    axes: ["bx", "by"],
                    shape,
                    block: v.block,
                    stride: v.input_stride,
                    offset: v.input_offset,
                }
                .indexed_address(&mut ir, &p, indices, start, Some(v));
                writeln!(ir,"    %{p}_pad = constant <f32: 0.0> : {ty}
    %v{i}, %t{} = load_ptr_tko weak %{p}_addr, %{p}_mask, %{p}_pad token=%t{previous} : tile<{h}x{w}xptr<f32>>, tile<{h}x{w}xi1>, {ty} -> {ty}, token",token).unwrap();
                continue;
            }
            let ([a, b], [x, y]) = if v.input == TileMapping::Transposed {
                ([w, h], ["y", "x"])
            } else {
                ([h, w], ["x", "y"])
            };
            let part = partition(
                &mut ir,
                &format!("src{i}"),
                v.input_shape(),
                [a, b],
                v.input_stride,
                v.input_offset,
                true,
            );
            let name = if v.input == TileMapping::Transposed {
                "raw"
            } else {
                "v"
            };
            writeln!(ir,"    %{name}{i}, %t{} = load_view_tko weak %src{i}_part[%{x}, %{y}] token=%t{previous} : {part}, tile<i64> -> tile<{a}x{b}xf32>, token",token).unwrap();
            if v.input == TileMapping::Transposed {
                writeln!(
                    ir,
                    "    %v{i} = permute %raw{i} [1, 0] : tile<{a}x{b}xf32> -> {ty}"
                )
                .unwrap();
            }
        }
        super::tile_expr::emit(&mut ir, &types, nodes, Some(out.shape))?;
        if let Some(indices) = expr.index(views.len()) {
            TileView {
                pointer: "dst",
                dtype: "f32",
                axes: ["bx", "by"],
                shape: out.shape,
                block: out.block,
                stride: out.output_stride,
                offset: out.output_offset,
            }
            .indexed_address(&mut ir, "dst", indices, [0, 0], None);
            writeln!(ir,"    %done = store_ptr_tko weak %dst_addr, %v{result}, %dst_mask token=%t{} : tile<{h}x{w}xptr<f32>>, {ty}, tile<{h}x{w}xi1> -> token\n    return\n  }}\n}}",token).unwrap();
            return Ok(ir);
        }
        let partition = partition(
            &mut ir,
            "dst",
            out.shape,
            out.block,
            out.output_stride,
            out.output_offset,
            false,
        );
        writeln!(ir,"    %done = store_view_tko weak %v{result}, %dst_part[%x, %y] token=%t{} : {ty}, {partition}, tile<i64> -> token\n    return\n  }}\n}}",token).unwrap();
        Ok(ir)
    }
}

impl TileMatrix {
    // One writer per output. Walk the source axis in increasing order and
    // carry an f32 accumulator and memory token, even across unmatched ids.
    // The destination index is a comparison operand, never an address.
    fn scatter_sum(&self, ir: &mut String, i: usize, axis: usize, token: usize) {
        let [h, w] = self.block;
        let n = self.index_length(axis);
        let p = format!("src{i}");
        let idx = format!("{p}_index{axis}");
        let iv = format!("tensor_view<{n}x1xi64, strides=[1,1]>");
        let ip = format!("partition_view<tile=(1x1), padding_value=zero, {iv}>");
        let (part, at, expanded) = if axis == 0 {
            ([1, w], format!("%{p}g64, %y"), format!("{h}x1"))
        } else {
            ([h, 1], format!("%x, %{p}g64"), format!("1x{w}"))
        };
        let view = partition(
            ir,
            &p,
            self.input_shape(),
            part,
            self.input_stride,
            self.input_offset,
            true,
        );
        let ty = format!("tile<{h}x{w}xf32>");
        let int = format!("tile<{h}x{w}xi64>");
        let mask = format!("tile<{h}x{w}xi1>");
        let sub = format!("tile<{}x{}xf32>", part[0], part[1]);
        let width = self.block[axis];
        super::tile_expr::coordinate(ir, &p, ["x", "y"][axis], width);
        let next = token + 2;
        writeln!(ir,
            "    %{p}axis = reshape %{p}idx : tile<{width}xi64> -> tile<{expanded}xi64>
    %{p}dest = broadcast %{p}axis : tile<{expanded}xi64> -> {int}
    %{idx}_view = make_tensor_view %{idx}, shape = [{n}, 1], strides = [1, 1] : {iv}
    %{idx}_part = make_partition_view %{idx}_view : {ip}
    %{p}zero64 = constant <i64: 0> : tile<i64>
    %{p}zero = constant <i32: 0> : tile<i32>
    %{p}limit = constant <i32: {n}> : tile<i32>
    %{p}step = constant <i32: 1> : tile<i32>
    %{p}initial = constant <f32: 0.0> : {ty}
    %v{i}, %t{next} = for %{p}g in (%{p}zero to %{p}limit, step %{p}step) : tile<i32> iter_values(%{p}acc = %{p}initial, %{p}before = %t{token}) -> ({ty}, token) {{
      %{p}g64 = exti %{p}g signed : tile<i32> -> tile<i64>
      %{p}id, %{p}mid = load_view_tko weak %{idx}_part[%{p}g64, %{p}zero64] token=%{p}before : {ip}, tile<i64> -> tile<1x1xi64>, token
      %{p}ids = broadcast %{p}id : tile<1x1xi64> -> {int}
      %{p}hit = cmpi equal %{p}ids, %{p}dest, signed : {int} -> {mask}
      %{p}slice, %{p}after = load_view_tko weak %{p}_part[{at}] token=%{p}mid : {view}, tile<i64> -> {sub}, token
      %{p}values = broadcast %{p}slice : {sub} -> {ty}
      %{p}sum = addf %{p}acc, %{p}values rounding<nearest_even> : {ty}
      %{p}next = select %{p}hit, %{p}sum, %{p}acc : {mask}, {ty}
      continue %{p}next, %{p}after : {ty}, token
    }}").unwrap();
    }
}

// Use the logical extent, never the pitched allocation, as the view bound.
// No inbounds promise is made on either axis. Partial stores skip the tail.
fn partition(
    ir: &mut String,
    p: &str,
    [m, n]: [usize; 2],
    [h, w]: [usize; 2],
    stride: usize,
    offset: usize,
    read: bool,
) -> String {
    let base = if offset == 0 {
        p.to_owned()
    } else {
        writeln!(
            ir,
            "    %{p}_start = constant <i64: {offset}> : tile<i64>
    %{p}_base = offset %{p}, %{p}_start : tile<ptr<f32>>, tile<i64> -> tile<ptr<f32>>"
        )
        .unwrap();
        format!("{p}_base")
    };
    let view = format!("tensor_view<{m}x{n}xf32, strides=[{stride},1]>");
    let padding = if read { "padding_value=zero, " } else { "" };
    let part = format!("partition_view<tile=({h}x{w}), {padding}{view}>");
    writeln!(ir, "    %{p}_view = make_tensor_view %{base}, shape = [{m}, {n}], strides = [{stride}, 1] : {view}
    %{p}_part = make_partition_view %{p}_view : {part}").unwrap();
    part
}
