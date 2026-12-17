//! A single image for aligned row-major matrices. Rows and columns
//! are kernel arguments. Form the offset only after masking both axes.
use super::tile_scan::Transfer;
use super::{Error, TileExpr, TileMath, TileType, tile_expr, tile_types};
use std::fmt::Write;

impl TileExpr<'_> {
    pub fn dense_types(self, reads: usize, block: [usize; 2]) -> Result<Vec<TileType>, Error> {
        use TileMath::*;
        if reads == 0 || !self.indices.is_empty() {
            return Err(Error::Shape(
                "dynamic Tile requires aligned matrix reads".into(),
            ));
        }
        // Remapping lanes requires evidence of complete logical axes.
        // Leave those operations to the static shape checker.
        for n in self.nodes {
            if matches!(
                n.op,
                Extract(..) | Reshape(..) | Transpose | Cat(_) | Prefix(..)
            ) {
                return Err(Error::Shape(
                    "this Tile operation requires a constant out_shape".into(),
                ));
            }
        }
        let types = tile_types(block, block, reads, self.nodes, self.result)?;
        for (i, node) in self.nodes.iter().enumerate() {
            if matches!(node.op, Scan(..)) && types[reads + i].shape != block {
                return Err(Error::Shape(
                    "dynamic Tile scan requires a full block operand".into(),
                ));
            }
        }
        Ok(types)
    }

    pub fn dense_mlir(self, reads: usize, block: [usize; 2]) -> Result<String, Error> {
        self.dense_kernel(reads, block, None)
    }

    pub(super) fn dense_kernel(
        self,
        reads: usize,
        block: [usize; 2],
        transfer: Option<Transfer>,
    ) -> Result<String, Error> {
        let types = self.dense_types(reads, block)?;
        let [h, w] = block;
        let int = format!("tile<{h}x{w}xi64>");
        let mask = format!("tile<{h}x{w}xi1>");
        let ty = format!("tile<{h}x{w}xf32>");
        let ptr = format!("tile<{h}x{w}xptr<f32>>");
        let mut ir = String::from("cuda_tile.module @kernels {\n  entry @airr_tile(");
        for i in 0..reads {
            write!(ir, "%src{i}: !cuda_tile.tile<ptr<f32>>, ").unwrap();
        }
        ir.push_str("%dst: !cuda_tile.tile<ptr<f32>>");
        if self.needs_key() {
            ir.push_str(", %rng_key: !cuda_tile.tile<i64>");
        }
        if self.needs_limit() {
            ir.push_str(", %bound: !cuda_tile.tile<i64>");
        }
        ir.push_str(", %rows: !cuda_tile.tile<i64>, %cols: !cuda_tile.tile<i64>");
        if transfer.is_some() {
            ir.push_str(", %neighbor: !cuda_tile.tile<i64>");
        }
        ir.push_str(
            ") {
    %bx, %by, %z = get_tile_block_id : tile<i32>
    %x = exti %bx signed : tile<i32> -> tile<i64>
    %y = exti %by signed : tile<i32> -> tile<i64>
    %t0 = make_token : token\n",
        );
        dense_offset(&mut ir, "", ["x", "y"], ["rows", "cols"], block);
        writeln!(ir, "    %pad = constant <f32: 0.0> : {ty}").unwrap();
        let address = |ir: &mut String, p: &str, offset: &str| {
            writeln!(
                ir,
                "    %{p}1x1 = reshape %{p} : tile<ptr<f32>> -> tile<1x1xptr<f32>>
    %{p}ptr = broadcast %{p}1x1 : tile<1x1xptr<f32>> -> {ptr}
    %{p}addr = offset %{p}ptr, %{offset} : {ptr}, {int} -> {ptr}"
            )
            .unwrap();
        };
        for i in 0..reads {
            let (index, live) = if let Some(t) = transfer.filter(|_| i + 1 == reads) {
                t.address(&mut ir, &int, &mask);
                ("adjoffset", "linked")
            } else {
                ("offset", "active")
            };
            address(&mut ir, &format!("src{i}"), index);
            writeln!(ir,"    %v{i}, %t{} = load_ptr_tko weak %src{i}addr, %{live}, %pad token=%t{i} : {ptr}, {mask}, {ty} -> {ty}, token",i+1).unwrap();
        }
        tile_expr::emit(&mut ir, &types, self.nodes, None)?;
        let mut result = format!("v{}", self.result);
        if matches!(transfer, Some(Transfer::Distribute(_))) {
            // Keep the original value bitwise when there is no predecessor.
            writeln!(
                ir,
                "    %merged = select %linked, %{result}, %v0 : {mask}, {ty}"
            )
            .unwrap();
            result = "merged".into();
        }
        address(&mut ir, "dst", "offset");
        writeln!(ir,"    %done = store_ptr_tko weak %dstaddr, %{result}, %active token=%t{reads} : {ptr}, {ty}, {mask} -> token\n    return\n  }}\n}}").unwrap();
        Ok(ir)
    }
}

// Share the two-axis mask and guarded row-major offset with grouped GEMM.
// Inactive lanes use offset zero even when the last row is only partly live.
pub(super) fn dense_offset(
    ir: &mut String,
    prefix: &str,
    [x, y]: [&str; 2],
    [rows, cols]: [&str; 2],
    [h, w]: [usize; 2],
) {
    let int = format!("tile<{h}x{w}xi64>");
    let mask = format!("tile<{h}x{w}xi1>");
    for (p, dim, b, n, expanded) in [
        ("r", rows, x, h, format!("{h}x1")),
        ("c", cols, y, w, format!("1x{w}")),
    ] {
        let p = format!("{prefix}{p}");
        tile_expr::coordinate(ir, &p, b, n);
        writeln!(
            ir,
            "    %{p}axis = reshape %{p}idx : tile<{n}xi64> -> tile<{expanded}xi64>
    %{p}coord = broadcast %{p}axis : tile<{expanded}xi64> -> {int}
    %{p}scalar = reshape %{dim} : tile<i64> -> tile<1x1xi64>
    %{p}len = broadcast %{p}scalar : tile<1x1xi64> -> {int}
    %{p}ok = cmpi less_than %{p}coord, %{p}len, signed : {int} -> {mask}"
        )
        .unwrap();
    }
    writeln!(
        ir,
        "    %{prefix}active = andi %{prefix}rok, %{prefix}cok : {mask}
    %{prefix}zero = constant <i64: 0> : {int}
    %{prefix}row = select %{prefix}active, %{prefix}rcoord, %{prefix}zero : {mask}, {int}
    %{prefix}col = select %{prefix}active, %{prefix}ccoord, %{prefix}zero : {mask}, {int}
    %{prefix}base = muli %{prefix}row, %{prefix}clen : {int}
    %{prefix}offset = addi %{prefix}base, %{prefix}col : {int}"
    )
    .unwrap();
}
