//! Vector operations for routing. Counts and float conversions stay in
//! the exact f32 range. The inverse index operates entirely on i64.
use super::{Error, tile_expr};

#[derive(Clone, Copy, Debug)]
pub enum TileVector {
    Histogram { bins: i64, width: usize },
    Indices { width: usize },
    LastIndex { bins: i64, width: usize },
}

impl TileVector {
    pub fn width(self) -> usize {
        match self {
            Self::Histogram { width, .. }
            | Self::LastIndex { width, .. }
            | Self::Indices { width } => width,
        }
    }

    pub fn types(self) -> (&'static str, &'static str) {
        match self {
            Self::Histogram { .. } => ("i64", "f32"),
            Self::LastIndex { .. } => ("i64", "i64"),
            Self::Indices { .. } => ("f32", "i64"),
        }
    }

    pub fn max_records(self) -> i64 {
        match self {
            Self::LastIndex { .. } => i32::MAX as i64,
            _ => 1 << 24,
        }
    }

    pub fn grid(self, shape: &[i64]) -> Result<[u32; 3], Error> {
        tile_expr::check_block([1, self.width()])?;
        if matches!(self, Self::Histogram { bins, .. } | Self::LastIndex { bins, .. } if bins < 0) {
            return Err(Error::Shape(
                "Tile vector bin count must be nonnegative".into(),
            ));
        }
        if matches!(self, Self::Histogram { bins, .. } if bins > i64::MAX / 4) {
            return Err(Error::Overflow("Tile histogram bytes"));
        }
        if matches!(self, Self::LastIndex { bins, .. } if bins > i64::MAX / 8) {
            return Err(Error::Overflow("Tile last_index bytes"));
        }
        let &[n] = shape else {
            return Err(Error::Shape(
                match self {
                    Self::Histogram { .. } => "tile.histogram requires an i64 vector",
                    Self::LastIndex { .. } => "tile.last_index requires an i64 vector",
                    Self::Indices { .. } => "tile.indices requires an f32 vector",
                }
                .into(),
            ));
        };
        if !(0..=self.max_records()).contains(&n) {
            if matches!(self, Self::LastIndex { .. }) {
                return Err(Error::Shape(
                    "tile.last_index supports at most 2^31-1 records".into(),
                ));
            }
            return Err(Error::Shape(
                "Tile vector supports at most 2^24 records".into(),
            ));
        }
        let blocks = if matches!(
            self,
            Self::Histogram { bins: 0, .. } | Self::LastIndex { bins: 0, .. }
        ) {
            0
        } else {
            (n as usize).div_ceil(self.width())
        };
        Ok([blocks as u32, 1, 1])
    }

    pub fn mlir(self) -> Result<String, Error> {
        self.grid(&[0])?;
        let w = self.width();
        let (input, output) = self.types();
        let bound = if matches!(self, Self::Indices { .. }) {
            ""
        } else {
            ", %bound: !cuda_tile.tile<i64>"
        };
        let mut ir = format!("cuda_tile.module @kernels {{
  entry @airr_tile(%ids: !cuda_tile.tile<ptr<{input}>>, %out: !cuda_tile.tile<ptr<{output}>>, %n: !cuda_tile.tile<i64>{bound}) {{
    %bx, %by, %bz = get_tile_block_id : tile<i32>
    %x = exti %bx signed : tile<i32> -> tile<i64>
    %t0 = make_token : token\n");
        tile_expr::coordinate(&mut ir, "i", "x", w);
        let int = format!("tile<{w}xi64>");
        let mask = format!("tile<{w}xi1>");
        let f = format!("tile<{w}xf32>");
        let src = format!("tile<{w}xptr<{input}>>");
        let dst = format!("tile<{w}xptr<{output}>>");
        // Never form an out-of-range pointer, even for masked-off lanes.
        ir.push_str(&format!(
            "    %n1 = reshape %n : tile<i64> -> tile<1xi64>
    %len = broadcast %n1 : tile<1xi64> -> {int}
    %live = cmpi less_than %iidx, %len, signed : {int} -> {mask}
    %zero = constant <i64: 0> : {int}
    %idx = select %live, %iidx, %zero : {mask}, {int}
    %src1 = reshape %ids : tile<ptr<{input}>> -> tile<1xptr<{input}>>
    %src = broadcast %src1 : tile<1xptr<{input}>> -> {src}
    %addr = offset %src, %idx : {src}, {int} -> {src}
    %dst1 = reshape %out : tile<ptr<{output}>> -> tile<1xptr<{output}>>
    %dst = broadcast %dst1 : tile<1xptr<{output}>> -> {dst}\n"
        ));
        match self {
            // Unsigned comparison rejects negative ids including i64::MIN.
            Self::Histogram { .. } | Self::LastIndex { .. } => {
                ir.push_str(&format!(
                "    %id, %t1 = load_ptr_tko weak %addr, %live, %zero token=%t0 : {src}, {mask}, {int} -> {int}, token
    %bound1 = reshape %bound : tile<i64> -> tile<1xi64>
    %bins = broadcast %bound1 : tile<1xi64> -> {int}
    %valid = cmpi less_than %id, %bins, unsigned : {int} -> {mask}
    %update = andi %live, %valid : {mask}
    %safe = select %update, %id, %zero : {mask}, {int}
    %counter = offset %dst, %safe : {dst}, {int} -> {dst}\n"));
                if matches!(self, Self::LastIndex { .. }) {
                    ir.push_str(&format!("    %old, %done = atomic_rmw_tko relaxed device %counter, max, %iidx, %update token=%t1 : {dst}, {int}, {mask} -> {int}, token\n"));
                } else {
                    ir.push_str(&format!("    %one = constant <f32: 1.0> : {f}
    %old, %done = atomic_rmw_tko relaxed device %counter, addf, %one, %update token=%t1 : {dst}, {f}, {mask} -> {f}, token\n"
            ));
                }
            }
            // Mask invalid values before converting to an integer.
            Self::Indices { .. } => ir.push_str(&format!(
                "    %pad = constant <f32: 0.0> : {f}
    %xid, %t1 = load_ptr_tko weak %addr, %live, %pad token=%t0 : {src}, {mask}, {f} -> {f}, token
    %limit = constant <f32: 16777216.0> : {f}
    %bad = constant <f32: -1.0> : {f}
    %floor = floor %xid : {f}
    %whole = cmpf equal ordered %xid, %floor : {f} -> {mask}
    %low = cmpf greater_than_or_equal ordered %xid, %pad : {f} -> {mask}
    %high = cmpf less_than ordered %xid, %limit : {f} -> {mask}
    %range = andi %low, %high : {mask}
    %valid = andi %whole, %range : {mask}
    %safe = select %valid, %xid, %bad : {mask}, {f}
    %value = ftoi %safe signed : {f} -> {int}
    %target = offset %dst, %idx : {dst}, {int} -> {dst}
    %done = store_ptr_tko weak %target, %value, %live token=%t1 : {dst}, {int}, {mask} -> token\n"
            )),
        }
        ir.push_str("    return\n  }\n}\n");
        Ok(ir)
    }
}
