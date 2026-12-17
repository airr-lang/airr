//! Warp collectives use the statically verified participants. A partial
//! physical warp and a logical input tail have independent bounds.
use super::{TensorOp, Write};
use airr_host_std::tensor::SimtOverflow;

pub(super) struct Emitter<'a> {
    pub text: &'a mut String,
    pub globals: &'a mut String,
    pub id: usize,
    pub item: &'static str,
    pub width: usize,
}

pub(super) fn participants(text: &mut String, id: usize, width: usize, mask: u32) {
    let v = format!("%v{id}");
    let size = width % 32;
    let full = if mask == 0 { -1 } else { mask as i32 };
    writeln!(
        text,
        "    {v}_zero = llvm.mlir.constant(0 : i32) : i32
    {v}_lane32 = nvvm.read.ptx.sreg.laneid : i32"
    )
    .unwrap();
    if size == 0 {
        writeln!(
            text,
            "    {v}_mask = llvm.mlir.constant({full} : i32) : i32
    {v}_last = llvm.mlir.constant(31 : i32) : i32"
        )
        .unwrap();
    } else {
        let tail = full & ((1u32 << size) - 1) as i32;
        let base = width - size;
        let last = size - 1;
        writeln!(
            text,
            "    {v}_tid = llvm.trunc %thread : i64 to i32
    {v}_base = llvm.mlir.constant({base} : i32) : i32
    {v}_tail = llvm.icmp \"uge\" {v}_tid, {v}_base : i32
    {v}_mfull = llvm.mlir.constant({full} : i32) : i32
    {v}_mtail = llvm.mlir.constant({tail} : i32) : i32
    {v}_mask = llvm.select {v}_tail, {v}_mtail, {v}_mfull : i1, i32
    {v}_lfull = llvm.mlir.constant(31 : i32) : i32
    {v}_ltail = llvm.mlir.constant({last} : i32) : i32
    {v}_last = llvm.select {v}_tail, {v}_ltail, {v}_lfull : i1, i32"
        )
        .unwrap();
    }
}

enum Publisher {
    WarpFirst,
    WarpLast,
    Thread(u32),
}

impl Emitter<'_> {
    // Shuffles exchange one 32-bit register. A sum of at most 1024 i64
    // values fits in 74 signed bits, so three registers suffice for i128.
    fn shuffle(&mut self, out: &str, value: &str, mode: &str, delta: u32, ty: &str) {
        let text = &mut self.text;
        let id = self.id;
        let clamp = if mode == "up" { "zero" } else { "last" };
        writeln!(
            text,
            "    {out}_d = llvm.mlir.constant({delta} : i32) : i32"
        )
        .unwrap();
        let shfl =
            |v: &str| format!("nvvm.shfl.sync {mode} %v{id}_mask, {v}, {out}_d, %v{id}_{clamp}");
        if ty == "f32" {
            writeln!(text, "    {out} = {} : f32 -> f32", shfl(value)).unwrap();
            return;
        }
        let words = if ty == "i128" { 3 } else { 2 };
        let mut acc = String::new();
        for word in 0..words {
            let r = format!("{out}_w{word}");
            let shift = word * 32;
            let high = word + 1 == words;
            let extend = if high { "sext" } else { "zext" };
            let src = if word == 0 {
                value.to_owned()
            } else {
                writeln!(
                    text,
                    "    {r}_bits = llvm.mlir.constant({shift} : {ty}) : {ty}
    {r}_src = llvm.lshr {value}, {r}_bits : {ty}"
                )
                .unwrap();
                format!("{r}_src")
            };
            writeln!(
                text,
                "    {r} = llvm.trunc {src} : {ty} to i32
    {r}_rx = {} : i32 -> i32
    {r}_wide = llvm.{extend} {r}_rx : i32 to {ty}",
                shfl(&r)
            )
            .unwrap();
            if word == 0 {
                acc = format!("{r}_wide");
            } else {
                let next = if high {
                    out.to_owned()
                } else {
                    format!("{r}_acc")
                };
                writeln!(
                    text,
                    "    {r}_part = llvm.shl {r}_wide, {r}_bits : {ty}
    {next} = llvm.or {acc}, {r}_part : {ty}"
                )
                .unwrap();
                acc = next;
            }
        }
    }

    fn shift_prefix(&mut self, value: &str, ty: &str, next: &str) {
        let v = format!("%v{}", self.id);
        self.shuffle(&format!("{v}_prev"), value, "up", 1, ty);
        let zero = if ty == "f32" { "0.0" } else { "0" };
        writeln!(
            self.text,
            "    {v}_first = llvm.icmp \"eq\" {v}_lane32, {v}_zero : i32
    {v}_identity = llvm.mlir.constant({zero} : {ty}) : {ty}
    {next} = llvm.select {v}_first, {v}_identity, {v}_prev : i1, {ty}"
        )
        .unwrap();
    }

    fn accumulator(&mut self, value: &mut String, checked: bool) -> &'static str {
        if !checked || self.item != "i64" {
            return self.item;
        }
        let init = format!("%v{}_init", self.id);
        writeln!(self.text, "    {init} = llvm.sext {value} : i64 to i128").unwrap();
        *value = init;
        "i128"
    }

    fn prefix(&mut self, mut value: String, exclusive: bool, checked: bool, block: bool) {
        let v = format!("%v{}", self.id);
        let cross_warp = block && self.width > 32;
        if exclusive && !block {
            self.shift_prefix(&value, self.item, &format!("{v}_shifted"));
            value = format!("{v}_shifted");
        }
        let ty = self.accumulator(&mut value, checked);
        let wide = ty == "i128";
        let add = if ty == "f32" { "fadd" } else { "add" };
        for d in [1, 2, 4, 8, 16] {
            let peer = format!("{v}_peer{d}");
            self.shuffle(&peer, &value, "up", d, ty);
            let next = if !wide && !(cross_warp || block && exclusive) && d == 16 {
                v.clone()
            } else {
                format!("{v}_step{d}")
            };
            writeln!(
                self.text,
                "    {peer}_valid = llvm.icmp \"uge\" {v}_lane32, {peer}_d : i32
    {peer}_sum = llvm.{add} {peer}, {value} : {ty}
    {next} = llvm.select {peer}_valid, {peer}_sum, {value} : i1, {ty}"
            )
            .unwrap();
            value = next;
        }
        // Publish inclusive totals even for an exclusive scan. Shifting the
        // input first would discard the last term of each preceding warp.
        if cross_warp {
            self.publish(&value, ty, Publisher::WarpLast);
        }
        if block && exclusive {
            let next = if !wide && !cross_warp {
                v.clone()
            } else {
                format!("{v}_local")
            };
            self.shift_prefix(&value, ty, &next);
            value = next;
        }
        if cross_warp {
            let carry = self.combine(ty, true);
            writeln!(
                self.text,
                "    {v}_combined = llvm.{add} {carry}, {value} : {ty}
    {v}_initial = llvm.icmp \"eq\" {v}_warp, {v}_z : i64"
            )
            .unwrap();
            let mut sum = format!("{v}_combined");
            if exclusive {
                // In particular preserve the sign of a floating-point zero.
                writeln!(
                    self.text,
                    "    {v}_before = llvm.select {v}_first, {carry}, {sum} : i1, {ty}"
                )
                .unwrap();
                sum = format!("{v}_before");
            }
            let next = if wide {
                format!("{v}_total")
            } else {
                v.clone()
            };
            writeln!(
                self.text,
                "    {next} = llvm.select {v}_initial, {value}, {sum} : i1, {ty}"
            )
            .unwrap();
            value = next;
        }
        if wide {
            let flag = if block {
                SimtOverflow::BlockPrefix
            } else {
                SimtOverflow::WarpPrefix
            };
            self.checked_result(&value, flag);
        }
    }

    // Narrow only a final result. A warp subtotal inside a block operation
    // may exceed i64 and cancel against another warp's contribution.
    fn checked_result(&mut self, value: &str, flag: SimtOverflow) {
        let id = self.id;
        let v = format!("%v{id}");
        let bit = flag as i64;
        writeln!(
            self.text,
            "    {v} = llvm.trunc {value} : i128 to i64
    {v}_back = llvm.sext {v} : i64 to i128
    {v}_bad = llvm.icmp \"ne\" {value}, {v}_back : i128
    llvm.cond_br {v}_bad, ^overflow{id}, ^resume{id}
  ^overflow{id}:
    {v}_bit = llvm.mlir.constant({bit} : i64) : i64
    {v}_flag = llvm.atomicrmw _or %overflow, {v}_bit monotonic : !llvm.ptr<1>, i64
    llvm.br ^resume{id}
  ^resume{id}:"
        )
        .unwrap();
    }

    pub(super) fn emit(&mut self, op: &TensorOp, value: String, checked: bool) {
        let id = self.id;
        let dest = format!("%v{id}");
        let item = self.item;
        let mask = match op {
            TensorOp::ShuffleDown(_, mask)
            | TensorOp::ShuffleUp(_, mask)
            | TensorOp::WarpBroadcast(_, mask)
            | TensorOp::ShuffleXor(_, mask) => *mask,
            _ => 0,
        };
        participants(self.text, id, self.width, mask);
        match op {
            TensorOp::ShuffleDown(delta, _) => self.shuffle(&dest, &value, "down", *delta, item),
            TensorOp::ShuffleUp(delta, _) => self.shuffle(&dest, &value, "up", *delta, item),
            TensorOp::WarpBroadcast(src, _) => self.shuffle(&dest, &value, "idx", *src, item),
            TensorOp::ShuffleXor(delta, _) => self.shuffle(&dest, &value, "bfly", *delta, item),
            TensorOp::WarpPrefix(exclusive) => self.prefix(value, *exclusive, checked, false),
            TensorOp::BlockPrefix(exclusive) => self.prefix(value, *exclusive, checked, true),
            TensorOp::BlockBroadcast(src) => {
                if self.width <= 32 {
                    return self.shuffle(&dest, &value, "idx", *src, item);
                }
                self.publish(&value, item, Publisher::Thread(*src));
                writeln!(
                    self.text,
                    "    {dest} = llvm.load {dest}_buf : !llvm.ptr<3> -> {item}"
                )
                .unwrap();
            }
            TensorOp::WarpSum | TensorOp::BlockSum => {
                self.sum(value, checked, *op == TensorOp::BlockSum)
            }
            _ => unreachable!("checked SIMT collective"),
        }
    }

    fn sum(&mut self, mut value: String, checked: bool, block: bool) {
        let dest = format!("%v{}", self.id);
        let item = self.accumulator(&mut value, checked);
        let wide = item == "i128";
        let add = if item == "f32" { "fadd" } else { "add" };
        let cross_warp = block && self.width > 32;
        let partial = !self.width.is_multiple_of(32);
        for delta in [1, 2, 4, 8, 16] {
            let peer = format!("{dest}_peer{delta}");
            let next = if delta == 16 && !cross_warp && !partial && !wide {
                dest.clone()
            } else {
                format!("{dest}_sum{delta}")
            };
            if partial {
                // Reduce to lane 0. No lane references a nonexistent peer.
                self.shuffle(&peer, &value, "down", delta, item);
                writeln!(
                    self.text,
                    "    {peer}_src = llvm.add {dest}_lane32, {peer}_d : i32
    {peer}_valid = llvm.icmp \"ule\" {peer}_src, {dest}_last : i32
    {peer}_sum = llvm.{add} {value}, {peer} : {item}
    {next} = llvm.select {peer}_valid, {peer}_sum, {value} : i1, {item}"
                )
                .unwrap();
            } else {
                self.shuffle(&peer, &value, "bfly", delta, item);
                writeln!(
                    self.text,
                    "    {next} = llvm.{add} {value}, {peer} : {item}"
                )
                .unwrap();
            }
            value = next;
        }
        if cross_warp {
            self.publish(&value, item, Publisher::WarpFirst);
            value = self.combine(item, false);
        } else if partial {
            let total = if wide { format!("{dest}_total") } else { dest };
            self.shuffle(&total, &value, "idx", 0, item);
            value = total;
        }
        if wide {
            let flag = if block {
                SimtOverflow::BlockSum
            } else {
                SimtOverflow::WarpSum
            };
            self.checked_result(&value, flag);
        }
    }

    // Every call owns its scratch. All threads join the same barrier even
    // when the producer is in a short last warp.
    fn publish(&mut self, value: &str, ty: &str, publisher: Publisher) {
        let id = self.id;
        let v = format!("%v{id}");
        let slots = match publisher {
            Publisher::Thread(_) => 1,
            _ => self.width.div_ceil(32),
        };
        let align = if ty == "i128" { 16 } else { 8 };
        let array = format!("!llvm.array<{slots} x {ty}>");
        writeln!(self.globals, "  llvm.mlir.global internal @group{id}() {{addr_space = 3 : i32, alignment = {align} : i64}} : {array} {{
    %init = llvm.mlir.undef : {array}
    llvm.return %init : {array}
  }}").unwrap();
        let text = &mut self.text;
        writeln!(
            text,
            "    {v}_buf = llvm.mlir.addressof @group{id} : !llvm.ptr<3>"
        )
        .unwrap();
        let dest = match publisher {
            Publisher::Thread(src) => {
                writeln!(
                    text,
                    "    {v}_src = llvm.mlir.constant({src} : i64) : i64
    {v}_publish = llvm.icmp \"eq\" %thread, {v}_src : i64"
                )
                .unwrap();
                format!("{v}_buf")
            }
            Publisher::WarpFirst | Publisher::WarpLast => {
                let lane = if matches!(publisher, Publisher::WarpLast) {
                    "last"
                } else {
                    "zero"
                };
                writeln!(
                    text,
                    "    {v}_w = llvm.mlir.constant(32 : i64) : i64
    {v}_z = llvm.mlir.constant(0 : i64) : i64
    {v}_warp = llvm.udiv %thread, {v}_w : i64
    {v}_p = llvm.getelementptr {v}_buf[{v}_warp] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, {ty}
    {v}_publish = llvm.icmp \"eq\" {v}_lane32, {v}_{lane} : i32"
                )
                .unwrap();
                format!("{v}_p")
            }
        };
        writeln!(
            text,
            "    llvm.cond_br {v}_publish, ^publish{id}, ^join{id}
  ^publish{id}:
    llvm.store {value}, {dest} : {ty}, !llvm.ptr<3>
    llvm.br ^join{id}
  ^join{id}:
    nvvm.barrier"
        )
        .unwrap();
    }

    // A block sum consumes all partials. A scan consumes only preceding
    // warps, in the same fixed order. Warp zero ignores its carry.
    fn combine(&mut self, ty: &str, scan: bool) -> String {
        let v = format!("%v{}", self.id);
        let text = &mut self.text;
        let add = if ty == "f32" { "fadd" } else { "add" };
        let count = self.width.div_ceil(32) - usize::from(scan);
        let mut acc = format!("{v}_v0");
        for w in 0..count {
            writeln!(text, "    {v}_p{w} = llvm.getelementptr {v}_buf[{w}] : (!llvm.ptr<3>) -> !llvm.ptr<3>, {ty}
    {v}_v{w} = llvm.load {v}_p{w} : !llvm.ptr<3> -> {ty}").unwrap();
            if w == 0 {
                continue;
            }
            let next = if !scan && ty != "i128" && w + 1 == count {
                v.clone()
            } else {
                format!("{v}_b{w}")
            };
            writeln!(text, "    {next} = llvm.{add} {acc}, {v}_v{w} : {ty}").unwrap();
            if scan {
                writeln!(
                    text,
                    "    {v}_idx{w} = llvm.mlir.constant({w} : i64) : i64
    {v}_prior{w} = llvm.icmp \"ugt\" {v}_warp, {v}_idx{w} : i64
    {v}_carry{w} = llvm.select {v}_prior{w}, {next}, {acc} : i1, {ty}"
                )
                .unwrap();
                acc = format!("{v}_carry{w}");
            } else {
                acc = next;
            }
        }
        acc
    }
}
