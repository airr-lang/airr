//! Runtime shape and stride products are checked by Layout::validate.
//! The linear certificate works with the resulting per-axis bounds. This
//! keeps a broadcast's logical length separate from its allocation size.
use super::{
    Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, TensorOp, Ty, Value,
    bind_arguments,
};
use crate::{parser::Parameter, value::RustNumber};
use airr_native::host_std::tensor::ViewMap;
use airr_proof_ir::vc::{Conditions, Sort, V, digest};
use serde_json::json;
use std::num::NonZeroU32;

impl Compiler<'_, '_> {
    pub(super) fn copy_view(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "layout.copy does not take type arguments",
            ));
        }
        let labels = ["src", "dst", "target"];
        let params = labels.map(|name| Parameter {
            name,
            ty: None,
            mutable: name == "dst",
            reference: name != "dst",
            default: None,
        });
        let bound = bind_arguments(call.name, &labels, call.arguments, ids, pos)?;
        let writes = self.mutable_arguments(module, call, &labels, &params, &bound, names)?;
        let [(_, destination, _)] = writes.as_slice() else {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "layout.copy requires a writable destination",
            ));
        };
        let value = self.push(
            module,
            Instruction::Apply(Operator::Tensor(TensorOp::ViewCopy), bound),
            pos,
        )?;
        self.verify_view_copy(module, value, "layout.copy", pos)?;
        self.write_reference(module, destination, value, names, pos)?;
        self.push(module, Instruction::Literal(Value::Null), pos)
    }

    pub(super) fn pack_view(
        &mut self,
        module: usize,
        id: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let value = self.push(
            module,
            Instruction::Apply(Operator::Tensor(TensorOp::ViewPack), vec![id]),
            pos,
        )?;
        self.verify_view_copy(module, value, "layout.contiguous", pos)?;
        Ok(value)
    }

    fn verify_view_copy(
        &self,
        module: usize,
        operation: usize,
        name: &str,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let (_, ty) = self.steps[operation]
            .ty
            .tensor_parts()
            .expect("checked view copy");
        let bytes = match ty {
            Ty::U8 => 1,
            t if t.float16().is_some() => 2,
            Ty::RustNumber(RustNumber::F32 | RustNumber::I32) => 4,
            Ty::I64 | Ty::F64 | Ty::Usize => 8,
            _ => {
                return Err(Diagnostic::new(
                    "VerificationError",
                    pos,
                    "unsupported layout.copy element width",
                ));
            }
        };
        let mut vc = Conditions::default();
        let grid = vc.fresh(Sort::Int);
        let n = vc.fresh(Sort::Int);
        let element = vc.fresh(Sort::Int);
        let width = NonZeroU32::new(ViewMap::COPY_THREADS).unwrap();
        let w = i64::from(width.get());
        let (block, lane) = element.div_rem_positive(width);
        let i = block.times(w).plus(&lane);
        let facts = [
            grid.between(0, i32::MAX),
            n.between(0, grid.times(w)),
            element.index(&n),
        ];
        vc.push(
            pos.line,
            pos.column,
            "writes_all_elems",
            &facts,
            &block
                .index(&grid)
                .and(lane.index(&w.into()))
                .and(i.eqv(&element))
                .and(i.index(&n)),
        );
        let b = vc.fresh(Sort::Int);
        let t = vc.fresh(Sort::Int);
        let other = b.times(w).plus(&t);
        let mut pair = facts.to_vec();
        pair.extend([
            b.index(&grid),
            t.index(&w.into()),
            block.lt(&b).or(block.eqv(&b).and(lane.lt(&t))),
        ]);
        vc.push(
            pos.line,
            pos.column,
            "unique_logical_writer",
            &pair,
            &i.lt(&other).and(other.between(0, i64::MAX)),
        );
        let read = vc.fresh(Sort::Int);
        let write = vc.fresh(Sort::Int);
        physical(&mut vc, pos, bytes, &read, "source");
        physical(&mut vc, pos, bytes, &write, "destination");
        // Compare the largest differing axis in stride order. The binding
        // check requires its step to clear every combination of smaller axes.
        let span = vc.fresh(Sort::Int);
        let step = vc.fresh(Sort::Int);
        let left = vc.fresh(Sort::Int);
        let right = vc.fresh(Sort::Int);
        let inner = vc.fresh(Sort::Int);
        let other_inner = vc.fresh(Sort::Int);
        let order = [
            span.between(1, i64::MAX),
            span.le(&step),
            left.plus(&step).le(&right),
            inner.index(&span),
            other_inner.index(&span),
        ];
        vc.push(
            pos.line,
            pos.column,
            "disjoint_view_writes",
            &order,
            &left
                .plus(inner)
                .times(bytes)
                .plus(bytes)
                .le(right.plus(other_inner).times(bytes)),
        );
        // The scalar coverage and uniqueness arguments above also hold with
        // the extent in packets. Connect those packets to every old element.
        // The runtime checks row-major order, both base addresses and both
        // byte offsets on each binding before selecting this image.
        let packed = if bytes == 4 {
            let lanes = ViewMap::COPY_LANES;
            let packets = vc.fresh(Sort::Int);
            let (packet, slot) = element.div_rem_positive(NonZeroU32::new(lanes as u32).unwrap());
            let elements = packets.times(lanes);
            vc.push(
                pos.line,
                pos.column,
                "packed_view_coverage",
                &[element.index(&elements)],
                &packet
                    .index(&packets)
                    .and(slot.index(&lanes.into()))
                    .and(packet.times(lanes).plus(slot).eqv(&element)),
            );
            let group = vc.fresh(Sort::Int);
            vc.push(
                pos.line,
                pos.column,
                "packed_view_span",
                &[group.index(&packets)],
                &group.plus(1).times(lanes * bytes).le(elements.times(bytes)),
            );
            Some(lanes * bytes)
        } else {
            None
        };
        let cfg = &self.project.cfg;
        if cfg.vc_report {
            eprintln!(
                "GPU {name} op={operation} bytes={bytes} index_bits=64 dynamic_strides checked_span"
            );
        }
        let target = if cfg.vc_trace || cfg.vc_output.is_some() || cfg.vc_input.is_some() {
            json!({"model":"view-copy-v1","module":module,"function":name,"position":pos,
                "binding_digest":digest(self.project.modules[module].source_text.as_bytes()),
                "device":{"operation":operation,"dtype":format!("{ty:?}"),"bytes":bytes,
                    "block_width":w,"nvvm_digest":digest(ViewMap::copy_mlir(bytes).as_bytes()),
                    "packed":packed.map(|width| json!({"alignment":width, "lanes":ViewMap::COPY_LANES,
                        "nvvm_digest":digest(ViewMap::copy_mlir(width).as_bytes())}))},
                "variables":{"grid":grid,"extent":n,"element":element,"source_bytes":read,"destination_bytes":write},
                "goal_operations":vec![operation;vc.goals.len()],"conditions":vc})
        } else {
            serde_json::Value::Null
        };
        self.project
            .contracts
            .borrow_mut()
            .check_unit(self.project, name, pos, &vc, target)
    }
}

/// For a valid logical index, the two unsigned div/rem pairs select
/// coordinates in each nonempty axis. The products range from zero to
/// (extent - 1) * stride. The checked byte range includes the last element.
pub(super) fn physical(
    vc: &mut Conditions,
    pos: Position,
    bytes: usize,
    capacity: &V,
    label: &str,
) {
    let base = vc.fresh(Sort::Int);
    let mut facts = vec![base.between(0, i64::MAX), capacity.between(0, i64::MAX)];
    let mut last = base.clone();
    let mut offset = base.clone();
    for _ in 0..3 {
        let span = vc.fresh(Sort::Int);
        let delta = vc.fresh(Sort::Int);
        facts.push(delta.between(0, &span));
        last = last.plus(span);
        offset = offset.plus(delta);
    }
    facts.push(last.plus(1).times(bytes).le(capacity));
    let start = offset.times(bytes);
    let bound = base
        .times(bytes)
        .le(&start)
        .and(start.plus(bytes).le(capacity))
        .and(offset.between(0, i64::MAX));
    vc.push(
        pos.line,
        pos.column,
        &format!("no_oob_view_bytes {label}"),
        &facts,
        &bound,
    );
}
