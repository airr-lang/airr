use super::{Builder, Kernel, Operand};
use crate::value::Ty;
use melior::{
    dialect::{arith, llvm},
    ir::{Type, Value, attribute::DenseI64ArrayAttribute},
};

impl<'c, 'r> Builder<'c, 'r> {
    // Constant slots in a const for need just one extraction or insertion.
    // Keep dynamic selection in SSA to avoid stack allocations inside loops.
    pub(super) fn array_access(
        &mut self,
        inputs: &[Operand<'c, 'r>],
        item: &Ty,
        len: usize,
        slot: Option<usize>,
        proven_safe: bool,
    ) -> Value<'c, 'r> {
        let array = inputs[0].value;
        if let Some(i) = slot {
            return if let Some(new) = inputs.get(2) {
                self.emit(llvm::insert_value(
                    self.ctx,
                    array,
                    DenseI64ArrayAttribute::new(self.ctx, &[i as i64]),
                    new.value,
                    self.loc,
                ))
            } else {
                self.field(array, i, item)
            };
        }
        let index = inputs[1].value;
        if !proven_safe {
            self.check_index_length(index, self.integer(len as i64, 64), Some(inputs[1].ty));
        }
        let mut result = if inputs.len() == 3 {
            array
        } else {
            self.emit(llvm::undef(self.native_type(item), self.loc))
        };
        for i in 0..len {
            let old = self.field(array, i, item);
            let hit = self.emit(arith::cmpi(
                self.ctx,
                arith::CmpiPredicate::Eq,
                index,
                self.integer(i as i64, 64),
                self.loc,
            ));
            result = if let Some(new) = inputs.get(2) {
                let slot = self.emit(arith::select(hit, new.value, old, self.loc));
                self.emit(llvm::insert_value(
                    self.ctx,
                    result,
                    DenseI64ArrayAttribute::new(self.ctx, &[i as i64]),
                    slot,
                    self.loc,
                ))
            } else {
                self.emit(arith::select(hit, old, result, self.loc))
            };
        }
        result
    }

    pub(super) fn native_type(&self, ty: &Ty) -> Type<'c> {
        if let Some(fields) = ty.fields() {
            let types: Vec<_> = fields.iter().map(|f| self.native_type(&f.ty)).collect();
            return llvm::r#type::r#struct(self.ctx, &types, false);
        }
        if let Some(words) = ty.aggregate_words() {
            return llvm::r#type::array(self.int(64), words as u32);
        }
        match ty {
            Ty::Vector(_) | Ty::ByteView => self.vector_type(),
            Ty::Bool => self.int(1),
            Ty::F64 => Type::float64(self.ctx),
            _ => self.int(64),
        }
    }

    pub(super) fn aggregate(&self, ty: &Ty, words: &[Value<'c, 'r>]) -> Value<'c, 'r> {
        let mut array = self.emit(llvm::undef(self.native_type(ty), self.loc));
        for i in 0..ty.aggregate_words().expect("aggregate layout") {
            let word = words.get(i).copied().unwrap_or_else(|| self.integer(0, 64));
            array = self.emit(llvm::insert_value(
                self.ctx,
                array,
                DenseI64ArrayAttribute::new(self.ctx, &[i as i64]),
                word,
                self.loc,
            ));
        }
        array
    }

    pub(super) fn record(&self, ty: &Ty, fields: &[Value<'c, 'r>]) -> Value<'c, 'r> {
        let mut result = self.emit(llvm::undef(self.native_type(ty), self.loc));
        for (i, &value) in fields.iter().enumerate() {
            result = self.emit(llvm::insert_value(
                self.ctx,
                result,
                DenseI64ArrayAttribute::new(self.ctx, &[i as i64]),
                value,
                self.loc,
            ));
        }
        result
    }

    pub(super) fn field(&self, record: Value<'c, 'r>, i: usize, ty: &Ty) -> Value<'c, 'r> {
        self.emit(llvm::extract_value(
            self.ctx,
            record,
            DenseI64ArrayAttribute::new(self.ctx, &[i as i64]),
            self.native_type(ty),
            self.loc,
        ))
    }

    pub(super) fn extract_word(&self, array: Value<'c, 'r>, i: usize) -> Value<'c, 'r> {
        self.emit(llvm::extract_value(
            self.ctx,
            array,
            DenseI64ArrayAttribute::new(self.ctx, &[i as i64]),
            self.int(64),
            self.loc,
        ))
    }

    // The JIT/AOT runtime ABI uses one word per value. Materialize a handle
    // when an aggregate crosses that ABI or occupies an enum payload word.
    pub(super) fn bits(&mut self, operand: Operand<'c, 'r>) -> Value<'c, 'r> {
        if let Some(fields) = operand.ty.fields() {
            let words = fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    let value = self.field(operand.value, i, &f.ty);
                    self.bits(Operand { ty: &f.ty, value })
                })
                .collect::<Vec<_>>();
            return self.collection_words(Kernel::Pack, &words);
        }
        if let Some(count) = operand.ty.aggregate_words() {
            let words: Vec<_> = (0..count)
                .map(|i| self.extract_word(operand.value, i))
                .collect();
            return self.collection_words(Kernel::Pack, &words);
        }
        match operand.ty {
            Ty::Vector(_) | Ty::ByteView => self.publish_vector(operand.value),
            Ty::Bool => self.emit(arith::extui(operand.value, self.int(64), self.loc)),
            Ty::F64 => self.emit(arith::bitcast(operand.value, self.int(64), self.loc)),
            _ => operand.value,
        }
    }

    pub(super) fn decode_word(&mut self, ty: &Ty, bits: Value<'c, 'r>) -> Value<'c, 'r> {
        if let Some(fields) = ty.fields() {
            let values = fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    let word = self.collection_words(Kernel::Field(i), &[bits]);
                    self.decode_word(&f.ty, word)
                })
                .collect::<Vec<_>>();
            return self.record(ty, &values);
        }
        if let Some(count) = ty.aggregate_words() {
            let words = (0..count)
                .map(|i| self.collection_words(Kernel::Field(i), &[bits]))
                .collect::<Vec<_>>();
            return self.aggregate(ty, &words);
        }
        match ty {
            Ty::Vector(_) | Ty::ByteView => self.open_vector(bits),
            Ty::Bool => self.emit(arith::trunci(bits, self.int(1), self.loc)),
            Ty::F64 => self.emit(arith::bitcast(bits, Type::float64(self.ctx), self.loc)),
            _ => bits,
        }
    }
}
