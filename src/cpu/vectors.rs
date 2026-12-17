use super::{Builder, Operand};
use crate::{runtime, value::Ty};
use melior::{
    dialect::{arith, cf, func, llvm},
    ir::{
        Block, RegionLike, Type, Value,
        attribute::{DenseI32ArrayAttribute, DenseI64ArrayAttribute, FlatSymbolRefAttribute},
        block::BlockLike,
    },
};
use std::mem::offset_of;

const _: () = assert!(size_of::<usize>() == size_of::<u64>());

impl<'c, 'r> Builder<'c, 'r> {
    pub(super) fn vector_type(&self) -> Type<'c> {
        llvm::r#type::r#struct(
            self.ctx,
            &[self.pointer(), self.int(64), self.pointer(), self.int(64)],
            false,
        )
    }

    fn vector_header(&self, vector: Value<'c, 'r>) -> Value<'c, 'r> {
        self.emit(llvm::extract_value(
            self.ctx,
            vector,
            DenseI64ArrayAttribute::new(self.ctx, &[0]),
            self.pointer(),
            self.loc,
        ))
    }

    fn header_field(&self, header: Value<'c, 'r>, offset: usize) -> Value<'c, 'r> {
        self.emit(llvm::get_element_ptr(
            self.ctx,
            header,
            DenseI32ArrayAttribute::new(self.ctx, &[offset as i32]),
            self.int(8),
            self.pointer(),
            self.loc,
        ))
    }

    fn element_type(&self, ty: &Ty) -> Type<'c> {
        self.int(if *ty == Ty::U8 { 8 } else { 64 })
    }

    fn element_ptr(&self, data: Value<'c, 'r>, index: Value<'c, 'r>, ty: &Ty) -> Value<'c, 'r> {
        self.emit(llvm::get_element_ptr_dynamic(
            self.ctx,
            data,
            &[index],
            self.element_type(ty),
            self.pointer(),
            self.loc,
        ))
    }

    fn with_length(&self, vector: Value<'c, 'r>, length: Value<'c, 'r>) -> Value<'c, 'r> {
        self.emit(llvm::insert_value(
            self.ctx,
            vector,
            DenseI64ArrayAttribute::new(self.ctx, &[1]),
            length,
            self.loc,
        ))
    }

    fn vector(
        &self,
        header: Value<'c, 'r>,
        start: Value<'c, 'r>,
        length: Value<'c, 'r>,
    ) -> Value<'c, 'r> {
        let empty = self.emit(llvm::undef(self.vector_type(), self.loc));
        let mut vector = self.emit(llvm::insert_value(
            self.ctx,
            empty,
            DenseI64ArrayAttribute::new(self.ctx, &[0]),
            header,
            self.loc,
        ));
        // Cache the address only when neither a local append nor a callee
        // could reallocate the buffer during this activation.
        if !self.may_grow_vectors {
            vector = self.emit(llvm::insert_value(
                self.ctx,
                vector,
                DenseI64ArrayAttribute::new(self.ctx, &[2]),
                self.header_data(header),
                self.loc,
            ));
        }
        self.with_start_and_length(vector, start, length)
    }

    fn with_start_and_length(
        &self,
        vector: Value<'c, 'r>,
        start: Value<'c, 'r>,
        len: Value<'c, 'r>,
    ) -> Value<'c, 'r> {
        let vector = self.emit(llvm::insert_value(
            self.ctx,
            vector,
            DenseI64ArrayAttribute::new(self.ctx, &[3]),
            start,
            self.loc,
        ));
        self.with_length(vector, len)
    }

    pub(super) fn slice_vector(
        &mut self,
        vector: Value<'c, 'r>,
        lo: Value<'c, 'r>,
        hi: Value<'c, 'r>,
    ) -> Value<'c, 'r> {
        let ordered = self.emit(arith::cmpi(
            self.ctx,
            arith::CmpiPredicate::Ule,
            lo,
            hi,
            self.loc,
        ));
        let in_bounds = self.emit(arith::cmpi(
            self.ctx,
            arith::CmpiPredicate::Ule,
            hi,
            self.vector_length(vector),
            self.loc,
        ));
        let valid = self.emit(arith::andi(ordered, in_bounds, self.loc));
        self.guard(
            valid,
            "IndexError",
            "slice requires 0 <= start <= end <= vector length",
        );
        self.slice_in_bounds(vector, lo, hi)
    }

    pub(super) fn slice_in_bounds(
        &self,
        vector: Value<'c, 'r>,
        lo: Value<'c, 'r>,
        hi: Value<'c, 'r>,
    ) -> Value<'c, 'r> {
        let start = self.emit(arith::addi(self.extract_word(vector, 3), lo, self.loc));
        let len = self.emit(arith::subi(hi, lo, self.loc));
        self.with_start_and_length(vector, start, len)
    }

    fn vector_data(&self, vector: Value<'c, 'r>, ty: &Ty) -> Value<'c, 'r> {
        let base = if self.may_grow_vectors {
            self.header_data(self.vector_header(vector))
        } else {
            self.emit(llvm::extract_value(
                self.ctx,
                vector,
                DenseI64ArrayAttribute::new(self.ctx, &[2]),
                self.pointer(),
                self.loc,
            ))
        };
        self.element_ptr(base, self.extract_word(vector, 3), ty)
    }

    pub(super) fn indices(&mut self, length: Value<'c, 'r>) -> Value<'c, 'r> {
        let handle = self.collection_words(runtime::Kernel::IndexRange, &[length]);
        self.open_vector(handle)
    }

    pub(super) fn open_vector(&self, handle: Value<'c, 'r>) -> Value<'c, 'r> {
        let header = self.call(
            runtime::VECTOR_OPEN,
            &[self.frame, handle, self.scratch],
            self.pointer(),
        );
        let length = self.load(self.scratch, self.int(64));
        self.vector(header, self.load(self.word_slot(1), self.int(64)), length)
    }

    fn header_data(&self, header: Value<'c, 'r>) -> Value<'c, 'r> {
        self.load(
            self.header_field(header, offset_of!(runtime::ColumnHeader, data)),
            self.pointer(),
        )
    }

    pub(super) fn vector_length(&self, vector: Value<'c, 'r>) -> Value<'c, 'r> {
        self.extract_word(vector, 1)
    }

    fn vector_storage(&self, header: Value<'c, 'r>) -> Value<'c, 'r> {
        self.load(
            self.header_field(header, offset_of!(runtime::ColumnHeader, storage)),
            self.int(64),
        )
    }

    pub(super) fn publish_vector(&self, vector: Value<'c, 'r>) -> Value<'c, 'r> {
        let storage = self.vector_storage(self.vector_header(vector));
        self.call(
            runtime::VECTOR_PUBLISH,
            &[
                self.frame,
                storage,
                self.extract_word(vector, 3),
                self.vector_length(vector),
            ],
            self.int(64),
        )
    }

    pub(super) fn index_vector(
        &mut self,
        vector: Value<'c, 'r>,
        index: Value<'c, 'r>,
        ty: &Ty,
    ) -> Value<'c, 'r> {
        self.check_index(vector, index);
        self.load_element(vector, index, ty)
    }

    pub(super) fn store_element(
        &mut self,
        vector: Value<'c, 'r>,
        index: Value<'c, 'r>,
        item: Operand<'c, 'r>,
    ) -> Value<'c, 'r> {
        self.check_index(vector, index);
        let address = self.element_ptr(self.vector_data(vector, item.ty), index, item.ty);
        let word = self.stored_element(item);
        self.block.append_operation(llvm::store(
            self.ctx,
            word,
            address,
            self.loc,
            Default::default(),
        ));
        vector
    }

    fn check_index(&mut self, vector: Value<'c, 'r>, index: Value<'c, 'r>) {
        let length = self.vector_length(vector);
        self.check_index_length(index, length, None);
    }

    pub(super) fn check_index_length(
        &mut self,
        index: Value<'c, 'r>,
        length: Value<'c, 'r>,
        array_index: Option<&Ty>,
    ) {
        let valid = self.emit(arith::cmpi(
            self.ctx,
            arith::CmpiPredicate::Ult,
            index,
            length,
            self.loc,
        ));
        let report = |symbol, args: &[Value<'c, 'r>]| {
            func::call(
                self.ctx,
                FlatSymbolRefAttribute::new(self.ctx, symbol),
                args,
                &[],
                self.loc,
            )
        };
        let (message, detail) = if let Some(ty) = array_index {
            let unsigned = self.integer(i64::from(*ty == Ty::Usize), 64);
            (
                "array index out of bounds",
                report(
                    runtime::REPORT_ARRAY_INDEX,
                    &[self.frame, index, length, unsigned],
                ),
            )
        } else {
            (
                "vector index out of bounds",
                report(runtime::REPORT_INDEX, &[self.frame, index, length]),
            )
        };
        self.guard_with_detail(valid, "IndexError", message, Some(detail));
    }

    pub(super) fn load_element(
        &mut self,
        vector: Value<'c, 'r>,
        index: Value<'c, 'r>,
        ty: &Ty,
    ) -> Value<'c, 'r> {
        let address = self.element_ptr(self.vector_data(vector, ty), index, ty);
        let value = self.load(address, self.element_type(ty));
        if *ty == Ty::U8 {
            self.emit(arith::extui(value, self.int(64), self.loc))
        } else {
            self.decode_word(ty, value)
        }
    }

    fn stored_element(&mut self, item: Operand<'c, 'r>) -> Value<'c, 'r> {
        if *item.ty == Ty::U8 {
            self.emit(arith::trunci(item.value, self.int(8), self.loc))
        } else {
            self.bits(item)
        }
    }

    pub(super) fn empty_prefix(&self, source: Value<'c, 'r>) -> Value<'c, 'r> {
        self.with_length(source, self.integer(0, 64))
    }

    pub(super) fn extend_prefix(
        &mut self,
        vector: Value<'c, 'r>,
        item: Operand<'c, 'r>,
    ) -> Value<'c, 'r> {
        let data = self.vector_data(vector, item.ty);
        let len = self.vector_length(vector);
        let word = self.stored_element(item);
        // The read cursor has passed this slot. The backing allocation stays
        // fully initialized, including when a shorter prefix escapes the loop.
        self.block.append_operation(llvm::store(
            self.ctx,
            word,
            self.element_ptr(data, len, item.ty),
            self.loc,
            Default::default(),
        ));
        let new_len = self.emit(arith::addi(len, self.integer(1, 64), self.loc));
        self.with_length(vector, new_len)
    }

    pub(super) fn append_vector(
        &mut self,
        vector: Value<'c, 'r>,
        item: Operand<'c, 'r>,
    ) -> Value<'c, 'r> {
        let header = self.vector_header(vector);
        let len = self.vector_length(vector);
        let initialized = self.header_field(header, offset_of!(runtime::ColumnHeader, initialized));
        let used = self.load(initialized, self.int(64));
        let capacity = self.load(
            self.header_field(header, offset_of!(runtime::ColumnHeader, capacity)),
            self.int(64),
        );
        let latest = self.emit(arith::cmpi(
            self.ctx,
            arith::CmpiPredicate::Eq,
            len,
            used,
            self.loc,
        ));
        let space = self.emit(arith::cmpi(
            self.ctx,
            arith::CmpiPredicate::Ult,
            len,
            capacity,
            self.loc,
        ));
        let start = self.extract_word(vector, 3);
        let prefix = self.emit(arith::cmpi(
            self.ctx,
            arith::CmpiPredicate::Eq,
            start,
            self.integer(0, 64),
            self.loc,
        ));
        let writable = self.emit(arith::andi(
            prefix,
            self.emit(arith::andi(latest, space, self.loc)),
            self.loc,
        ));
        let new_len = self.emit(arith::addi(len, self.integer(1, 64), self.loc));
        let fast = self.region.append_block(Block::new(&[], &[]).unwrap());
        let grow = self.region.append_block(Block::new(&[], &[]).unwrap());
        let done = self
            .region
            .append_block(Block::new(&[self.vector_type()], &[self.loc]).unwrap());
        // SAFETY: all successor blocks belong to the same live function region.
        self.block.append_operation(unsafe {
            cf::cond_br(self.ctx, writable, &fast, &grow, &[], &[], self.loc)
        });

        self.block = fast;
        // The new slot is beyond every published prefix and within capacity.
        let data = self.header_data(header);
        let value = self.stored_element(item);
        for (value, address) in [
            (value, self.element_ptr(data, len, item.ty)),
            (new_len, initialized),
        ] {
            self.block.append_operation(llvm::store(
                self.ctx,
                value,
                address,
                self.loc,
                Default::default(),
            ));
        }
        let extended = self.with_length(vector, new_len);
        // SAFETY: done is attached to this region and accepts one vector.
        self.block
            .append_operation(unsafe { cf::br(&done, &[extended], self.loc) });

        self.block = grow;
        let word = self.bits(item);
        let new_header = self.call(
            runtime::VECTOR_GROW,
            &[self.frame, self.vector_storage(header), start, len, word],
            self.pointer(),
        );
        let copied = self.vector(new_header, self.integer(0, 64), new_len);
        // SAFETY: done is attached to this region and accepts one vector.
        self.block
            .append_operation(unsafe { cf::br(&done, &[copied], self.loc) });
        self.block = done;
        done.argument(0).expect("vector join").into()
    }
}
