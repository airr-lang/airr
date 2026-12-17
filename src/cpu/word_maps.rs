use super::{Builder, Operand};
use crate::runtime;
use melior::{
    dialect::arith,
    ir::{Value, operation::OperationBuilder},
};

#[derive(Clone, Copy)]
pub(super) struct WordMap<'c, 'r> {
    table: Value<'c, 'r>,
    state: [Value<'c, 'r>; 4],
}

impl<'c, 'r> Builder<'c, 'r> {
    pub(super) fn open_word_table(&self, map: Value<'c, 'r>) -> WordMap<'c, 'r> {
        let table = self.call(
            runtime::WORD_TABLE,
            &[self.frame, map, self.scratch],
            self.pointer(),
        );
        let k0 = self.load(self.scratch, self.int(64));
        let k1 = self.load(self.word_slot(1), self.int(64));
        let initial = |key, seed| self.emit(arith::xori(key, self.integer(seed, 64), self.loc));
        WordMap {
            table,
            state: [
                initial(k0, 0x736f6d6570736575),
                initial(k1, 0x646f72616e646f6d),
                initial(k0, 0x6c7967656e657261),
                initial(k1, 0x7465646279746573),
            ],
        }
    }

    fn sip_round(&self, state: &mut [Value<'c, 'r>; 4]) {
        let add = |a, b| self.emit(arith::addi(a, b, self.loc));
        let xor = |a, b| self.emit(arith::xori(a, b, self.loc));
        let rotate = |word, count| {
            self.emit(
                OperationBuilder::new("llvm.intr.fshl", self.loc)
                    .add_operands(&[word, word, self.integer(count, 64)])
                    .add_results(&[self.int(64)])
                    .build()
                    .expect("64-bit rotate"),
            )
        };
        let [mut v0, mut v1, mut v2, mut v3] = *state;
        v0 = add(v0, v1);
        v2 = add(v2, v3);
        v1 = xor(rotate(v1, 13), v0);
        v3 = xor(rotate(v3, 16), v2);
        v0 = rotate(v0, 32);
        v2 = add(v2, v1);
        v0 = add(v0, v3);
        v1 = xor(rotate(v1, 17), v2);
        v3 = xor(rotate(v3, 21), v0);
        *state = [v0, v1, rotate(v2, 32), v3];
    }

    pub(super) fn word_entry(
        &mut self,
        map: WordMap<'c, 'r>,
        inputs: &[Operand<'c, 'r>],
    ) -> Value<'c, 'r> {
        let key = self.bits(inputs[1]);
        let default = self.bits(inputs[2]);
        let xor = |a, b| self.emit(arith::xori(a, b, self.loc));
        // SipHash-1-3 on exactly one little-endian word. The runtime's
        // SipHasher13 uses the same keys for ordinary reads and table growth.
        let mut state = map.state;
        for block in [key, self.integer(8 << 56, 64)] {
            state[3] = xor(state[3], block);
            self.sip_round(&mut state);
            state[0] = xor(state[0], block);
        }
        state[2] = xor(state[2], self.integer(0xff, 64));
        for _ in 0..3 {
            self.sip_round(&mut state);
        }
        let hash = xor(xor(state[0], state[1]), xor(state[2], state[3]));
        self.call(
            runtime::WORD_ENTRY,
            &[map.table, hash, key, default],
            self.pointer(),
        )
    }
}
