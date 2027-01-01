//! Reference counts and free lists. x0 and x17 are scratch.
use crate::emit::Code;
use crate::emit::{COUNT, KIND, RECORD_WORDS, SIZE};
use crate::encode::{
    ADD, ADDS, AND, ANDS, EQUAL, HEAP, LOAD, LOAD_BYTE, LOAD_HALF, STORE, STORE_HALF, SUBS, WIDE,
    X0, X16, X17, ZERO, shifted_left,
};
use crate::homes::Loc;
use crate::runtime::{RECORDS, SLOTS};

const LESS_EQUAL: u8 = 13;

/// A scratch register that doesn't hold this value.
const fn other(value: u8) -> u8 {
    if value == X0 { X17 } else { X0 }
}

impl Code {
    pub(super) fn compare_at(&mut self, base: u8, offset: i32, n: i32, size: u8) {
        self.apply(SUBS, ZERO, X0, Loc::Num(n));
        self.memory(if size == 4 { LOAD_HALF } else { LOAD }, X0, base, offset);
    }

    /// Compare some bits of the kind of a value with zero.
    pub(super) fn test_kind(&mut self, base: u8, bits: i32) {
        self.apply(ANDS, ZERO, X0, Loc::Num(bits));
        self.memory(LOAD_HALF, X0, base, KIND);
    }

    pub(super) fn unless_header(&mut self, base: u8, kind: i32) -> usize {
        let test = self.back(Some(EQUAL ^ 1));
        self.op(SUBS, ZERO, X16, X17);
        self.number(X17, i64::from(kind) << 32 | 1);
        self.memory(LOAD, X16, base, COUNT);
        test
    }

    /// Jump away unless these bits of a kind have this value.
    pub(super) fn unless_kind(&mut self, base: u8, bits: i32, value: i32) -> usize {
        let test = self.back(Some(EQUAL ^ 1));
        self.apply(SUBS, ZERO, X16, Loc::Num(value));
        self.apply(ANDS, X16, X16, Loc::Num(bits));
        self.memory(LOAD_HALF, X16, base, KIND);
        test
    }

    /// Exclude a moved field from the record's next release.
    pub(super) fn clear_field(&mut self, base: u8, field: u8) {
        self.memory(STORE_HALF, X17, base, KIND);
        self.mask_bits(AND, X17, !(1 << field));
        self.memory(LOAD_HALF, X17, base, KIND);
    }

    /// Count another reference, unless it's a literal.
    pub(super) fn raise(&mut self, value: u8) {
        let count = other(value);
        let end = self.position();
        self.memory(STORE_HALF, count, value, COUNT);
        self.jump(Some(EQUAL), end);
        self.apply(ADDS & !WIDE, count, count, Loc::Num(1));
        self.memory(LOAD_HALF, count, value, COUNT);
    }

    /// Count one reference less. Jump away with "equal" if that was the last,
    /// or with "less" if it's a literal.
    pub(super) fn lower(&mut self, value: u8) -> usize {
        let count = other(value);
        self.memory(STORE_HALF, count, value, COUNT);
        let test = self.back(Some(LESS_EQUAL));
        self.apply(SUBS & !WIDE, count, count, Loc::Num(1));
        self.memory(LOAD_HALF, count, value, COUNT);
        test
    }

    /// Put an object without children in the list for its size. Go to `large` if
    /// it may not belong there.
    pub(super) fn free(&mut self, value: u8, large: usize) {
        self.push_free(value, SLOTS);
        self.op(ADD, X0, HEAP, X0);
        self.jump_if_large(X0, large);
        self.memory(LOAD, X0, value, SIZE);
    }

    /// The same for a record, which is never large.
    pub(super) fn free_record(&mut self, value: u8) {
        self.push_free(value, RECORDS - 8 * 0x40);
        self.op(shifted_left(ADD, 3), X0, HEAP, X0);
        self.memory(LOAD_BYTE, X0, value, RECORD_WORDS);
    }

    fn push_free(&mut self, value: u8, list: i32) {
        self.memory(STORE, value, X0, list);
        self.memory(STORE, X17, value, COUNT);
        self.memory(LOAD, X17, X0, list);
    }

    /// Take the first object of a list into x0. Jump away if there is none.
    pub(super) fn pop(&mut self, list: i32) -> usize {
        self.memory(STORE, X17, HEAP, list);
        self.memory(LOAD, X17, X0, COUNT);
        let empty = self.back_zero(X0, true);
        self.memory(LOAD, X0, HEAP, list);
        empty
    }
}
