//! Reference counts and free lists. rax and r14 are scratch.
use super::memory::{COUNT, KIND, RECORD_WORDS, SIZE};
use super::x86::{LOAD, LOAD_BYTE, R14, RAX, Rm, STORE};
use super::{Code, EQUAL, HEAP, LESS_EQUAL, Loc};
use crate::runtime::{RECORDS, SLOTS};

impl Code {
    pub(super) fn compare_at(&mut self, base: u8, offset: i32, n: i32, size: u8) {
        self.immediate(n);
        let opcode = if i8::try_from(n).is_ok() { 0x83 } else { 0x81 };
        let rex = if size == 4 { 0x40 } else { 0x48 };
        self.encode(rex, opcode, 7, Rm::Mem(base, offset));
    }

    /// Compare some bits of the kind of a value with zero.
    pub(super) fn test_kind(&mut self, base: u8, bits: i32) {
        self.put(bits.to_le_bytes());
        self.encode(0x40, 0xf7, 0, Rm::Mem(base, KIND));
    }

    pub(super) fn unless_header(&mut self, base: u8, kind: i32) -> usize {
        let test = self.back(Some(EQUAL ^ 1));
        self.op(0x3b, R14, Rm::Mem(base, COUNT));
        self.number(R14, i64::from(kind) << 32 | 1);
        test
    }

    /// Jump away unless these bits of a kind have this value.
    pub(super) fn unless_kind(&mut self, base: u8, bits: i32, value: i32) -> usize {
        let test = self.back(Some(EQUAL ^ 1));
        for (operation, n) in [(7, value), (4, bits)] {
            self.put(n.to_le_bytes());
            self.encode(0x40, 0x81, operation, Rm::Reg(R14));
        }
        self.encode(0x40, LOAD, R14, Rm::Mem(base, KIND));
        test
    }

    /// Exclude a moved field from the record's next release.
    pub(super) fn clear_field(&mut self, base: u8, field: u8) {
        self.put([field]);
        self.encode(0x40, 0x0fba, 6, Rm::Mem(base, KIND)); // btr
    }

    /// Count another reference, unless it's a literal.
    pub(super) fn raise(&mut self, value: u8) {
        let end = self.position();
        self.encode(0x40, 0xff, 0, Rm::Mem(value, COUNT)); // inc
        self.jump(Some(EQUAL), end);
        self.compare_at(value, COUNT, -1, 4);
    }

    /// Count one reference less. Jump away with "equal" if that was the last,
    /// or with "less" if it's a literal.
    pub(super) fn lower(&mut self, value: u8) -> usize {
        self.encode(0x40, 0xff, 1, Rm::Mem(value, COUNT)); // dec
        let test = self.back(Some(LESS_EQUAL));
        self.compare_at(value, COUNT, 1, 4);
        test
    }

    /// Put an object without children in the list for its size. Go to `large` if
    /// it may not belong there.
    pub(super) fn free(&mut self, value: u8, large: usize) {
        self.push_free(value, Rm::Index(HEAP, RAX, 1, SLOTS));
        self.jump_if_large(RAX, large);
        self.op(LOAD, RAX, Rm::Mem(value, SIZE));
    }

    /// The same for a record, which is never large.
    pub(super) fn free_record(&mut self, value: u8) {
        self.push_free(value, Rm::Index(HEAP, RAX, 8, RECORDS - 8 * 0x40));
        self.encode(0x40, LOAD_BYTE, RAX, Rm::Mem(value, RECORD_WORDS));
    }

    fn push_free(&mut self, value: u8, head: Rm) {
        self.op(STORE, value, head);
        self.op(STORE, R14, Rm::Mem(value, COUNT));
        self.op(LOAD, R14, head);
    }

    /// Take the first object of a list into rax. Jump away if there is none.
    pub(super) fn pop(&mut self, list: i32) -> usize {
        let head = Rm::Mem(HEAP, list);
        self.op(STORE, R14, head);
        self.op(LOAD, R14, Rm::Mem(RAX, COUNT));
        let empty = self.back(Some(EQUAL));
        self.compare_words(Loc::Reg(RAX), Loc::Num(0));
        self.op(LOAD, RAX, head);
        empty
    }
}
