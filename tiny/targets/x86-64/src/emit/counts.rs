//! Reference counts and free lists. rax and r14 are scratch.
use super::memory::{COUNT, SIZE};
use super::x86::{LOAD, R14, RAX, Rm, STORE};
use super::{Code, EQUAL, HEAP, LESS_EQUAL, Loc};
use crate::runtime::SLOTS;

impl Code {
    pub(super) fn compare_at(&mut self, base: u8, offset: i32, n: i32, size: u8) {
        self.immediate(n);
        let opcode = if i8::try_from(n).is_ok() { 0x83 } else { 0x81 };
        let rex = if size == 4 { 0x40 } else { 0x48 };
        self.encode(rex, opcode, 7, Rm::Mem(base, offset));
    }

    /// Compare some bits of the word at a pointer with zero.
    pub(super) fn test_at(&mut self, base: u8, bits: i32) {
        self.put(bits.to_le_bytes());
        self.op(0xf7, 0, Rm::Mem(base, 0));
    }

    /// Exclude a moved field from the record's next release.
    pub(super) fn clear_field(&mut self, base: u8, field: u8) {
        self.put([field]);
        self.op(0x0fba, 6, Rm::Mem(base, 0)); // btr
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
    pub(super) fn free(&mut self, value: u8, large: Option<usize>) {
        let head = Rm::Index(HEAP, RAX, 1, SLOTS);
        self.op(STORE, value, head);
        self.op(STORE, R14, Rm::Mem(value, COUNT));
        self.op(LOAD, R14, head);
        if let Some(target) = large {
            self.jump_if_large(RAX, target);
        }
        self.op(LOAD, RAX, Rm::Mem(value, SIZE));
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
