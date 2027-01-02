//! Instructions and how to write them.
use crate::runtime::Callee;
use faun_tiny::ssa::{Bin, narrow};

pub(crate) const UNREACHABLE: u8 = 0x00;
pub(crate) const LOOP: u8 = 0x03;
pub(crate) const BLOCK: u8 = 0x02;
pub(crate) const IF: u8 = 0x04;
pub(crate) const ELSE: u8 = 0x05;
pub(crate) const END: u8 = 0x0b;
pub(crate) const BR: u8 = 0x0c;
pub(crate) const BR_IF: u8 = 0x0d;
pub(crate) const RETURN: u8 = 0x0f;
pub(crate) const CALL: u8 = 0x10;
pub(crate) const RETURN_CALL: u8 = 0x12;
pub(crate) const DROP: u8 = 0x1a;
pub(crate) const SELECT: u8 = 0x1b;
pub(crate) const LOCAL_GET: u8 = 0x20;
pub(crate) const LOCAL_SET: u8 = 0x21;
pub(crate) const LOCAL_TEE: u8 = 0x22;
pub(crate) const GLOBAL_GET: u8 = 0x23;
pub(crate) const GLOBAL_SET: u8 = 0x24;
pub(crate) const LOAD: u8 = 0x29;
pub(crate) const LOAD_DOUBLE: u8 = 0x2b;
pub(crate) const STORE_WORD_32: u8 = 0x36;
pub(crate) const STORE: u8 = 0x37;
pub(crate) const STORE_DOUBLE: u8 = 0x39;
pub(crate) const STORE_HALF: u8 = 0x3e;
pub(crate) const CONST_32: u8 = 0x41;
pub(crate) const CONST: u8 = 0x42;
pub(crate) const CONST_DOUBLE: u8 = 0x44;
pub(crate) const IS_ZERO_32: u8 = 0x45;
pub(crate) const EQUAL_32: u8 = 0x46;
pub(crate) const NOT_EQUAL_32: u8 = 0x47;
pub(crate) const IS_ZERO: u8 = 0x50;
pub(crate) const EQUAL: u8 = 0x51;
pub(crate) const LESS: u8 = 0x53;
pub(crate) const LESS_UNSIGNED: u8 = 0x54;
pub(crate) const GREATER: u8 = 0x55;
pub(crate) const LESS_EQUAL: u8 = 0x57;
pub(crate) const GREATER_EQUAL: u8 = 0x59;
pub(crate) const GREATER_EQUAL_UNSIGNED: u8 = 0x5a;
pub(crate) const DOUBLE_EQUAL: u8 = 0x61;
pub(crate) const DOUBLE_NOT_EQUAL: u8 = 0x62;
pub(crate) const DOUBLE_LESS: u8 = 0x63;
pub(crate) const DOUBLE_GREATER: u8 = 0x64;
pub(crate) const DOUBLE_LESS_EQUAL: u8 = 0x65;
pub(crate) const ADD_32: u8 = 0x6a;
pub(crate) const OR_32: u8 = 0x72;
pub(crate) const ROTATE_32: u8 = 0x78;
pub(crate) const LEADING_ZEROS: u8 = 0x79;
pub(crate) const TRAILING_ZEROS: u8 = 0x7a;
pub(crate) const ADD: u8 = 0x7c;
pub(crate) const SUB: u8 = 0x7d;
pub(crate) const MUL: u8 = 0x7e;
pub(crate) const DIV: u8 = 0x7f;
pub(crate) const REM: u8 = 0x81;
pub(crate) const AND: u8 = 0x83;
pub(crate) const OR: u8 = 0x84;
pub(crate) const XOR: u8 = 0x85;
pub(crate) const SHL: u8 = 0x86;
pub(crate) const SHR_SIGNED: u8 = 0x87;
pub(crate) const SHR: u8 = 0x88;
pub(crate) const NEGATE_DOUBLE: u8 = 0x9a;
pub(crate) const FLOOR: u8 = 0x9c;
pub(crate) const SQRT: u8 = 0x9f;
pub(crate) const MIN_DOUBLE: u8 = 0xa4;
pub(crate) const WRAP: u8 = 0xa7;
pub(crate) const EXTEND_SIGNED: u8 = 0xac;
pub(crate) const EXTEND: u8 = 0xad;
pub(crate) const TO_DOUBLE: u8 = 0xb9;
pub(crate) const TO_BITS: u8 = 0xbd;
pub(crate) const FROM_BITS: u8 = 0xbf;
pub(crate) const VECTOR: u8 = 0xfd;

/// The types of values. `EMPTY` is that of a block without a result.
pub(crate) const I32: u8 = 0x7f;
pub(crate) const I64: u8 = 0x7e;
pub(crate) const F64: u8 = 0x7c;
pub(crate) const EMPTY: u8 = 0x40;

/// The global variables: the end of the free part of the stack in memory, and the
/// second result of a helper.
pub(crate) const STACK: u8 = 0;
pub(crate) const SECOND: u8 = 1;

/// Write a number of any length, seven bits at a time.
pub(crate) fn unsigned(out: &mut Vec<u8>, mut n: u32) {
    while n >= 0x80 {
        out.push(n.to_le_bytes()[0] | 0x80);
        n >>= 7;
    }
    out.push(n.to_le_bytes()[0]);
}

pub(crate) fn signed(out: &mut Vec<u8>, mut n: i64) {
    loop {
        let byte = n.to_le_bytes()[0] & 0x7f;
        n >>= 7;
        if n == i64::from(byte & 0x40 != 0).wrapping_neg() {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

/// How many bytes [`unsigned`] writes.
pub(crate) const fn width(n: u32) -> u32 {
    (38 - (n | 1).leading_zeros()) / 7
}

/// The code of functions, one after another.
#[derive(Default)]
pub(crate) struct Body {
    pub(crate) out: Vec<u8>,
    /// Where calls lack the number of a function, and which one.
    pub(crate) calls: Vec<(u32, Callee)>,
    /// A local that the code here has just set, and where that starts and ends.
    set: (u32, usize, usize),
    /// Where an answer has just become a word.
    extended: usize,
}

impl Body {
    pub(crate) fn op(&mut self, op: u8) {
        self.out.push(op);
    }

    pub(crate) fn ops(&mut self, ops: &[u8]) {
        self.out.extend(ops);
    }

    pub(crate) fn with(&mut self, op: u8, n: u32) {
        self.out.push(op);
        unsigned(&mut self.out, n);
    }

    pub(crate) fn number(&mut self, n: i64) {
        self.out.push(CONST);
        signed(&mut self.out, n);
    }

    pub(crate) fn number_32(&mut self, n: i32) {
        self.out.push(CONST_32);
        signed(&mut self.out, n.into());
    }

    pub(crate) fn call(&mut self, op: u8, callee: Callee) {
        self.out.push(op);
        self.calls.push((narrow(self.out.len()), callee));
    }

    pub(crate) fn set(&mut self, local: u32) {
        let start = self.out.len();
        self.with(LOCAL_SET, local);
        self.set = (local, start, self.out.len());
    }

    /// Whether the code here has just set a local.
    pub(crate) fn has_just_set(&self, local: u32) -> bool {
        self.set == (local, self.set.1, self.out.len()) && !self.out.is_empty()
    }

    pub(crate) fn get(&mut self, local: u32) {
        if self.has_just_set(local) {
            self.out[self.set.1] = LOCAL_TEE;
            self.set.2 = 0;
        } else {
            self.with(LOCAL_GET, local);
        }
    }

    /// Read a local that nothing else reads. If the code has just set it, leave that out
    /// and return true.
    pub(crate) fn take(&mut self, local: u32) -> bool {
        let just = self.has_just_set(local);
        if just {
            self.out.truncate(self.set.1);
            self.set.2 = 0;
        } else {
            self.with(LOCAL_GET, local);
        }
        just
    }

    /// Turn an answer with 32 bits into a word.
    pub(crate) fn extend(&mut self) {
        self.op(EXTEND);
        self.extended = self.out.len();
    }

    /// Turn a word that is 0 or 1 into an answer.
    pub(crate) fn answer(&mut self) {
        if self.extended == self.out.len() {
            self.out.pop();
            self.extended = 0;
        } else {
            self.op(WRAP);
        }
    }

    /// Turn an address and its offset into what a load or a store takes. Return the
    /// offset that it has to add, which can't be negative.
    pub(crate) fn address(&mut self, offset: i32) -> u32 {
        self.op(WRAP);
        u32::try_from(offset).unwrap_or_else(|_| {
            self.number_32(offset);
            self.op(ADD_32);
            0
        })
    }

    /// Access memory with an operation on 1, 2, 4 or 8 bytes.
    pub(crate) fn access(&mut self, op: u8, size: u8, offset: u32) {
        self.ops(&[op, size.trailing_zeros().to_le_bytes()[0]]);
        unsigned(&mut self.out, offset);
    }

    pub(crate) fn load(&mut self, op: u8, size: u8, offset: i32) {
        let offset = self.address(offset);
        self.access(op, size, offset);
    }

    /// Read a field of the heap state.
    pub(crate) fn load_heap(&mut self, op: u8, offset: i32) {
        self.number_32(0);
        self.access(op, 8, offset.cast_unsigned());
    }
}

/// The operation that loads a number of some bytes into a word.
pub(crate) const fn load(size: u8, signed: bool) -> u8 {
    let op = match size {
        1 => 0x31,
        2 => 0x33,
        4 => 0x35,
        _ => return LOAD,
    };
    if signed { op - 1 } else { op }
}

pub(crate) const fn store(size: u8) -> u8 {
    match size {
        1 => 0x3c,
        2 => 0x3d,
        4 => STORE_HALF,
        _ => STORE,
    }
}

/// The operation on words.
pub(crate) const fn operation(op: Bin, unsigned: bool) -> u8 {
    let signed = match op {
        Bin::Eq => return EQUAL,
        Bin::Ne => return EQUAL + 1,
        Bin::Add => return ADD,
        Bin::Sub => return SUB,
        Bin::Mul => return MUL,
        Bin::And => return AND,
        Bin::Or => return OR,
        Bin::Xor => return XOR,
        Bin::Shl => return SHL,
        Bin::Shr => return SHR,
        Bin::Lt => LESS,
        Bin::Gt => GREATER,
        Bin::Le => LESS_EQUAL,
        Bin::Ge => GREATER_EQUAL,
        Bin::Div => DIV,
        _ => REM,
    };
    if unsigned { signed + 1 } else { signed }
}

#[test]
fn numbers_of_any_length() {
    for (n, bytes) in [
        (0, &[0][..]),
        (63, &[63]),
        (64, &[0xc0, 0]),
        (-64, &[0x40]),
        (-65, &[0xbf, 0x7f]),
    ] {
        let mut out = Vec::new();
        signed(&mut out, n);
        assert_eq!(out, bytes, "{n}");
    }
    for n in [0, 1, 127, 128, 16383, 16384, u32::MAX] {
        let mut out = Vec::new();
        unsigned(&mut out, n);
        assert_eq!(out.len(), usize::try_from(width(n)).unwrap(), "{n}");
    }
}
