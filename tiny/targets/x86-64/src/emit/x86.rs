//! Encode x86-64 instructions on 64-bit registers, slots and doubles.
//! Code is written from its end to its start, so each function here puts an
//! instruction before those already written. A position is a distance from the end.
use super::{Code, flow::Test, homes::Loc, narrow, wide};

/// How many bytes of a function's first test to repeat.
pub(crate) const ROOM: usize = 15;

pub(super) const RAX: u8 = 0;
pub(super) const RCX: u8 = 1;
pub(super) const RDX: u8 = 2;
pub(super) const RSP: u8 = 4;
pub(super) const RBP: u8 = 5;
pub(super) const R14: u8 = 14;
pub(super) const R15: u8 = 15;
/// The prefixes for operations on 64 and 32 bits.
pub(super) const QUAD: u8 = 0x48;
pub(super) const HALF: u8 = 0x40;
pub(super) const LOAD: u16 = 0x8b;
pub(super) const STORE: u16 = 0x89;
pub(super) const LEA: u16 = 0x8d;
pub(super) const LOAD_BYTE: u16 = 0x0fb6;
pub(super) const LOAD_SHORT: u16 = 0x0fb7;
pub(super) const STORE_BYTE: u16 = 0x88;
pub(super) const LOAD_DOUBLE: u16 = 0x10;
pub(super) const STORE_DOUBLE: u16 = 0x11;

/// The operand that can be a register or memory.
#[derive(Clone, Copy)]
pub(super) enum Rm {
    Reg(u8),
    Mem(u8, i32),
    /// Base, index, what to multiply it by, offset.
    Index(u8, u8, u8, i32),
    /// A constant in the image.
    Const(i64),
    /// An offset in the data of the image.
    Image(usize),
}

/// Bytes that grow towards lower addresses.
#[derive(Debug, Default)]
pub(crate) struct Image {
    bytes: Vec<u8>,
    start: usize,
}

impl Image {
    /// Leave room for about this many bytes.
    pub(super) fn new(size: usize) -> Self {
        Self {
            bytes: vec![0; size],
            start: size,
        }
    }

    /// Remove everything before a position.
    pub(super) const fn truncate(&mut self, position: usize) {
        self.start = self.bytes.len() - position;
    }

    pub(super) const fn position(&self) -> usize {
        self.bytes.len() - self.start
    }

    #[cold]
    fn grow(&mut self, extra: usize) {
        let position = self.position();
        let size = 2 * self.bytes.len() + extra;
        let mut bytes = vec![0; size];
        bytes[size - position..].copy_from_slice(&self.bytes[self.start..]);
        self.bytes = bytes;
        self.start = size - position;
    }

    /// Write one to eight bytes with a single store.
    #[inline]
    fn word(&mut self, word: u64, len: usize) {
        if self.start < 8 {
            self.grow(8);
        }
        let end = self.start;
        self.bytes[end - 8..end].copy_from_slice(&(word << (64 - 8 * len)).to_le_bytes());
        self.start -= len;
    }

    pub(super) fn slice(&mut self, bytes: &[u8]) {
        if self.start < bytes.len() {
            self.grow(bytes.len());
        }
        let end = self.start;
        self.start -= bytes.len();
        self.bytes[self.start..end].copy_from_slice(bytes);
    }

    pub(super) fn read(&self, position: usize) -> u32 {
        let at = self.bytes.len() - position;
        u32::from_le_bytes(self.bytes[at..at + 4].try_into().unwrap())
    }

    /// Point the four bytes at a position to a target. They end an instruction.
    pub(super) fn patch(&mut self, position: usize, target: usize) {
        let at = self.bytes.len() - position;
        let delta = (position - 4).wrapping_sub(target);
        self.bytes[at..at + 4].copy_from_slice(&delta.to_le_bytes()[..4]);
    }

    pub(crate) fn written(&mut self) -> &mut [u8] {
        &mut self.bytes[self.start..]
    }
}

impl Code {
    /// A value's home as an operand.
    pub(super) fn rm(&self, loc: Loc) -> Rm {
        match loc {
            Loc::Reg(r) | Loc::Double(r) => Rm::Reg(r),
            Loc::Slot(n) => Rm::Mem(RBP, n),
            Loc::Num(n) => Rm::Const(n.into()),
            Loc::Wide(i) => Rm::Const(self.homes.wide[wide(i)]),
            Loc::None => unreachable!("reading a value that has no home"),
        }
    }

    pub(super) fn put<const N: usize>(&mut self, bytes: [u8; N]) {
        self.out.slice(&bytes);
    }

    #[inline]
    pub(super) fn op(&mut self, opcode: u16, reg: u8, rm: Rm) {
        self.sized(QUAD, opcode, reg, rm);
    }

    /// An operation on 64 bits if `rex` is `QUAD`, or on 32 bits with `HALF`,
    /// which clears the other half of the register.
    #[inline]
    pub(super) fn sized(&mut self, rex: u8, opcode: u16, reg: u8, rm: Rm) {
        if let Rm::Reg(r) = rm
            && let Ok(opcode) = u8::try_from(opcode)
        {
            let (rex, modrm) = (rex | reg >> 3 << 2 | r >> 3, 0xc0 | (reg & 7) << 3 | r & 7);
            let word = u32::from_le_bytes([rex, opcode, modrm, 0]);
            return self.out.word(word.into(), 3);
        }
        self.encode(rex, opcode, reg, rm);
    }

    /// `prefix` is 0x66 for ucomisd and movq and 0xf2 for arithmetic.
    pub(super) fn sse(&mut self, prefix: u8, opcode: u16, reg: u8, rm: Rm) {
        if self.vectors {
            // The older form would wait for the upper halves.
            let [opcode, _] = opcode.to_le_bytes();
            let other = if (0x51..=0x5f).contains(&opcode) {
                reg
            } else {
                0
            };
            return self.avx(false, prefix, (1, opcode), reg, other, rm);
        }
        self.encode(0x40, 0x0f00 | opcode, reg, rm);
        if prefix != 0 {
            self.put([prefix]);
        }
    }

    // Emit the displacement and return the addressing mode for ModR/M.
    fn displacement(&mut self, base: u8, offset: i32) -> u8 {
        if offset == 0 && base & 7 != 5 {
            return 0;
        }
        self.immediate(offset);
        if i8::try_from(offset).is_ok() {
            0x40
        } else {
            0x80
        }
    }

    /// A RIP-relative operand at an offset in the data.
    fn image(&mut self, at: usize) -> (u8, u8, u8) {
        self.out.word(u64::try_from(at).unwrap(), 4);
        self.literals.push(narrow(self.out.position()));
        (5, 0, 0)
    }

    /// The base, the index and the addressing mode, after any displacement.
    pub(super) fn addressing(&mut self, rm: Rm) -> (u8, u8, u8) {
        match rm {
            Rm::Reg(r) => (r, 0, 0xc0),
            Rm::Mem(r, n) => (r, 0, self.displacement(r, n)),
            Rm::Index(r, i, _, n) => (r, i, self.displacement(r, n)),
            Rm::Const(n) => {
                let at = self.data.len();
                self.data.extend(n.to_le_bytes());
                self.image(at)
            }
            Rm::Image(at) => self.image(at),
        }
    }

    /// `encode` for the most common operands in memory, with a single store.
    fn memory(&mut self, rex: u8, opcode: u8, reg: u8, base: u8, offset: i32) {
        let (mut word, mut bits, mode) = if offset == 0 && base & 7 != 5 {
            (0, 0, 0)
        } else if i8::try_from(offset).is_ok() {
            (u64::from(offset.cast_unsigned() & 0xff), 8, 0x40)
        } else {
            (offset.cast_unsigned().into(), 32, 0x80)
        };
        let mut push = |byte: u8| {
            word = word << 8 | u64::from(byte);
            bits += 8;
        };
        let direct = base & 7 != 4;
        if !direct {
            push(0x24);
        }
        push(mode | (reg & 7) << 3 | base & 7);
        push(opcode);
        let rex = rex | reg >> 3 << 2 | base >> 3;
        // Without a prefix, registers 4 to 7 would be the second bytes of others.
        if rex != 0x40 || u16::from(opcode) == STORE_BYTE {
            push(rex);
        }
        self.out.word(word, bits / 8);
    }

    pub(super) fn encode(&mut self, rex: u8, opcode: u16, reg: u8, rm: Rm) {
        if let Rm::Mem(base, offset) = rm
            && let Ok(opcode) = u8::try_from(opcode)
        {
            return self.memory(rex, opcode, reg, base, offset);
        }
        let (base, index, mode) = self.addressing(rm);
        let rex = rex | reg >> 3 << 2 | index >> 3 << 1 | base >> 3;
        let (mut word, mut len) = (0, 0);
        let mut push = |byte: u8| {
            word |= u64::from(byte) << (8 * len);
            len += 1;
        };
        // Without a prefix, registers 4 to 7 would be the second bytes of others.
        if rex != 0x40 || opcode == STORE_BYTE {
            push(rex);
        }
        if opcode > 0xff {
            push(0x0f);
        }
        push(opcode.to_le_bytes()[0]);
        let sib = match rm {
            Rm::Index(_, i, scale, _) => {
                Some(scale.ilog2().to_le_bytes()[0] << 6 | (i & 7) << 3 | base & 7)
            }
            Rm::Mem(4 | 12, _) => Some(0x24),
            _ => None,
        };
        push(mode | (reg & 7) << 3 | if sib.is_some() { 4 } else { base & 7 });
        if let Some(sib) = sib {
            push(sib);
        }
        self.out.word(word, len);
    }

    /// The immediate forms of add 0, or 1, and 4, sub 5, xor 6 and cmp 7.
    pub(super) fn group(&mut self, extension: u8, rm: Rm, n: i32) {
        self.sized_group(QUAD, extension, rm, n);
    }

    pub(super) fn sized_group(&mut self, rex: u8, extension: u8, rm: Rm, n: i32) {
        let short = i8::try_from(n).is_ok();
        if let (true, Rm::Reg(r)) = (short, rm) {
            let [n, ..] = n.to_le_bytes();
            let bytes = [rex | r >> 3, 0x83, 0xc0 | extension << 3 | r & 7, n];
            return self.out.word(u32::from_le_bytes(bytes).into(), 4);
        }
        self.immediate(n);
        self.sized(rex, if short { 0x83 } else { 0x81 }, extension, rm);
    }

    /// One byte if the number fits, or four.
    pub(super) fn immediate(&mut self, n: i32) {
        let len = if i8::try_from(n).is_ok() { 1 } else { 4 };
        self.out.word(u64::from(n.cast_unsigned()), len);
    }

    /// Jump to a position further on, if the condition holds.
    pub(super) fn jump(&mut self, condition: Option<u8>, target: usize) {
        let delta = self.out.position() - target;
        if let Ok(delta @ 0..128) = u8::try_from(delta) {
            self.put([condition.map_or(0xeb, |cc| 0x70 | cc), delta]);
        } else {
            let at = self.back(condition);
            self.out.patch(at, target);
        }
    }

    /// Jump back to code that isn't written yet. Return what to patch.
    pub(super) fn back(&mut self, condition: Option<u8>) -> usize {
        self.put([0; 4]);
        let at = self.out.position();
        match condition {
            Some(cc) => self.put([0x0f, 0x80 | cc]),
            None => self.put([0xe9]),
        }
        at
    }

    /// Leave room below a jump for `repeat_test`.
    pub(super) fn leave_room(&mut self) {
        self.out.slice(&[0xcc; ROOM + 6]);
    }

    /// The function starts here. In place of the jump to it at `back`, repeat the short
    /// code up to its first conditional jump, and jump to the arm that led here if that
    /// goes on. This saves a jump on each step.
    pub(super) fn repeat_test(&mut self, back: usize, test: Test) {
        let start = self.out.position();
        let code = start - test.start;
        let end = self.out.bytes.len();
        // The jump's opcode is one byte before its distance.
        let to = end - (back + 1);
        self.out
            .bytes
            .copy_within(end - start..end - test.start, to);
        // The arm below the test is the rest of the loop, unless the other one starts
        // before this jump.
        let (cc, next, other) = match test.to {
            Some(to) if to > back => (test.cc, to, test.end),
            // Repeat the test if its jump isn't complete yet.
            to => (test.cc ^ 1, test.end, to.unwrap_or(start)),
        };
        let at = to + code;
        self.out.bytes[at..at + 2].copy_from_slice(&[0x0f, 0x80 | cc]);
        self.out.patch(end - at - 2, next);
        self.out.bytes[at + 6] = 0xe9;
        self.out.patch(end - at - 7, other);
    }

    /// Push each general register in a mask, then store the doubles.
    pub(super) fn save(&mut self, registers: u32) {
        self.doubles(STORE_DOUBLE, registers >> 16);
        let mut words = registers & 0xffff;
        while words != 0 {
            let r = words.ilog2();
            self.stack(0x50, u8::try_from(r).unwrap());
            words &= !(1 << r);
        }
    }

    pub(super) fn restore(&mut self, registers: u32) {
        let mut words = registers & 0xffff;
        while words != 0 {
            self.stack(0x58, u8::try_from(words.trailing_zeros()).unwrap());
            words &= words - 1;
        }
        self.doubles(LOAD_DOUBLE, registers >> 16);
    }

    fn doubles(&mut self, opcode: u16, mut registers: u32) {
        if registers == 0 {
            return;
        }
        let size = 8 * registers.count_ones().cast_signed();
        if opcode == LOAD_DOUBLE {
            self.group(0, Rm::Reg(RSP), size);
        }
        let mut offset = 0;
        while registers != 0 {
            let x = u8::try_from(registers.trailing_zeros()).unwrap();
            self.sse(0xf2, opcode, x, Rm::Mem(RSP, offset));
            registers &= registers - 1;
            offset += 8;
        }
        if opcode == STORE_DOUBLE {
            self.group(5, Rm::Reg(RSP), size);
        }
    }

    /// Push 0x50 or pop 0x58.
    pub(super) fn stack(&mut self, opcode: u8, reg: u8) {
        if reg >= 8 {
            self.put([0x41, opcode | reg & 7]);
        } else {
            self.put([opcode | reg]);
        }
    }

    // This can change the flags, so it never goes between a test and its jump.
    pub(super) fn number(&mut self, r: u8, n: i64) {
        if n == 0 {
            self.encode(0x40, 0x33, r, Rm::Reg(r)); // xor
        } else if let Ok(n) = u32::try_from(n) {
            self.put(n.to_le_bytes());
            self.stack(0xb8, r);
        } else if let Ok(n) = i32::try_from(n) {
            self.put(n.to_le_bytes());
            self.op(0xc7, 0, Rm::Reg(r));
        } else {
            self.put(n.to_le_bytes());
            self.put([0x48 | r >> 3, 0xb8 | r & 7]);
        }
    }

    #[inline]
    pub(super) fn copy(&mut self, to: Loc, from: Loc) {
        match (to, from) {
            _ if to == from => {}
            (Loc::Reg(r), Loc::Reg(s)) => self.op(LOAD, r, Rm::Reg(s)),
            _ => self.transfer(to, from),
        }
    }

    /// A copy that reads or writes something other than a general register.
    #[inline(never)]
    fn transfer(&mut self, to: Loc, from: Loc) {
        match (to, from) {
            (Loc::None, _) => {}
            (Loc::Reg(r), Loc::Num(n)) => self.number(r, n.into()),
            (Loc::Reg(r), Loc::Wide(i)) => self.number(r, self.homes.wide[wide(i)]),
            (Loc::Reg(r), Loc::Double(x)) => self.movq(0x7e, x, r),
            (Loc::Reg(r), _) => self.op(LOAD, r, self.rm(from)),
            (_, Loc::Reg(r)) if matches!(to, Loc::Slot(_)) => self.op(STORE, r, self.rm(to)),
            (Loc::Double(x), Loc::Reg(r)) => self.movq(0x6e, x, r),
            (Loc::Double(x), Loc::Double(y)) => self.sse(0, 0x28, x, Rm::Reg(y)),
            (Loc::Double(x), Loc::Num(0)) => self.sse(0, 0x57, x, Rm::Reg(x)),
            (Loc::Double(x), _) => self.sse(0xf2, LOAD_DOUBLE, x, self.rm(from)),
            (_, Loc::Double(x)) => self.sse(0xf2, STORE_DOUBLE, x, self.rm(to)),
            (_, Loc::Num(n)) => {
                self.put(n.to_le_bytes());
                self.op(0xc7, 0, self.rm(to));
            }
            _ => {
                self.encode(0x40, 0x8f, 0, self.rm(to)); // pop
                self.encode(0x40, 0xff, 6, self.rm(from)); // push
            }
        }
    }

    fn movq(&mut self, opcode: u16, x: u8, r: u8) {
        self.op(0x0f00 | opcode, x, Rm::Reg(r));
        self.put([0x66]);
    }
}
