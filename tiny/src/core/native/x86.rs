//! Encode x86-64 instructions on 64-bit registers, slots and doubles.
//! Code is written from its end to its start, so each function here puts an
//! instruction before those already written. A position is a distance from the end.
use super::{Code, homes::Loc, narrow, wide};

pub(super) const RAX: u8 = 0;
pub(super) const RSP: u8 = 4;
pub(super) const RBP: u8 = 5;
pub(super) const R14: u8 = 14;
pub(super) const R15: u8 = 15;
pub(super) const LOAD: u16 = 0x8b;
pub(super) const STORE: u16 = 0x89;
pub(super) const LEA: u16 = 0x8d;
pub(super) const LOAD_DOUBLE: u16 = 0x10;
pub(super) const STORE_DOUBLE: u16 = 0x11;

/// The operand that can be a register or memory.
#[derive(Clone, Copy)]
pub(super) enum Rm {
    Reg(u8),
    Mem(u8, i32),
    /// Base, index, scale as a power of two, offset.
    Index(u8, u8, u8, i32),
    /// A constant in the image.
    Const(i64),
    /// Data in the image. The caller records what the last four bytes refer to.
    Image,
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

    pub(super) const fn position(&self) -> usize {
        self.bytes.len() - self.start
    }

    /// Drop everything before a position.
    pub(super) const fn rewind(&mut self, position: usize) {
        self.start = self.bytes.len() - position;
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
            Loc::Reg(r) | Loc::Xmm(r) => Rm::Reg(r),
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
        if let Rm::Reg(r) = rm
            && let Ok(opcode) = u8::try_from(opcode)
        {
            let (rex, modrm) = (0x48 | reg >> 3 << 2 | r >> 3, 0xc0 | (reg & 7) << 3 | r & 7);
            let word = u32::from_le_bytes([rex, opcode, modrm, 0]);
            return self.out.word(word.into(), 3);
        }
        self.encode(0x48, opcode, reg, rm);
    }

    /// `prefix` is 0x66 for ucomisd and movq and 0xf2 for arithmetic.
    pub(super) fn sse(&mut self, prefix: u8, opcode: u16, reg: u8, rm: Rm) {
        self.encode(0x40, 0x0f00 | opcode, reg, rm);
        self.put([prefix]);
    }

    pub(super) fn encode(&mut self, rex: u8, opcode: u16, reg: u8, rm: Rm) {
        let (base, index, mut mode, offset) = match rm {
            Rm::Reg(r) => (r, 0, 0xc0, 0),
            Rm::Mem(r, n) => (r, 0, 0, n),
            Rm::Index(r, i, _, n) => (r, i, 0, n),
            Rm::Const(_) | Rm::Image => (5, 0, 0, 0),
        };
        match rm {
            Rm::Reg(_) => {}
            Rm::Const(_) | Rm::Image => {
                self.out.word(u64::try_from(self.data.len()).unwrap(), 4);
                self.literals.push(narrow(self.out.position()));
                if let Rm::Const(n) = rm {
                    self.data.extend(n.to_le_bytes());
                }
            }
            Rm::Mem(..) | Rm::Index(..) => {
                if offset != 0 || base & 7 == 5 {
                    let short = i8::try_from(offset).is_ok();
                    mode = if short { 0x40 } else { 0x80 };
                    self.immediate(offset);
                }
            }
        }
        let rex = rex | reg >> 3 << 2 | index >> 3 << 1 | base >> 3;
        let (mut word, mut len) = (0, 0);
        let mut push = |byte: u8| {
            word |= u64::from(byte) << (8 * len);
            len += 1;
        };
        if rex != 0x40 {
            push(rex);
        }
        if opcode > 0xff {
            push(0x0f);
        }
        push(opcode.to_le_bytes()[0]);
        let sib = match rm {
            Rm::Index(_, i, scale, _) => Some(scale << 6 | (i & 7) << 3 | base & 7),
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
        let short = i8::try_from(n).is_ok();
        if let (true, Rm::Reg(r)) = (short, rm) {
            let [n, ..] = n.to_le_bytes();
            let bytes = [0x48 | r >> 3, 0x83, 0xc0 | extension << 3 | r & 7, n];
            return self.out.word(u32::from_le_bytes(bytes).into(), 4);
        }
        self.immediate(n);
        self.op(if short { 0x83 } else { 0x81 }, extension, rm);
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

    // This leaves the flags alone.
    pub(super) fn number(&mut self, r: u8, n: i64) {
        if let Ok(n) = u32::try_from(n) {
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
            (Loc::Reg(to), Loc::Reg(from)) if to == from => {}
            (Loc::Reg(to), Loc::Reg(from)) => self.op(LOAD, to, Rm::Reg(from)),
            _ => self.transfer(to, from),
        }
    }

    // Copies other than those between general registers.
    fn transfer(&mut self, to: Loc, from: Loc) {
        if to == from {
            return;
        }
        match (to, from) {
            (Loc::None, _) => {}
            (Loc::Reg(r), Loc::Num(n)) => self.number(r, n.into()),
            (Loc::Reg(r), Loc::Wide(i)) => self.number(r, self.homes.wide[wide(i)]),
            (Loc::Reg(r), Loc::Xmm(x)) => self.movq(0x7e, x, r),
            (Loc::Reg(r), _) => self.op(LOAD, r, self.rm(from)),
            (_, Loc::Reg(r)) if matches!(to, Loc::Slot(_)) => self.op(STORE, r, self.rm(to)),
            (Loc::Xmm(x), Loc::Reg(r)) => self.movq(0x6e, x, r),
            (Loc::Xmm(x), Loc::Xmm(y)) => self.encode(0x40, 0x0f28, x, Rm::Reg(y)),
            (Loc::Xmm(x), Loc::Num(0)) => self.encode(0x40, 0x0f57, x, Rm::Reg(x)),
            (Loc::Xmm(x), _) => self.sse(0xf2, LOAD_DOUBLE, x, self.rm(from)),
            (_, Loc::Xmm(x)) => self.sse(0xf2, STORE_DOUBLE, x, self.rm(to)),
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

    /// Add a copy to those that `shuffle` carries out together.
    #[inline]
    pub(super) fn queue(&mut self, to: Loc, from: Loc) {
        if to != from && to != Loc::None {
            self.moves.push((to, from));
        }
    }

    /// Carry out the queued copies as if they all happened at once.
    #[inline]
    pub(super) fn shuffle(&mut self) {
        match self.moves[..] {
            [] => {}
            [(to, from)] => {
                self.moves.clear();
                self.copy(to, from);
            }
            _ => self.order(),
        }
    }

    // Move the copies to `moves[..done]` in the order they run.
    fn order(&mut self) {
        let mut moves = std::mem::take(&mut self.moves);
        let mut done = 0;
        while done < moves.len() {
            let left = &mut moves[done..];
            let ready = (0..left.len()).find(|&i| left.iter().all(|m| m.1 != left[i].0));
            if let Some(i) = ready {
                left.swap(0, i);
            } else {
                // Only cycles are left. Hold one value in r14.
                let held = left[0].1;
                for m in left {
                    if m.1 == held {
                        m.1 = Loc::Reg(R14);
                    }
                }
                moves.insert(done, (Loc::Reg(R14), held));
            }
            done += 1;
        }
        for &(to, from) in moves.iter().rev() {
            self.copy(to, from);
        }
        moves.clear();
        self.moves = moves;
    }
}
