//! Encode x86-64 instructions on 64-bit registers, slots and doubles.
use super::{Code, homes::Loc};

pub(super) const RAX: u8 = 0;
pub(super) const RBP: u8 = 5;
pub(super) const R14: u8 = 14;
pub(super) const R15: u8 = 15;
pub(super) const LOAD: u16 = 0x8b;
pub(super) const STORE: u16 = 0x89;
pub(super) const LEA: u16 = 0x8d;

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

impl Code {
    /// A value's home as an operand.
    pub(super) fn rm(&self, loc: Loc) -> Rm {
        match loc {
            Loc::Reg(r) | Loc::Xmm(r) => Rm::Reg(r),
            Loc::Slot(n) => Rm::Mem(RBP, n),
            Loc::Num(n) => Rm::Const(n.into()),
            Loc::Wide(i) => Rm::Const(self.homes.wide[super::wide(i)]),
            Loc::None => unreachable!("reading a value that has no home"),
        }
    }

    #[inline]
    pub(super) fn op(&mut self, opcode: u16, reg: u8, rm: Rm) {
        if let Rm::Reg(r) = rm
            && let Ok(opcode) = u8::try_from(opcode)
        {
            let (rex, modrm) = (0x48 | reg >> 3 << 2 | r >> 3, 0xc0 | (reg & 7) << 3 | r & 7);
            let word = u32::from_le_bytes([rex, opcode, modrm, 0]);
            return self.bytes(word.into(), 3);
        }
        self.encode(0x48, opcode, reg, rm);
    }

    /// `prefix` is 0x66 for ucomisd and movq and 0xf2 for arithmetic.
    pub(super) fn sse(&mut self, prefix: u8, opcode: u16, reg: u8, rm: Rm) {
        self.out.push(prefix);
        self.encode(0x40, 0x0f00 | opcode, reg, rm);
    }

    /// Append up to eight bytes. A fixed size compiles to a single store.
    fn bytes(&mut self, bytes: u64, len: usize) {
        let end = self.out.len() + len;
        self.out.extend_from_slice(&bytes.to_le_bytes());
        self.out.truncate(end);
    }

    #[inline]
    pub(super) fn encode(&mut self, rex: u8, opcode: u16, reg: u8, rm: Rm) {
        let (base, index, mut mode, offset) = match rm {
            Rm::Reg(r) => (r, 0, 0xc0, 0),
            Rm::Mem(r, n) => (r, 0, 0, n),
            Rm::Index(r, i, _, n) => (r, i, 0, n),
            Rm::Const(_) | Rm::Image => (5, 0, 0, 0),
        };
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
        let mut size = 0;
        if let Rm::Mem(..) | Rm::Index(..) = rm
            && (offset != 0 || base & 7 == 5)
        {
            let short = i8::try_from(offset).is_ok();
            (mode, size) = if short { (0x40, 1) } else { (0x80, 4) };
        }
        push(mode | (reg & 7) << 3 | if sib.is_some() { 4 } else { base & 7 });
        if let Some(sib) = sib {
            push(sib);
        }
        self.bytes(word, len);
        if size != 0 {
            self.bytes(u64::from(offset.cast_unsigned()), size);
        }
        if matches!(rm, Rm::Const(_) | Rm::Image) {
            self.literals.push(self.out.len().try_into().unwrap());
            self.bytes(u64::try_from(self.data.len()).unwrap(), 4);
            if let Rm::Const(n) = rm {
                self.data.extend(n.to_le_bytes());
            }
        }
    }

    /// The immediate forms of add 0, or 1, and 4, sub 5, xor 6 and cmp 7.
    pub(super) fn group(&mut self, extension: u8, rm: Rm, n: i32) {
        let short = i8::try_from(n).is_ok();
        if let (true, Rm::Reg(r)) = (short, rm) {
            let [n, ..] = n.to_le_bytes();
            let bytes = [0x48 | r >> 3, 0x83, 0xc0 | extension << 3 | r & 7, n];
            return self.bytes(u32::from_le_bytes(bytes).into(), 4);
        }
        self.op(if short { 0x83 } else { 0x81 }, extension, rm);
        self.immediate(n);
    }

    pub(super) fn immediate(&mut self, n: i32) {
        let len = if i8::try_from(n).is_ok() { 1 } else { 4 };
        self.bytes(u64::from(n.cast_unsigned()), len);
    }

    /// Push or pop each register in a mask.
    pub(super) fn save(&mut self, mut registers: u32) {
        while registers != 0 {
            self.stack(0x50, u8::try_from(registers.trailing_zeros()).unwrap());
            registers &= registers - 1;
        }
    }

    pub(super) fn restore(&mut self, mut registers: u32) {
        while registers != 0 {
            let r = registers.ilog2();
            self.stack(0x58, u8::try_from(r).unwrap());
            registers &= !(1 << r);
        }
    }

    /// Push 0x50 or pop 0x58.
    pub(super) fn stack(&mut self, opcode: u8, reg: u8) {
        if reg >= 8 {
            self.out.push(0x41);
        }
        self.out.push(opcode | reg & 7);
    }

    // This leaves the flags alone.
    pub(super) fn number(&mut self, r: u8, n: i64) {
        if let Ok(n) = u32::try_from(n) {
            self.stack(0xb8, r);
            self.out.extend(n.to_le_bytes());
        } else if let Ok(n) = i32::try_from(n) {
            self.op(0xc7, 0, Rm::Reg(r));
            self.out.extend(n.to_le_bytes());
        } else {
            self.out.extend([0x48 | r >> 3, 0xb8 | r & 7]);
            self.out.extend(n.to_le_bytes());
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
            (Loc::Reg(r), Loc::Wide(i)) => self.number(r, self.homes.wide[super::wide(i)]),
            (Loc::Reg(r), Loc::Xmm(x)) => self.movq(0x7e, x, r),
            (Loc::Reg(r), _) => self.op(LOAD, r, self.rm(from)),
            (_, Loc::Reg(r)) if matches!(to, Loc::Slot(_)) => self.op(STORE, r, self.rm(to)),
            (Loc::Xmm(x), Loc::Reg(r)) => self.movq(0x6e, x, r),
            (Loc::Xmm(x), Loc::Xmm(y)) => self.encode(0x40, 0x0f28, x, Rm::Reg(y)),
            (Loc::Xmm(x), Loc::Num(0)) => self.encode(0x40, 0x0f57, x, Rm::Reg(x)),
            (Loc::Xmm(x), _) => self.sse(0xf2, 0x10, x, self.rm(from)),
            (_, Loc::Xmm(x)) => self.sse(0xf2, 0x11, x, self.rm(to)),
            (_, Loc::Num(n)) => {
                self.op(0xc7, 0, self.rm(to));
                self.out.extend(n.to_le_bytes());
            }
            _ => {
                self.encode(0x40, 0xff, 6, self.rm(from)); // push
                self.encode(0x40, 0x8f, 0, self.rm(to)); // pop
            }
        }
    }

    fn movq(&mut self, opcode: u16, x: u8, r: u8) {
        self.out.push(0x66);
        self.op(0x0f00 | opcode, x, Rm::Reg(r));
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

    fn order(&mut self) {
        let mut moves = std::mem::take(&mut self.moves);
        while !moves.is_empty() {
            let ready = (0..moves.len()).find(|&i| moves.iter().all(|m| m.1 != moves[i].0));
            if let Some(i) = ready {
                let (to, from) = moves.swap_remove(i);
                self.copy(to, from);
            } else {
                // Only cycles are left. Hold one value in r14.
                let held = moves[0].1;
                self.copy(Loc::Reg(R14), held);
                for m in &mut moves {
                    if m.1 == held {
                        m.1 = Loc::Reg(R14);
                    }
                }
            }
        }
        self.moves = moves;
    }
}
