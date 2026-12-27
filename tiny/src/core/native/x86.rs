//! Encode the instructions that the selector uses.
use super::Code;

pub(super) const RAX: u8 = 0;
pub(super) const RBP: u8 = 5;
pub(super) const R14: u8 = 14;
pub(super) const R15: u8 = 15;

/// `mov reg, rm`. The reverse direction is `STORE`.
pub(super) const LOAD: u8 = 0x8b;
pub(super) const STORE: u8 = 0x89;
pub(super) const LEA: u8 = 0x8d;

/// A register or a memory operand. An index has a scale of 1 << n.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Rm {
    Reg(u8),
    Mem(u8, i32),
    Index(u8, u8, u8, i32),
}

pub(super) fn byte(n: i32) -> Option<u8> {
    i8::try_from(n).ok().map(i8::cast_unsigned)
}

impl Code {
    // Everything after the optional prefix: REX, opcode, ModRM, SIB, offset.
    // Append a whole fixed block, then drop the bytes past the instruction.
    #[inline]
    fn encode(&mut self, wide: bool, opcode: &[u8], reg: u8, rm: Rm) {
        let mut bytes = [0u8; 12];
        let mut n = 0;
        let mut put = |b| {
            bytes[n] = b;
            n += 1;
        };
        let (base, index, sib, offset) = match rm {
            Rm::Reg(b) => (b, 0, None, None),
            Rm::Mem(b, at) => (b, 0, (b & 7 == 4).then_some(0x24), Some(at)),
            Rm::Index(b, i, scale, at) => {
                let sib = scale << 6 | (i & 7) << 3 | b & 7;
                (b, i, Some(sib), Some(at))
            }
        };
        let rex = u8::from(wide) << 3 | reg >> 3 << 2 | index >> 3 << 1 | base >> 3;
        if rex != 0 {
            put(0x40 | rex);
        }
        for &b in opcode {
            put(b);
        }
        let low = if sib.is_some() { 4 } else { base & 7 };
        let size = match offset {
            None => 0xc0,
            Some(0) if base & 7 != 5 => 0,
            Some(n) if byte(n).is_some() => 0x40,
            Some(_) => 0x80,
        };
        put(size | (reg & 7) << 3 | low);
        if let Some(sib) = sib {
            put(sib);
        }
        if let Some(at) = offset
            && size != 0
        {
            let len = if size == 0x40 { 1 } else { 4 };
            for b in &at.to_le_bytes()[..len] {
                put(*b);
            }
        }
        let end = self.out.len() + n;
        self.out.extend_from_slice(&bytes);
        self.out.truncate(end);
    }

    pub(super) fn op(&mut self, opcode: u8, reg: u8, rm: Rm) {
        self.encode(true, &[opcode], reg, rm);
    }

    pub(super) fn imul(&mut self, reg: u8, rm: Rm) {
        self.encode(true, &[0x0f, 0xaf], reg, rm);
    }

    /// An operation of the group `add or adc sbb and sub xor cmp`.
    pub(super) fn group(&mut self, op: u8, rm: Rm, n: i32) {
        if let Some(b) = byte(n) {
            self.encode(true, &[0x83], op, rm);
            self.out.push(b);
        } else {
            self.encode(true, &[0x81], op, rm);
            self.out.extend(n.to_le_bytes());
        }
    }

    pub(super) fn imul_const(&mut self, reg: u8, rm: Rm, n: i32) {
        if let Some(b) = byte(n) {
            self.encode(true, &[0x6b], reg, rm);
            self.out.push(b);
        } else {
            self.encode(true, &[0x69], reg, rm);
            self.out.extend(n.to_le_bytes());
        }
    }

    /// 4 shifts left, 5 right and 7 right with the sign.
    pub(super) fn shift(&mut self, op: u8, reg: u8, n: u8) {
        self.encode(true, &[0xc1], op, Rm::Reg(reg));
        self.out.push(n);
    }

    pub(super) fn store_const(&mut self, rm: Rm, n: i32) {
        self.encode(true, &[0xc7], 0, rm);
        self.out.extend(n.to_le_bytes());
    }

    pub(super) fn copy(&mut self, to: u8, from: u8) {
        if to != from {
            self.op(LOAD, to, Rm::Reg(from));
        }
    }

    /// Setting a register to zero changes the flags.
    pub(super) fn number(&mut self, reg: u8, n: i64) {
        if n == 0 {
            self.encode(false, &[0x31], reg, Rm::Reg(reg));
        } else if let Ok(n) = u32::try_from(n) {
            if reg >= 8 {
                self.out.push(0x41);
            }
            self.out.push(0xb8 | (reg & 7));
            self.out.extend(n.to_le_bytes());
        } else if let Ok(n) = i32::try_from(n) {
            self.store_const(Rm::Reg(reg), n);
        } else {
            self.out.extend([0x48 | reg >> 3, 0xb8 | (reg & 7)]);
            self.out.extend(n.to_le_bytes());
        }
    }

    /// 0x50 pushes a register and 0x58 pops it.
    pub(super) fn stack(&mut self, op: u8, reg: u8) {
        if reg >= 8 {
            self.out.push(0x41);
        }
        self.out.push(op | (reg & 7));
    }

    pub(super) fn push_mem(&mut self, rm: Rm) {
        self.encode(false, &[0xff], 6, rm);
    }

    /// A scalar double operation: prefix 0xf2, or 0x66 for `ucomisd`.
    pub(super) fn sse(&mut self, prefix: u8, op: u8, reg: u8, rm: Rm) {
        self.out.push(prefix);
        self.encode(false, &[0x0f, op], reg, rm);
    }

    pub(super) fn sse_copy(&mut self, to: u8, from: u8) {
        if to != from {
            self.encode(false, &[0x0f, 0x28], to, Rm::Reg(from));
        }
    }

    pub(super) fn sse_zero(&mut self, reg: u8) {
        self.encode(false, &[0x0f, 0x57], reg, Rm::Reg(reg));
    }

    /// Convert an integer to a double.
    pub(super) fn cvt(&mut self, xmm: u8, rm: Rm) {
        self.out.push(0xf2);
        self.encode(true, &[0x0f, 0x2a], xmm, rm);
    }

    /// 0x6e moves bits to an XMM register and 0x7e from one.
    pub(super) fn movq(&mut self, op: u8, xmm: u8, rm: Rm) {
        self.out.push(0x66);
        self.encode(true, &[0x0f, op], xmm, rm);
    }

    /// An instruction with an address inside the image. The offset ends it.
    pub(super) fn literal_address(&mut self, prefix: &[u8], reg: u8) {
        self.out.extend(prefix);
        self.out.push(0x05 | (reg & 7) << 3);
        self.out.extend([0; 4]);
    }
}
