//! Encode x86-64 instructions.

pub(crate) const RAX: u8 = 0;
pub(crate) const RDX: u8 = 2;
pub(crate) const RSP: u8 = 4;
pub(crate) const R14: u8 = 14;
pub(crate) const R15: u8 = 15;

/// `mov reg, rm`. The reverse direction is `STORE`.
pub(crate) const LOAD: u8 = 0x8b;
pub(crate) const STORE: u8 = 0x89;
pub(crate) const LEA: u8 = 0x8d;

/// A register or a memory operand. An index has a scale of 1 << n.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rm {
    Reg(u8),
    Mem(u8, i32),
    Index(u8, u8, u8, i32),
    /// An address in the first two gigabytes.
    At(u32),
}

pub(crate) fn byte(n: i32) -> Option<u8> {
    i8::try_from(n).ok().map(i8::cast_unsigned)
}

/// Machine code under construction.
#[derive(Default)]
pub(crate) struct Asm {
    pub(crate) out: Vec<u8>,
}

impl Asm {
    // Everything after the optional prefix: REX, opcode, ModRM, SIB, offset.
    // Append a whole fixed block, then drop the bytes past the instruction.
    #[inline]
    fn encode(&mut self, wide: bool, opcode: &[u8], reg: u8, rm: Rm) {
        if let Rm::At(at) = rm {
            let rex = u8::from(wide) << 3 | reg >> 3 << 2;
            if rex != 0 {
                self.out.push(0x40 | rex);
            }
            self.out.extend(opcode);
            self.out.extend([(reg & 7) << 3 | 4, 0x25]);
            self.out.extend(at.to_le_bytes());
            return;
        }
        let mut bytes = [0u8; 12];
        let mut n = 0;
        let mut put = |b| {
            bytes[n] = b;
            n += 1;
        };
        let (base, index, sib, offset) = match rm {
            Rm::Reg(b) => (b, 0, None, None),
            Rm::Mem(b, at) => (b, 0, (b & 7 == 4).then_some(0x24), Some(at)),
            Rm::At(_) => unreachable!("handled above"),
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

    pub(crate) fn op(&mut self, opcode: u8, reg: u8, rm: Rm) {
        self.encode(true, &[opcode], reg, rm);
    }

    pub(crate) fn imul(&mut self, reg: u8, rm: Rm) {
        self.encode(true, &[0x0f, 0xaf], reg, rm);
    }

    /// An operation of the group `add or adc sbb and sub xor cmp`.
    pub(crate) fn group(&mut self, op: u8, rm: Rm, n: i32) {
        if let Some(b) = byte(n) {
            self.encode(true, &[0x83], op, rm);
            self.out.push(b);
        } else {
            self.encode(true, &[0x81], op, rm);
            self.out.extend(n.to_le_bytes());
        }
    }

    pub(crate) fn imul_const(&mut self, reg: u8, rm: Rm, n: i32) {
        if let Some(b) = byte(n) {
            self.encode(true, &[0x6b], reg, rm);
            self.out.push(b);
        } else {
            self.encode(true, &[0x69], reg, rm);
            self.out.extend(n.to_le_bytes());
        }
    }

    /// 4 shifts left, 5 right and 7 right with the sign.
    pub(crate) fn shift(&mut self, op: u8, reg: u8, n: u8) {
        self.encode(true, &[0xc1], op, Rm::Reg(reg));
        self.out.push(n);
    }

    pub(crate) fn store_const(&mut self, rm: Rm, n: i32) {
        self.encode(true, &[0xc7], 0, rm);
        self.out.extend(n.to_le_bytes());
    }

    pub(crate) fn copy(&mut self, to: u8, from: u8) {
        if to != from {
            self.op(LOAD, to, Rm::Reg(from));
        }
    }

    /// Setting a register to zero changes the flags.
    pub(crate) fn number(&mut self, reg: u8, n: i64) {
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
    pub(crate) fn stack(&mut self, op: u8, reg: u8) {
        if reg >= 8 {
            self.out.push(0x41);
        }
        self.out.push(op | (reg & 7));
    }

    /// A scalar double operation: prefix 0xf2, or 0x66 for `ucomisd`.
    pub(crate) fn sse(&mut self, prefix: u8, op: u8, reg: u8, rm: Rm) {
        self.out.push(prefix);
        self.encode(false, &[0x0f, op], reg, rm);
    }

    pub(crate) fn sse_copy(&mut self, to: u8, from: u8) {
        if to != from {
            self.encode(false, &[0x0f, 0x28], to, Rm::Reg(from));
        }
    }

    pub(crate) fn sse_zero(&mut self, reg: u8) {
        self.encode(false, &[0x0f, 0x57], reg, Rm::Reg(reg));
    }

    /// Convert an integer to a double.
    pub(crate) fn cvt(&mut self, xmm: u8, rm: Rm) {
        self.out.push(0xf2);
        self.encode(true, &[0x0f, 0x2a], xmm, rm);
    }

    /// 0x6e moves bits to an XMM register and 0x7e from one.
    pub(crate) fn movq(&mut self, op: u8, xmm: u8, rm: Rm) {
        self.out.push(0x66);
        self.encode(true, &[0x0f, op], xmm, rm);
    }

    pub(crate) fn op32(&mut self, opcode: u8, reg: u8, rm: Rm) {
        self.encode(false, &[opcode], reg, rm);
    }

    /// The same as `group` on the low half.
    pub(crate) fn group32(&mut self, op: u8, rm: Rm, n: i32) {
        if let Some(b) = byte(n) {
            self.encode(false, &[0x83], op, rm);
            self.out.push(b);
        } else {
            self.encode(false, &[0x81], op, rm);
            self.out.extend(n.to_le_bytes());
        }
    }

    /// `inc` with 0 or `dec` with 1.
    pub(crate) fn step32(&mut self, op: u8, rm: Rm) {
        self.encode(false, &[0xff], op, rm);
    }

    /// Load the low 1, 2 or 4 bytes, or all 8, and clear the rest.
    pub(crate) fn load(&mut self, width: u8, reg: u8, rm: Rm) {
        match width {
            1 => self.encode(false, &[0x0f, 0xb6], reg, rm),
            2 => self.encode(false, &[0x0f, 0xb7], reg, rm),
            4 => self.encode(false, &[LOAD], reg, rm),
            _ => self.encode(true, &[LOAD], reg, rm),
        }
    }

    pub(crate) fn store(&mut self, width: u8, reg: u8, rm: Rm) {
        match width {
            1 => {
                // Without a prefix, registers 4 to 7 would be high bytes.
                debug_assert!(!(4..8).contains(&reg), "stored through a scratch register");
                self.encode(false, &[0x88], reg, rm);
            }
            2 => {
                self.out.push(0x66);
                self.encode(false, &[STORE], reg, rm);
            }
            4 => self.encode(false, &[STORE], reg, rm),
            _ => self.encode(true, &[STORE], reg, rm),
        }
    }

    pub(crate) fn cmov(&mut self, cc: u8, reg: u8, rm: Rm) {
        self.encode(true, &[0x0f, 0x40 | cc], reg, rm);
    }

    pub(crate) fn popcnt(&mut self, reg: u8, rm: Rm) {
        self.out.push(0xf3);
        self.encode(true, &[0x0f, 0xb8], reg, rm);
    }

    /// 4 multiplies rax into rdx:rax, and 6 divides rdx:rax.
    pub(crate) fn wide(&mut self, op: u8, rm: Rm) {
        self.encode(true, &[0xf7], op, rm);
    }

    /// `shlx` with prefix 1 and `shrx` with 3, between registers.
    pub(crate) fn shift_by(&mut self, prefix: u8, to: u8, from: u8, count: u8) {
        let rex = 0xe0 ^ (to >> 3 << 7) ^ (from >> 3 << 5) | 2;
        self.out.extend([
            0xc4,
            rex,
            0x80 | (!count & 15) << 3 | prefix,
            0xf7,
            0xc0 | (to & 7) << 3 | from & 7,
        ]);
    }

    /// Clear the top bit.
    pub(crate) fn untag(&mut self, reg: u8) {
        self.encode(true, &[0x0f, 0xba], 6, Rm::Reg(reg));
        self.out.push(63);
    }

    pub(crate) fn clear(&mut self, reg: u8) {
        self.number(reg, 0);
    }
}
