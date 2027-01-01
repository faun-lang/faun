//! Several items at a time, in the registers for doubles.
use super::{Bin, Code, RAX, Val, homes::Loc, x86::Rm};
use faun_tiny::ssa::Repr;

const PLAIN: u8 = 1;
const WIDEN: u8 = 2;
const IMMEDIATE: u8 = 3;

impl Code {
    /// An AVX instruction. `map` is the table of opcodes and `other` the second
    /// operand.
    pub(super) fn avx(
        &mut self,
        long: bool,
        prefix: u8,
        (map, opcode): (u8, u8),
        reg: u8,
        other: u8,
        rm: Rm,
    ) {
        let (base, index, mode) = self.addressing(rm);
        let sib = match rm {
            Rm::Index(_, i, scale, _) => {
                Some(scale.ilog2().to_le_bytes()[0] << 6 | (i & 7) << 3 | base & 7)
            }
            Rm::Mem(4 | 12, _) => Some(0x24),
            _ => None,
        };
        if let Some(sib) = sib {
            self.put([sib]);
        }
        let low = if sib.is_some() { 4 } else { base & 7 };
        let prefix = match prefix {
            0x66 => 1,
            0xf3 => 2,
            0xf2 => 3,
            _ => 0,
        };
        let high = !(reg >> 3 << 2 | index >> 3 << 1 | base >> 3) << 5;
        self.put([
            0xc4,
            high | map,
            (!other & 15) << 3 | u8::from(long) << 2 | prefix,
            opcode,
            mode | (reg & 7) << 3 | low,
        ]);
    }

    /// The code after this uses the lower halves alone.
    pub(super) fn end_vectors(&mut self) {
        self.put([0xc5, 0xf8, 0x77]);
    }

    pub(super) fn load_vector(&mut self, v: Val, from: Rm) {
        let home = self.homes.loc(v);
        let to = Self::double(home, 0);
        self.keep_vector(home);
        if self.homes.ty(v) == Repr::SHORTS {
            self.avx(true, 0x66, (WIDEN, 0x30), to, 0, from);
        } else {
            self.avx(true, 0x66, (PLAIN, 0x10), to, 0, from);
        }
    }

    /// Put a result in its slot if it has no register.
    fn keep_vector(&mut self, home: Loc) {
        if let Loc::Slot(_) = home {
            self.avx(true, 0x66, (PLAIN, 0x11), 0, 0, self.rm(home));
        }
    }

    pub(super) fn store_vector(&mut self, v: Val, to: Rm) {
        let home = self.homes.loc(v);
        let x = Self::double(home, 0);
        if self.homes.ty(v) == Repr::SHORTS {
            // Put the bytes of both halves side by side.
            self.avx(false, 0xf3, (PLAIN, 0x7f), 1, 0, to);
            self.avx(false, 0x66, (PLAIN, 0x67), 1, x, Rm::Reg(1));
            self.put([1]);
            self.avx(true, 0x66, (IMMEDIATE, 0x39), x, 0, Rm::Reg(1));
        } else {
            self.avx(true, 0x66, (PLAIN, 0x11), x, 0, to);
        }
        if let Loc::Slot(_) = home {
            self.avx(true, 0x66, (PLAIN, 0x10), 0, 0, self.rm(home));
        }
    }

    /// Arithmetic with a vector in it.
    pub(super) fn wide(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        if !self.homes.vector(v) {
            return self.add_lanes(a, b, v);
        }
        let shorts = self.homes.ty(v) == Repr::SHORTS;
        let [a, b, home] = [a, b, v].map(|v| self.homes.loc(v));
        let out = Self::double(home, 0);
        self.keep_vector(home);
        if shorts {
            return self.shorts(op, a, b, out);
        }
        let opcode = match op {
            Bin::Add => 0x58,
            Bin::Mul => 0x59,
            Bin::Sub => 0x5c,
            Bin::Div => 0x5e,
            _ => {
                let from = Self::double_source(a);
                self.avx(true, 0x66, (WIDEN, 0x19), out, 0, self.rm(from));
                return self.copy(from, a);
            }
        };
        self.avx(
            true,
            0x66,
            (PLAIN, opcode),
            out,
            Self::double(a, 1),
            self.rm(b),
        );
        self.reload(a);
    }

    fn shorts(&mut self, op: Bin, a: Loc, b: Loc, out: u8) {
        let x = Self::double(a, 1);
        let instruction = match op {
            Bin::Shl | Bin::Shr => {
                let Loc::Num(n) = b else {
                    unreachable!("a shift by a constant")
                };
                self.put([n.to_le_bytes()[0]]);
                let kind = if op == Bin::Shl { 6 } else { 2 };
                self.avx(true, 0x66, (PLAIN, 0x71), kind, out, Rm::Reg(x));
                return self.reload(a);
            }
            Bin::Add => (PLAIN, 0xfd),
            Bin::Sub => (PLAIN, 0xd9), // stops at zero
            Bin::Mul => (PLAIN, 0xd5),
            Bin::And => (PLAIN, 0xdb),
            Bin::Or => (PLAIN, 0xeb),
            Bin::Xor => (PLAIN, 0xef),
            Bin::Min => (WIDEN, 0x3a),
            Bin::Max => (WIDEN, 0x3e),
            _ => {
                self.avx(true, 0x66, (WIDEN, 0x79), out, 0, Rm::Reg(0));
                self.avx(false, 0x66, (PLAIN, 0x6e), 0, 0, Rm::Reg(RAX));
                return self.copy(Loc::Reg(RAX), a);
            }
        };
        self.avx(true, 0x66, instruction, out, x, self.rm(b));
        self.reload(a);
    }

    /// Get the first operand from its slot if it has no register.
    fn reload(&mut self, a: Loc) {
        if let Loc::Slot(_) = a {
            self.avx(true, 0x66, (PLAIN, 0x10), 1, 0, self.rm(a));
        }
    }

    /// Add the lanes to a double in order.
    fn add_lanes(&mut self, a: Val, lanes: Val, v: Val) {
        let [a, lanes, home] = [a, lanes, v].map(|v| self.homes.loc(v));
        let sum = if home == lanes {
            1
        } else {
            Self::double(home, 1)
        };
        self.copy(home, Loc::Double(sum));
        if let Loc::Double(x) = lanes {
            self.sse(0xf2, 0x58, sum, Rm::Reg(0));
            self.put([1]);
            self.avx(false, 0x66, (IMMEDIATE, 0x05), 0, 0, Rm::Reg(0));
            self.sse(0xf2, 0x58, sum, Rm::Reg(0));
            self.put([1]);
            self.avx(true, 0x66, (IMMEDIATE, 0x19), x, 0, Rm::Reg(0));
            self.sse(0xf2, 0x58, sum, Rm::Reg(0));
            self.put([1]);
            self.avx(false, 0x66, (IMMEDIATE, 0x05), 0, 0, Rm::Reg(x));
            self.sse(0xf2, 0x58, sum, Rm::Reg(x));
        } else if let Loc::Slot(n) = lanes {
            for k in (0..4).rev() {
                self.sse(0xf2, 0x58, sum, self.rm(Loc::Slot(n + 8 * k)));
            }
        }
        self.copy(Loc::Double(sum), a);
    }
}
