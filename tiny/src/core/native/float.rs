//! Keep floating intermediates in XMM registers across loops and tail calls.
use super::{Bin, Code, Inst, REGS, Ssa, wide};

impl Bin {
    pub(super) fn floating(self) -> bool {
        matches!(
            self,
            Self::FCompare(_)
                | Self::FAdd
                | Self::FSub
                | Self::FMul
                | Self::FDiv
                | Self::Float
                | Self::Sqrt
        )
    }
}

impl Code {
    // Inputs and constants stay live across loops. Reuse the left operand
    // of an arithmetic instruction only when it dies in its defining block.
    pub(super) fn float_params(&mut self, f: &Ssa, mask: u64) {
        self.xmm.resize(f.values, 0);
        let mut registers = 2..16;
        let mut allocate = || registers.next().unwrap_or(0);
        for (i, &arg) in REGS.iter().take(f.arity).enumerate() {
            if mask >> i & 1 != 0 {
                self.xmm[i] = allocate();
                self.out.extend([0x48, 0x8b, 0xc0 | arg]);
                self.movq(0x6e, self.xmm[i]);
            }
        }
        let mut start = f.arity;
        for b in &f.blocks {
            let mut temps = 0u64;
            for &(v, ref inst) in &f.code[b.range()] {
                if v >= f.values {
                    continue;
                }
                // Gaps between instructions are block parameters.
                for p in start..v {
                    if mask >> p & 1 != 0 {
                        self.xmm[p] = allocate();
                    }
                }
                start = v + 1;
                if mask >> v & 1 == 0 {
                    continue;
                }
                self.xmm[v] = match *inst {
                    Inst::Binary(_, a, _) if temps >> a & 1 != 0 && self.shared[wide(a)] == 1 => {
                        self.xmm[wide(a)]
                    }
                    _ => allocate(),
                };
                if let Inst::Num(n) = *inst {
                    if let Some(r) = self.float_reg(v) {
                        self.number(n);
                        self.movq(0x6e, r);
                    }
                } else {
                    temps |= 1 << v;
                }
            }
        }
    }

    pub(super) fn float_reg(&self, v: usize) -> Option<u8> {
        self.xmm.get(v).copied().filter(|&r| r != 0)
    }

    pub(super) fn movq(&mut self, op: u8, r: u8) {
        self.out
            .extend([0x66, 0x48 | (r >> 3) << 2, 0x0f, op, 0xc0 | (r & 7) << 3]);
    }

    pub(super) fn sse(&mut self, op: u8, dst: u8, src: u8) {
        match op {
            0x28 => (),
            0x2e => self.out.push(0x66),
            _ => self.out.push(0xf2),
        }
        if dst >= 8 || src >= 8 {
            self.out.push(0x40 | (dst >> 3) << 2 | src >> 3);
        }
        self.out
            .extend([0x0f, op, 0xc0 | (dst & 7) << 3 | (src & 7)]);
    }

    pub(super) fn input(&mut self, v: usize, temp: u8) -> u8 {
        self.float_reg(v).unwrap_or_else(|| {
            self.slot(0x8b, v);
            self.movq(0x6e, temp);
            temp
        })
    }

    pub(super) fn float(&mut self, op: Bin, a: usize, b: usize, v: usize, last: bool) -> bool {
        let dst = self.float_reg(v).unwrap_or(0);
        if op == Bin::Float {
            self.slot(0x8b, a);
            self.out.extend([0xf2, 0x48, 0x0f, 0x2a, 0xc0]);
            if dst != 0 {
                self.sse(0x28, dst, 0);
            }
        } else {
            let (a, b) = if matches!(op, Bin::FCompare(5 | 6)) {
                (b, a)
            } else {
                (a, b)
            };
            let left = self.input(a, 0);
            let right = self.input(b, 1);
            let opcode = match op {
                Bin::FCompare(_) => 0xc2,
                Bin::FAdd => 0x58,
                Bin::FSub => 0x5c,
                Bin::FMul => 0x59,
                Bin::FDiv => 0x5e,
                Bin::Sqrt => 0x51,
                _ => unreachable!(),
            };
            if left != dst && std::is_x86_feature_detected!("avx") {
                self.out.extend([
                    0xc4,
                    0xe1 ^ (dst >> 3) << 7 ^ (right >> 3) << 5,
                    0x7b ^ (left << 3),
                    opcode,
                    0xc0 | (dst & 7) << 3 | (right & 7),
                ]);
            } else {
                if left != dst {
                    self.sse(0x28, dst, left);
                }
                self.sse(opcode, dst, right);
            }
            if let Bin::FCompare(code) = op {
                self.out.push(if code > 4 { code - 4 } else { code });
                self.movq(0x7e, 0);
                self.out.extend([0x48, 0xf7, 0xd8]);
                return false;
            }
        }
        if last || dst == 0 {
            self.movq(0x7e, dst);
            return false;
        }
        true
    }
}
