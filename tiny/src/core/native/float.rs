//! Keep floating intermediates in XMM registers across tail calls in leaf functions.
use super::{Bin, Code, REGS};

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
    pub(super) fn float_params(&mut self, arity: usize) {
        for (i, &arg) in REGS.iter().take(arity).enumerate() {
            if let Some(r) = self.float_reg(i) {
                self.out.extend([0x48, 0x8b, 0xc0 | arg]);
                self.movq(0x6e, r);
            }
        }
    }

    pub(super) fn float_reg(&self, v: usize) -> Option<u8> {
        if self.xmm == 0 || v >= 64 || self.xmm >> v & 1 == 0 {
            return None;
        }
        let r = 2 + (self.xmm & ((1 << v) - 1)).count_ones().to_le_bytes()[0];
        (r < 16).then_some(r)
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
            if left != dst {
                self.sse(0x28, dst, left);
            }
            let right = self.input(b, 1);
            match op {
                Bin::FCompare(code) => {
                    self.sse(0xc2, 0, right);
                    self.out.push(if code > 4 { code - 4 } else { code });
                    self.movq(0x7e, 0);
                    self.out.extend([0x48, 0xf7, 0xd8]);
                    return false;
                }
                Bin::FAdd => self.sse(0x58, dst, right),
                Bin::FSub => self.sse(0x5c, dst, right),
                Bin::FMul => self.sse(0x59, dst, right),
                Bin::FDiv => self.sse(0x5e, dst, right),
                Bin::Sqrt => self.sse(0x51, dst, right),
                _ => unreachable!(),
            }
        }
        if last || dst == 0 {
            self.movq(0x7e, dst);
            return false;
        }
        true
    }
}
