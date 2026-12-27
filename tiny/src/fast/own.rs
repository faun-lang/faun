//! Insert reference counting and drop unused code, in one pass from the last
//! block to the first. Each value that points to memory has one owner. The last
//! use moves it, and an earlier use that needs its own reference retains it.
use crate::ssa::{Block, End, Inst, Kind, NONE, Op, Ssa, id, ix};

/// Working state that the next function reuses.
#[derive(Default)]
pub(crate) struct Owner {
    /// For each value, its bit in the live sets, or `NONE`.
    bits: Vec<u32>,
    managed: Vec<u32>,
    used: Vec<bool>,
    /// The live set at the start of each block.
    live: Vec<u64>,
    now: Vec<u64>,
    taken: Vec<u32>,
    /// New code of all blocks, last instruction first, and where each starts.
    code: Vec<Op>,
    starts: Vec<u32>,
    /// Values that die on the way into a block.
    entry: Vec<(u32, u32)>,
}

const fn has(set: &[u64], bit: u32) -> bool {
    set[ix(bit / 64)] >> (bit % 64) & 1 != 0
}

impl Owner {
    pub(crate) fn run(&mut self, f: &mut Ssa) {
        self.number(f);
        let width = self.managed.len().div_ceil(64);
        self.live.clear();
        self.live.resize(width * f.blocks.len(), 0);
        self.used.clear();
        self.used.resize(f.kinds.len(), false);
        self.code.clear();
        self.starts.clear();
        self.starts.resize(f.blocks.len() + 1, 0);
        self.entry.clear();
        for i in (0..f.blocks.len()).rev() {
            self.starts[i + 1] = id(self.code.len());
            self.now.clear();
            self.now.resize(width, 0);
            self.leave(f, width, i);
            for at in f.range(i).rev() {
                self.instruction(f, f.code[at]);
            }
            let block = f.blocks[i];
            let params = if i == 0 { 0..f.arity } else { block.params() };
            for v in params {
                self.define(v);
            }
            self.live[i * width..(i + 1) * width].copy_from_slice(&self.now);
        }
        self.starts[0] = id(self.code.len());
        self.rebuild(f);
    }

    fn number(&mut self, f: &Ssa) {
        self.bits.clear();
        self.managed.clear();
        for (&kind, v) in f.kinds.iter().zip(0..) {
            if kind == Kind::Raw {
                self.bits.push(NONE);
            } else {
                self.bits.push(id(self.managed.len()));
                self.managed.push(v);
            }
        }
    }

    fn mark(&mut self, v: u32) {
        let bit = self.bits[ix(v)];
        self.now[ix(bit / 64)] |= 1 << (bit % 64);
    }

    fn is_live(&self, v: u32) -> bool {
        has(&self.now, self.bits[ix(v)])
    }

    fn managed(&self, v: u32) -> bool {
        self.bits[ix(v)] != NONE
    }

    fn emit(&mut self, inst: Inst) {
        self.code.push((NONE, inst));
    }

    // A definition ends the life of a value. One that nothing uses dies there.
    fn define(&mut self, v: u32) {
        if !self.managed(v) {
            return;
        }
        if self.is_live(v) {
            let bit = self.bits[ix(v)];
            self.now[ix(bit / 64)] &= !(1 << (bit % 64));
        } else {
            self.emit(Inst::Release(v));
        }
    }

    // The code runs backwards, so what is emitted first happens last.
    fn leave(&mut self, f: &Ssa, width: usize, block: usize) {
        match f.blocks[block].end {
            End::Open => unreachable!("every block ends"),
            End::Stop => {}
            End::Return(run) | End::Again(run) | End::Tail(_, run) => {
                self.take(f.args(run));
            }
            End::Jump(to, run) => {
                let to = ix(to) * width;
                self.now.copy_from_slice(&self.live[to..to + width]);
                self.take(f.args(run));
            }
            End::Branch(cond, yes, no) => {
                let (a, b) = (ix(yes) * width, ix(no) * width);
                for i in 0..width {
                    self.now[i] = self.live[a + i] | self.live[b + i];
                }
                for v in [cond.a, cond.b] {
                    self.used[ix(v)] = true;
                    if self.managed(v) {
                        self.mark(v);
                    }
                }
                for (to, base) in [(yes, a), (no, b)] {
                    for i in 0..width {
                        let mut dead = self.now[i] & !self.live[base + i];
                        while dead != 0 {
                            let bit = 64 * i + dead.trailing_zeros() as usize;
                            self.entry.push((to, self.managed[bit]));
                            dead &= dead - 1;
                        }
                    }
                }
            }
        }
    }

    // Each operand needs a reference of its own.
    fn take(&mut self, args: &[u32]) {
        for &v in args.iter().rev() {
            self.used[ix(v)] = true;
            if self.managed(v) {
                if self.is_live(v) {
                    self.emit(Inst::Retain(v));
                }
                self.mark(v);
            }
        }
    }

    fn instruction(&mut self, f: &Ssa, (v, inst): Op) {
        let results = v..v.wrapping_add(Ssa::results(v, inst));
        if Ssa::pure(inst) && results.clone().all(|v| !self.used[ix(v)]) {
            return;
        }
        // A field belongs to its cell until something else needs it.
        let borrowed = matches!(inst, Inst::Load(..) | Inst::Item(..));
        for v in results {
            if borrowed && self.managed(v) && self.is_live(v) {
                self.define(v);
                // The parent may die here, so this comes before its release.
                self.release_inputs(f, inst);
                self.emit(Inst::Retain(v));
                self.code.push((v, inst));
                return;
            }
            self.define(v);
        }
        self.release_inputs(f, inst);
        self.code.push((v, inst));
        let mut taken = std::mem::take(&mut self.taken);
        taken.clear();
        f.inputs(inst, |v, takes| {
            if takes {
                taken.push(v);
            }
        });
        self.take(&taken);
        self.taken = taken;
    }

    // Operands that the instruction only reads can die after it.
    fn release_inputs(&mut self, f: &Ssa, inst: Inst) {
        let mut dead = [NONE; 4];
        let mut count = 0;
        f.inputs(inst, |v, takes| {
            self.used[ix(v)] = true;
            if !takes && self.managed(v) && !self.is_live(v) {
                self.mark(v);
                dead[count] = v;
                count += 1;
            }
        });
        for &v in &dead[..count] {
            self.emit(Inst::Release(v));
        }
    }

    fn rebuild(&mut self, f: &mut Ssa) {
        f.code.clear();
        self.entry.sort_unstable();
        let mut entry = self.entry.iter().peekable();
        for (i, block) in (0..).zip(&mut f.blocks) {
            let block: &mut Block = block;
            block.start = id(f.code.len());
            while let Some(&(_, v)) = entry.next_if(|e| e.0 == i) {
                f.code.push((NONE, Inst::Release(v)));
            }
            let range = ix(self.starts[ix(i) + 1])..ix(self.starts[ix(i)]);
            f.code.extend(self.code[range].iter().rev());
        }
    }
}
