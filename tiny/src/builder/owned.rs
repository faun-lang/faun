//! Count references to recursive values once every type is known.
//!
//! A parameter, a call and a constructor each own what they define. A
//! constructor, a call, a jump or a return takes the reference of its
//! operand. Walking backwards, a use of a value that is still needed later
//! gets a copy, and a value that nothing needs is released.

use super::{Block, End, Inst, Repr, Ssa, Val, narrow, wide};

pub(super) type Edits = Vec<(usize, Inst)>;

#[derive(Clone, Copy, Default)]
struct Plan {
    live: u64,
    dead: u64,
    start: usize,
}

pub(super) fn insert(ssa: &mut Ssa, edits: &mut Edits) {
    // References to different values are independent. Take 64 at a time.
    for base in (0..ssa.repr.len()).step_by(64) {
        let end = ssa.repr.len().min(base + 64);
        let types = ssa.repr[base..end].iter().rev();
        let owned = types.fold(0, |bits, &t| bits << 1 | u64::from(t == Repr::TREE));
        if owned != 0 {
            Window { base, owned }.insert(ssa, edits);
        }
    }
}

#[derive(Clone, Copy)]
struct Window {
    base: usize,
    owned: u64,
}

impl Window {
    fn insert(self, ssa: &mut Ssa, edits: &mut Edits) {
        let mut local = [Plan::default(); 8];
        let mut spill;
        let plan = if ssa.blocks.len() <= local.len() {
            &mut local[..]
        } else {
            spill = vec![Plan::default(); ssa.blocks.len()];
            &mut spill[..]
        };
        for (i, block) in ssa.blocks.iter().enumerate().rev() {
            plan[i].start = edits.len();
            let mut live = match block.end {
                End::Branch(test, yes, no) => {
                    let (a, b) = (plan[yes.index()].live, plan[no.index()].live);
                    // A tree is its own test. It is empty in the second arm.
                    let tested = self.bit(test);
                    let all = a | b | tested;
                    plan[yes.index()].dead = all & !a;
                    plan[no.index()].dead = all & !b & !tested;
                    all
                }
                End::Return(_) => 0,
                End::Jump(to, _) if to.index() > i => plan[to.index()].live,
                End::Jump(header, _) => self.repeated(ssa, header.index(), i, plan),
            };
            if let End::Return(args) | End::Jump(_, args) = block.end {
                self.consume(edits, wide(block.code.end), &mut live, ssa.args(args));
            }
            self.instructions(ssa, block, edits, &mut live);
            let params = block.params().fold(0, |bits, v| bits | self.bit(v));
            let dead = params & !live;
            plan[i].live = live & !params;
            match block.end {
                // The back end needs a loop header to contain only its test.
                End::Branch(_, yes, no) if i != 0 => {
                    plan[yes.index()].dead |= dead;
                    plan[no.index()].dead |= dead;
                }
                _ => plan[i].dead = dead,
            }
        }
        self.rebuild(ssa, edits, plan);
    }

    fn rebuild(self, ssa: &mut Ssa, edits: &mut Edits, plan: &[Plan]) {
        // Write each changed block once. Walking the edits backwards restores source order.
        for (block, p) in ssa.blocks.iter_mut().zip(plan) {
            if p.dead == 0 && p.start == edits.len() {
                continue;
            }
            let first = ssa.code.len();
            self.release(edits, wide(block.code.start), p.dead);
            let mut from = wide(block.code.start);
            while edits.len() > p.start {
                let (at, inst) = edits.pop().unwrap();
                ssa.code.extend_from_within(from..at);
                ssa.code.push((Val::NONE, inst));
                from = at;
            }
            ssa.code.extend_from_within(from..wide(block.code.end));
            block.code = narrow(first)..narrow(ssa.code.len());
        }
    }

    fn instructions(self, ssa: &Ssa, block: &Block, edits: &mut Edits, live: &mut u64) {
        for j in block.range().rev() {
            let (value, inst) = ssa.code[j];
            match inst {
                // The fields belong to the node until it is recycled.
                Inst::Field(..) => continue,
                Inst::Recycle(node) => {
                    let fields = ssa.code[wide(block.code.start)..j].iter().rev();
                    let children = fields
                        .take_while(|c| matches!(c.1, Inst::Field(..)))
                        .fold(0, |bits, c| bits | self.bit(c.0));
                    self.release(edits, j + 1, children & !*live);
                    *live &= !children;
                    self.consume(edits, j, live, &[node]);
                    continue;
                }
                _ => (),
            }
            let result = self.bit(value);
            if result & !*live != 0 {
                // The second result of a call must come right after it.
                let second = matches!(ssa.code.get(j + 1), Some((_, Inst::Second)));
                self.release(edits, j + 1 + usize::from(second), result);
            }
            *live &= !result;
            if let Inst::Alloc(args, _) | Inst::Call(_, args) | Inst::Host(_, args) = inst {
                self.consume(edits, j, live, ssa.args(args));
            }
        }
    }

    /// What the edge back from block `last` keeps for the next iteration:
    /// everything from outside that the loop uses or that is needed after it.
    fn repeated(self, ssa: &Ssa, header: usize, last: usize, plan: &[Plan]) -> u64 {
        let End::Branch(_, _, done) = ssa.blocks[header].end else {
            unreachable!("a loop starts with its test")
        };
        let mut used = plan[done.index()].live;
        let mut mark = |v| used |= self.bit(v);
        for block in &ssa.blocks[header..=last] {
            for (_, inst) in &ssa.code[block.range()] {
                inst.inputs(&ssa.operands, &mut mark);
            }
            match block.end {
                End::Branch(test, ..) => mark(test),
                End::Jump(_, args) | End::Return(args) => {
                    ssa.args(args).iter().copied().for_each(&mut mark);
                }
            }
        }
        // Values are numbered in order, so the loop's own come later.
        let outside = wide(ssa.blocks[header].params.start).saturating_sub(self.base);
        if outside < 64 {
            used &= (1 << outside) - 1;
        }
        used
    }

    #[inline]
    fn bit(self, value: Val) -> u64 {
        let index = value.index().wrapping_sub(self.base);
        if index < 64 {
            (1 << index) & self.owned
        } else {
            0
        }
    }

    // The final use on each path takes the reference. Earlier uses need a copy.
    fn consume(self, edits: &mut Edits, at: usize, live: &mut u64, args: &[Val]) {
        for &value in args {
            let mask = self.bit(value);
            if *live & mask != 0 {
                edits.push((at, Inst::Retain(value)));
            }
            *live |= mask;
        }
    }

    fn release(self, edits: &mut Edits, at: usize, mut dead: u64) {
        while dead != 0 {
            let value = Val::new(self.base + wide(dead.trailing_zeros()));
            edits.push((at, Inst::Release(value)));
            dead &= dead - 1;
        }
    }
}
