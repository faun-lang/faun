//! Private calling convention: first five arguments in registers, result in rax, argc in r15.
//! Each value gets its own register or frame slot. The caller saves live registers.

use crate::elf::{BASE, HEADERS, headers};
use crate::{Bin, End, Inst, Ssa};

const REGS: [u8; 12] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13, 14];
const ARGS: usize = 5;

pub(crate) fn emit(functions: &[Ssa], entry: usize) -> Vec<u8> {
    let mut x = Code {
        out: vec![0; HEADERS],
        labels: vec![0; functions.len()],
        links: Vec::new(),
        arity: 0,
        frame: false,
        rax: None,
    };
    x.out.extend([0x41, 0x5f]); // pop r15
    x.link(0xe8, entry);
    x.out.extend([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
    for (id, f) in functions.iter().enumerate() {
        let calls = f
            .blocks
            .iter()
            .flat_map(|b| &b.code)
            .filter(|(_, i)| matches!(i, Inst::Call(target, _) if *target == id))
            .count();
        x.function(id, f, 0, if calls <= 2 { 4 } else { 1 });
    }
    for (at, target) in x.links {
        let delta = x.labels[target].wrapping_sub(at + 4);
        x.out[at..at + 4].copy_from_slice(&delta.to_le_bytes()[..4]);
    }
    headers(&mut x.out, BASE + HEADERS);
    x.out
}

struct Code {
    out: Vec<u8>,
    labels: Vec<usize>,
    links: Vec<(usize, usize)>,
    arity: usize,
    frame: bool,
    rax: Option<usize>,
}

impl Code {
    fn link(&mut self, opcode: u8, target: usize) {
        self.out.push(opcode);
        self.links.push((self.out.len(), target));
        self.out.extend([0; 4]);
    }

    fn register(&self, value: usize) -> Option<u8> {
        if value >= ARGS && value < self.arity {
            return None;
        }
        REGS.get(value).copied()
    }

    // Arguments start above the saved rbp and return address, locals below rbp.
    fn slot(&mut self, opcode: &[u8], value: usize) {
        if let Some(r) = self.register(value) {
            self.out.push(0x48 | (r >> 3));
            self.out.extend(opcode);
            self.out.push(0xc0 | (r & 7));
            return;
        }
        let offset = if value < self.arity {
            16 + 8 * i32::try_from(value - ARGS).unwrap()
        } else {
            -8 * i32::try_from(value + 1 - self.arity).unwrap()
        };
        self.out.push(0x48);
        self.out.extend(opcode);
        if let Ok(short) = i8::try_from(offset) {
            self.out.extend([0x45, short.to_le_bytes()[0]]);
        } else {
            self.out.push(0x85);
            self.out.extend(offset.to_le_bytes());
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Instruction selection and lookahead share one pass over the block."
    )]
    // Expand small recursive functions up to four levels before making a call.
    fn function(&mut self, id: usize, f: &Ssa, depth: usize, limit: usize) {
        if depth == 0 {
            self.labels[id] = self.out.len();
        }
        self.arity = f.arity;
        let uses = last_uses(f);
        self.frame = f.arity > ARGS || f.values > REGS.len();
        if self.frame {
            self.out.extend([0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec]); // frame
            self.out
                .extend(&(8 * (f.values - f.arity)).to_le_bytes()[..4]);
        }
        let start = self.labels.len();
        let finish = start + f.blocks.len();
        self.labels.resize(finish + 1, 0);
        let returns = tail_positions(f);
        'blocks: for (index, block) in f.blocks.iter().enumerate() {
            self.labels[start + index] = self.out.len();
            // Both incoming jumps to a join that only returns already return in place.
            if returns[index] && block.code.is_empty() && block.param == Some(block.end.operand()) {
                continue;
            }
            let operand = block.end.operand();
            let in_rax = block.code.last().is_some_and(|(v, _)| *v == operand);
            self.rax = None;
            // Lowering uses each instruction result once. Adjacent instructions
            // can consume an immediate, flags or rax directly.
            let mut immediate = None;
            let mut branch = 0;
            for (i, (value, inst)) in block.code.iter().enumerate() {
                let last = in_rax && *value == operand;
                let next = block.code.get(i + 1).map(|(_, inst)| inst);
                match inst {
                    Inst::Num(n) => {
                        if let Some(Inst::Binary(_, _, b)) = next
                            && *b == *value
                            && let Ok(n) = i32::try_from(*n)
                        {
                            immediate = Some(n);
                            continue;
                        }
                        self.out.extend([0x48, 0xb8]);
                        self.out.extend(n.to_le_bytes());
                    }
                    Inst::Argc => self.out.extend([0x4c, 0x89, 0xf8]),
                    Inst::Binary(op, a, b) => {
                        let cc = self.binary(*op, *a, *b, immediate.take());
                        if cc != 0 {
                            if last && matches!(block.end, End::Branch(..)) {
                                branch = cc ^ 0x11; // setcc to the opposite near jump
                                break;
                            }
                            self.out.extend([0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
                        }
                    }
                    Inst::Call(fun, args) => {
                        let tail = returns[index]
                            && last
                            && args.len() <= f.arity
                            && (depth == 0 || *fun == id);
                        let saved = uses[..(*value).min(REGS.len())]
                            .iter()
                            .enumerate()
                            .filter(|(_, last)| **last > *value)
                            .filter_map(|(v, _)| self.register(v))
                            .collect::<Vec<_>>();
                        let inline = (!tail && !self.frame && *fun == id && depth < limit)
                            .then_some((f, depth + 1, limit));
                        self.call(
                            *fun,
                            args,
                            tail,
                            (*fun == id).then_some(start),
                            &saved,
                            inline,
                        );
                        if tail {
                            continue 'blocks;
                        }
                    }
                }
                self.rax = Some(*value);
                let reuse = matches!(next, Some(Inst::Call(_,args)) if args.first()==Some(value) && args.len()==1)
                    || matches!(next,Some(Inst::Binary(Bin::Add|Bin::Mul,_,b)) if b==value);
                if !reuse && (!last || !returns[index]) {
                    self.slot(&[0x89], *value);
                }
            }
            if !in_rax {
                self.slot(&[0x8b], operand);
            }
            if depth > 0 && returns[index] {
                self.link(0xe9, finish);
            } else {
                self.end(f, index, start, returns[index], branch);
            }
        }
        if self
            .links
            .last()
            .is_some_and(|&(at, target)| target == finish && at + 4 == self.out.len())
        {
            self.links.pop();
            self.out.truncate(self.out.len() - 5);
        }
        self.labels[finish] = self.out.len();
    }

    fn end(&mut self, f: &Ssa, index: usize, start: usize, returns: bool, mut branch: u8) {
        match f.blocks[index].end {
            End::Branch(_, yes, no) => {
                if branch == 0 {
                    self.out.extend([0x48, 0x85, 0xc0]);
                    branch = 0x84;
                }
                self.out.push(0x0f);
                self.link(branch, start + no);
                if yes != index + 1 {
                    self.link(0xe9, start + yes);
                }
            }
            End::Jump(target, _) if !returns => {
                self.slot(&[0x89], f.blocks[target].param.unwrap());
                self.link(0xe9, start + target);
            }
            _ => {
                if self.frame {
                    self.out.push(0xc9);
                }
                self.out.push(0xc3);
            }
        }
    }

    fn save(&mut self, reg: u8, opcode: u8) {
        if reg >= 8 {
            self.out.push(0x41);
        }
        self.out.push(opcode | (reg & 7));
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Argument placement and register restoration follow the calling convention together."
    )]
    fn call(
        &mut self,
        fun: usize,
        args: &[usize],
        tail: bool,
        restart: Option<usize>,
        saved: &[u8],
        inline: Option<(&Ssa, usize, usize)>,
    ) {
        if !tail {
            for &r in saved {
                self.save(r, 0x50);
            }
        }
        if args.len() <= ARGS && args.iter().enumerate().all(|(i, &v)| v >= i) {
            for (i, &arg) in args.iter().enumerate() {
                if arg != i || (i == 0 && self.rax == Some(arg)) {
                    if i != 0 || self.rax != Some(arg) {
                        self.slot(&[0x8b], arg);
                    }
                    self.slot(&[0x89], i);
                }
            }
        } else {
            for &arg in args.iter().rev() {
                self.slot(&[0x8b], arg);
                self.out.push(0x50);
            }
            for i in 0..if tail {
                args.len()
            } else {
                args.len().min(ARGS)
            } {
                self.out.push(0x58);
                self.slot(&[0x89], i);
            }
        }
        if tail {
            if restart.is_none() && self.frame {
                self.out.push(0xc9);
            }
            self.link(0xe9, restart.unwrap_or(fun));
        } else {
            if let Some((body, depth, limit)) = inline {
                self.function(fun, body, depth, limit);
            } else {
                self.link(0xe8, fun);
            }
            if args.len() > ARGS {
                self.out.extend([0x48, 0x81, 0xc4]);
                self.out
                    .extend(&(8 * (args.len() - ARGS)).to_le_bytes()[..4]);
            }
            for &r in saved.iter().rev() {
                self.save(r, 0x58);
            }
        }
    }

    fn binary(&mut self, op: Bin, a: usize, b: usize, imm: Option<i32>) -> u8 {
        let cc = match op {
            Bin::Eq => 0x94,
            Bin::Ne => 0x95,
            Bin::Lt => 0x9c,
            Bin::Le => 0x9e,
            Bin::Gt => 0x9f,
            Bin::Ge => 0x9d,
            _ => 0,
        };
        let flip = self.rax == Some(b) && matches!(op, Bin::Add | Bin::Mul);
        if !flip {
            self.slot(&[0x8b], a);
        }
        if let Some(n) = imm {
            match op {
                Bin::Add => self.out.extend([0x48, 0x05]),
                Bin::Sub => self.out.extend([0x48, 0x2d]),
                Bin::Mul => self.out.extend([0x48, 0x69, 0xc0]),
                _ => self.out.extend([0x48, 0x3d]),
            }
            self.out.extend(n.to_le_bytes());
        } else {
            let code: &[u8] = match op {
                Bin::Add => &[3],
                Bin::Sub => &[0x2b],
                Bin::Mul => &[0x0f, 0xaf],
                _ => &[0x3b],
            };
            self.slot(code, if flip { a } else { b });
        }
        cc
    }
}

impl End {
    const fn operand(&self) -> usize {
        match *self {
            Self::Return(v) | Self::Jump(_, v) | Self::Branch(v, ..) => v,
        }
    }
}

// Joins follow their predecessors, so one reverse pass finds chains of
// empty joins forwarding a tail call's result.
fn tail_positions(f: &Ssa) -> Vec<bool> {
    let mut returns = vec![false; f.blocks.len()];
    for (i, block) in f.blocks.iter().enumerate().rev() {
        returns[i] = match block.end {
            End::Return(_) => true,
            End::Branch(..) => false,
            End::Jump(to, _) => {
                let join = &f.blocks[to];
                returns[to] && join.code.is_empty() && join.param == Some(join.end.operand())
            }
        };
    }
    returns
}

fn last_uses(f: &Ssa) -> [usize; REGS.len()] {
    let mut uses = [0; REGS.len()];
    let mut at = f.arity;
    for block in &f.blocks {
        for &(v, ref inst) in &block.code {
            at = v + 1;
            let mut mark = |id: usize| {
                if id < REGS.len() {
                    uses[id] = v;
                }
            };
            match inst {
                Inst::Binary(_, a, b) => {
                    mark(*a);
                    mark(*b);
                }
                Inst::Call(_, args) => args.iter().copied().for_each(mark),
                _ => {}
            }
        }
        if let Some(last) = uses.get_mut(block.end.operand()) {
            *last = at;
        }
    }
    uses
}
