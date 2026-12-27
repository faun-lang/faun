//! Private calling convention: stack arguments, result in rax, argc in r15.
//! Each SSA value has one slot relative to rbp, stable across calls.

use crate::elf::{BASE, HEADERS, headers};
use crate::{Bin, End, Inst, Ssa};

pub(crate) fn emit(functions: &[Ssa], entry: usize) -> Vec<u8> {
    let mut x = Code {
        out: vec![0; HEADERS],
        labels: vec![0; functions.len()],
        links: Vec::new(),
        arity: 0,
    };
    x.out.extend([0x41, 0x5f]); // pop r15
    x.link(0xe8, entry);
    x.out.extend([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
    for (id, f) in functions.iter().enumerate() {
        x.function(id, f);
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
}

impl Code {
    fn link(&mut self, opcode: u8, target: usize) {
        self.out.push(opcode);
        self.links.push((self.out.len(), target));
        self.out.extend([0; 4]);
    }

    // Arguments start above the saved rbp and return address, locals below rbp.
    fn slot(&mut self, opcode: &[u8], value: usize) {
        let offset = if value < self.arity {
            16 + 8 * i32::try_from(value).unwrap()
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

    fn function(&mut self, id: usize, f: &Ssa) {
        self.labels[id] = self.out.len();
        self.arity = f.arity;
        self.out.extend([0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec]); // frame
        self.out
            .extend(&(8 * (f.values - f.arity)).to_le_bytes()[..4]);
        let start = self.labels.len();
        let returns = tail_positions(f);
        'blocks: for (index, block) in f.blocks.iter().enumerate() {
            self.labels.push(self.out.len());
            let operand = block.end.operand();
            let in_rax = block.code.last().is_some_and(|(v, _)| *v == operand);
            for (value, inst) in &block.code {
                let last = in_rax && *value == operand;
                match inst {
                    Inst::Num(n) => {
                        self.out.extend([0x48, 0xb8]);
                        self.out.extend(n.to_le_bytes());
                    }
                    Inst::Argc => self.out.extend([0x4c, 0x89, 0xf8]),
                    Inst::Binary(op, a, b) => self.binary(*op, *a, *b),
                    Inst::Call(fun, args) => {
                        let tail = returns[index] && last && args.len() <= f.arity;
                        self.call(*fun, args, tail, (*fun == id).then_some(start));
                        if tail {
                            continue 'blocks;
                        }
                    }
                }
                if !last || !returns[index] {
                    self.slot(&[0x89], *value);
                }
            }
            if !in_rax {
                self.slot(&[0x8b], operand);
            }
            self.end(f, index, start, returns[index]);
        }
    }

    fn end(&mut self, f: &Ssa, index: usize, start: usize, returns: bool) {
        match f.blocks[index].end {
            End::Branch(_, yes, no) => {
                self.out.extend([0x48, 0x85, 0xc0, 0x0f]); // test rax, rax
                self.link(0x84, start + no);
                if yes != index + 1 {
                    self.link(0xe9, start + yes);
                }
            }
            End::Jump(target, _) if !returns => {
                self.slot(&[0x89], f.blocks[target].param.unwrap());
                self.link(0xe9, start + target);
            }
            _ => self.out.extend([0xc9, 0xc3]), // leave, ret
        }
    }

    fn call(&mut self, fun: usize, args: &[usize], tail: bool, restart: Option<usize>) {
        for &arg in args.iter().rev() {
            self.slot(&[0x8b], arg);
            self.out.push(0x50);
        }
        if tail {
            // Push every argument before overwriting any parameter.
            for i in 0..args.len() {
                self.out.push(0x58);
                self.slot(&[0x89], i);
            }
            if restart.is_none() {
                self.out.push(0xc9); // leave
            }
            self.link(0xe9, restart.unwrap_or(fun));
        } else {
            self.link(0xe8, fun);
            self.out.extend([0x48, 0x81, 0xc4]); // discard arguments
            self.out.extend(&(8 * args.len()).to_le_bytes()[..4]);
        }
    }

    fn binary(&mut self, op: Bin, a: usize, b: usize) {
        self.slot(&[0x8b], a);
        let condition = match op {
            Bin::Add => return self.slot(&[0x03], b),
            Bin::Sub => return self.slot(&[0x2b], b),
            Bin::Mul => return self.slot(&[0x0f, 0xaf], b),
            Bin::Eq => 0x94,
            Bin::Ne => 0x95,
            Bin::Lt => 0x9c,
            Bin::Le => 0x9e,
            Bin::Gt => 0x9f,
            Bin::Ge => 0x9d,
        };
        self.slot(&[0x3b], b); // cmp rax, b
        self.out.extend([0x0f, condition, 0xc0, 0x0f, 0xb6, 0xc0]); // setcc al, movzx eax, al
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
