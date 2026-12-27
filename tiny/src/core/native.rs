//! Private calling convention: first five arguments in registers, results in rax and r14, argc at [r15].
//! Each value gets its own register or frame slot. The caller saves live registers.

mod arith;
mod carry;
mod homes;
mod x86;

use crate::elf::{BASE, HEADERS, headers};
use crate::ssa::{Bin, BlockId, End, Host, Inst, Ssa, Val, fits, narrow, wide};
use homes::{Homes, Loc, argument};
use x86::{LEA, LOAD, R14, R15, RAX, Rm, STORE};

const REGS: [u8; 11] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13];
const ARGS: usize = 5;
const HEAP_WORDS: i32 = 8;

// In an unresolved call the last 256 numbers refer to the tables in host.s and heap.s.
const HOST: usize = 0xffff_ff00;
const HEAP: usize = HOST + 128;

#[derive(Default)]
pub(crate) struct Code {
    out: Vec<u8>,
    constants: Vec<usize>,
    starts: Vec<u32>,
    calls: Vec<u32>,
    labels: Vec<usize>,
    links: Vec<(usize, BlockId)>,
    returns: Vec<bool>,
    homes: Homes,
    moves: Vec<(Loc, Loc)>,
    data: Vec<u8>,
    literals: Vec<u32>,
    frame: bool,
}

fn patch(out: &mut [u8], at: usize, target: usize) {
    let delta = target.wrapping_sub(at + 4);
    out[at..at + 4].copy_from_slice(&delta.to_le_bytes()[..4]);
}

fn word(bytes: &[u8], at: usize) -> usize {
    wide(u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()))
}

fn field(index: usize) -> i32 {
    8 + 8 * i32::try_from(index).unwrap()
}

impl Code {
    pub(crate) fn new() -> Self {
        Self {
            out: vec![0; HEADERS],
            ..Self::default()
        }
    }

    fn startup(&mut self) {
        self.out.extend([0x49, 0x89, 0xe7]); // mov r15,rsp
        for _ in 0..HEAP_WORDS {
            self.out.extend([0x6a, 0]); // heap state below argc
        }
        // A constant is emitted after the constants it reads.
        for id in std::mem::take(&mut self.constants) {
            self.external(0xe8, id);
            self.out.push(0x50); // push rax
            self.external(0xe8, HOST + Host::Freeze as usize);
        }
        self.external(0xe8, 0);
        // A nonzero live node count at exit is a compiler bug.
        self.out
            .extend([0x49, 0x83, 0x7f, 0xe0, 0, 0x74, 2, 0x0f, 0x0b]);
        self.out.extend([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
    }

    // Resolve local branches now. Calls can refer to functions whose
    // signatures are known but whose bodies are still being checked.
    pub(crate) fn push(&mut self, id: usize, f: &Ssa) {
        if self.starts.len() <= id {
            self.starts.resize(id + 1, 0);
        }
        if f.constant {
            self.constants.push(id);
        }
        self.starts[id] = narrow(self.out.len());
        if f.arity() == 1 && self.carry(id, f).is_some() {
            return;
        }
        self.returns.resize(f.blocks.len(), false);
        self.homes.assign(f, &mut self.returns);
        self.function(id, f);
        for (at, target) in self.links.drain(..) {
            patch(&mut self.out, at, self.labels[target.index()]);
        }
        self.labels.clear();
    }

    pub(crate) const fn count(&self) -> usize {
        self.starts.len()
    }

    pub(crate) fn finish(mut self) -> Vec<u8> {
        const HOST_CODE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/host.bin"));
        const HEAP_CODE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/heap.bin"));
        let entry = self.out.len();
        self.startup();
        fits(self.out.len());
        let mut host = None;
        let mut heap = None;
        for at in self.calls {
            let at = wide(at);
            let target = word(&self.out, at);
            let address = if target < HOST {
                wide(self.starts[target])
            } else {
                let (pos, code, first, skip) = if target < HEAP {
                    (&mut host, HOST_CODE, HOST, 0)
                } else {
                    (&mut heap, HEAP_CODE, HEAP, 16)
                };
                let base = pos.get_or_insert_with(|| {
                    let start = self.out.len() - skip;
                    self.out.extend_from_slice(&code[skip..]);
                    start
                });
                *base + word(code, 4 * (target - first))
            };
            patch(&mut self.out, at, address);
        }
        // Keep literal lists in the read-only image. Each LEA points to the
        // length word, so passing a list takes one register.
        for at in self.literals {
            let at = wide(at);
            let target = self.out.len() + word(&self.out, at);
            patch(&mut self.out, at, target);
        }
        self.out.extend(self.data);
        headers(&mut self.out, BASE + entry);
        self.out
    }

    fn alloc(&mut self, fields: &[Val], mask: u8, v: Val) {
        self.external(0xe8, HEAP);
        self.op(0xc7, 0, Rm::Mem(RAX, 0)); // one reference
        self.out.extend([1, 0, 0, 0, 0xc6, 0x40, 4, mask]);
        for (i, &x) in fields.iter().enumerate() {
            let r = self.input(x, R14);
            self.op(STORE, r, Rm::Mem(RAX, field(i)));
        }
        self.give(v, RAX);
    }

    fn external(&mut self, opcode: u8, target: usize) {
        // Store an unresolved target directly in the displacement until patching.
        let at = self.out.len() + 1;
        let delta = match self.starts.get(target) {
            Some(&start) if start != 0 => wide(start).wrapping_sub(at + 4),
            _ => {
                self.calls.push(narrow(at));
                target
            }
        };
        let [a, b, c, d, ..] = delta.to_le_bytes();
        self.out.extend([opcode, a, b, c, d]);
    }

    fn link(&mut self, opcode: u8, target: BlockId) {
        self.links.push((self.out.len() + 1, target));
        self.out.extend([opcode, 0, 0, 0, 0]);
    }

    // Read memory into a value's home.
    fn load(&mut self, v: Val, from: Rm) {
        if let Loc::Xmm(x) = self.homes.loc(v) {
            return self.sse(0xf2, 0x10, x, from);
        }
        let r = self.output(v);
        self.op(LOAD, r, from);
        self.give(v, r);
    }

    // The address of an item. Items follow the length word.
    fn item(&mut self, list: Val, index: Val) -> Rm {
        let list = self.input(list, RAX);
        if let Loc::Num(n @ 0..1024) = self.homes.loc(index) {
            return Rm::Mem(list, 8 + 8 * n);
        }
        Rm::Index(list, self.input(index, R14), 3, 8)
    }

    fn store(&mut self, list: Val, index: Val, item: Val) {
        let mut to = self.item(list, index);
        let r = match self.homes.loc(item) {
            Loc::Xmm(x) => return self.sse(0xf2, 0x11, x, to),
            Loc::Reg(r) => r,
            _ => {
                self.op(LEA, R14, to);
                to = Rm::Mem(R14, 0);
                self.input(item, RAX)
            }
        };
        self.op(STORE, r, to);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Instruction selection and lookahead share one pass over the block."
    )]
    fn function(&mut self, id: usize, f: &Ssa) {
        let entry = &f.blocks[0];
        self.frame = entry.params.len() > ARGS || self.homes.frame != 0;
        if self.frame {
            self.out.extend([0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp,rsp
            if self.homes.frame != 0 {
                self.group(5, Rm::Reg(4), self.homes.frame);
            }
        }
        for (i, v) in entry.params().enumerate() {
            self.queue(self.homes.loc(v), argument(i));
        }
        self.shuffle();
        self.labels.resize(f.blocks.len(), 0);

        'blocks: for (index, block) in f.blocks.iter().enumerate() {
            let returns = self.returns[index];
            let code = &f.code[block.range()];
            self.labels[index] = self.out.len();
            // An empty join forwarding its input was bypassed by destination().
            // An empty filter rejection already holds the right accumulator.
            if index > 0
                && f.forwards(block)
                && !matches!(block.end, End::Jump(to, _) if to.index() < index)
            {
                continue;
            }
            let results = match block.end {
                End::Return(args) | End::Jump(_, args) if returns => f.args(args),
                _ => &[],
            };
            // A branch can use the flags directly when nothing else needs them.
            let mut branch = None;
            for (i, &(value, inst)) in code.iter().enumerate() {
                match inst {
                    Inst::Num(_) => {} // each use has the constant
                    Inst::Retain(v) | Inst::Release(v) | Inst::Recycle(v) => {
                        self.copy(Loc::Reg(RAX), self.homes.loc(v));
                        self.external(0xe8, HEAP + inst.operation());
                    }
                    Inst::Store(list, index, item) => {
                        self.store(list, index, item);
                    }
                    Inst::Call(_, args) | Inst::Host(_, args) => {
                        let target = match inst {
                            Inst::Call(fun, _) => fun.index(),
                            Inst::Host(routine, _) => HOST + routine as usize,
                            _ => unreachable!(),
                        };
                        let args = f.args(args);
                        let mut rest = code[i + 1..]
                            .iter()
                            .filter(|c| !matches!(c.1, Inst::Num(_)));
                        let tail = args.len() <= entry.params.len()
                            && match (results, rest.next()) {
                                (&[a], None) => a == value,
                                (&[a, b], Some(&(v, Inst::Second))) => a == value && b == v,
                                _ => false,
                            }
                            && rest.next().is_none();
                        self.call(
                            target,
                            args,
                            tail,
                            target == id,
                            if tail { 0 } else { self.homes.live(value) },
                        );
                        if tail {
                            continue 'blocks;
                        }
                        self.give(value, RAX);
                    }
                    // Every other instruction only computes its value.
                    _ if self.homes.uses(value) == 0 => {}
                    Inst::Second => self.give(value, R14),
                    Inst::Global(slot) => {
                        let offset = -8 * (HEAP_WORDS + i32::from(slot));
                        self.load(value, Rm::Mem(R15, offset));
                    }
                    Inst::Argc => self.load(value, Rm::Mem(R15, 0)),
                    Inst::Field(base, index) => {
                        let base = self.input(base, RAX);
                        self.load(value, Rm::Mem(base, field(wide(index))));
                    }
                    Inst::Alloc(fields, mask) => self.alloc(f.args(fields), mask, value),
                    Inst::Literal(first, end) => {
                        let r = self.output(value);
                        self.data.extend((-1i64).to_le_bytes()); // read-only list
                        self.op(LEA, r, Rm::Image);
                        let words = &f.literals[wide(first)..wide(end)];
                        self.data.extend(words.len().to_le_bytes());
                        for word in words {
                            self.data.extend(word.to_le_bytes());
                        }
                        self.give(value, r);
                    }
                    Inst::Length(list) => {
                        let list = self.input(list, RAX);
                        self.load(value, Rm::Mem(list, 0));
                    }
                    Inst::Read(list, index) => {
                        let from = self.item(list, index);
                        self.load(value, from);
                    }
                    Inst::Binary(op, a, b) => {
                        if i + 1 == code.len()
                            && matches!(block.end, End::Branch(v, ..) if v == value)
                            && self.homes.uses(value) == 1
                            && op.condition().is_some()
                        {
                            branch = Some(self.compare(op, a, b));
                            break;
                        }
                        match op {
                            _ if op.floating() => self.float(op, a, b, value),
                            Bin::Shl | Bin::Shr => self.shift(op, a, b, value),
                            Bin::Div | Bin::Rem | Bin::UDiv | Bin::URem => {
                                // Adjacent / and % need only one divide.
                                let ready = i > 0
                                    && self.homes.uses(code[i - 1].0) != 0
                                    && matches!(code[i - 1].1, Inst::Binary(prev, x, y)
                                        if (x, y) == (a, b) && matches!((prev, op),
                                            (Bin::Div, Bin::Rem) | (Bin::Rem, Bin::Div)
                                            | (Bin::UDiv, Bin::URem) | (Bin::URem, Bin::UDiv)));
                                self.divide(op, a, b, value, ready);
                            }
                            _ => self.binary(op, a, b, value),
                        }
                    }
                }
            }
            if returns {
                if let Some(&v) = results.get(1) {
                    self.queue(Loc::Reg(R14), self.homes.loc(v));
                }
                self.queue(Loc::Reg(RAX), self.homes.loc(results[0]));
                self.shuffle();
            }
            self.end(f, index, returns, branch);
        }
    }

    fn end(&mut self, f: &Ssa, index: usize, returns: bool, branch: Option<u8>) {
        match f.blocks[index].end {
            End::Branch(test, yes, no) => {
                let cc = branch.unwrap_or_else(|| {
                    let r = self.input(test, RAX);
                    self.op(0x85, r, Rm::Reg(r));
                    5
                });
                self.out.push(0x0f);
                self.link(0x80 | cc ^ 1, no);
                if yes.index() != index + 1 {
                    self.link(0xe9, yes);
                }
            }
            End::Jump(to, args) if !returns => {
                self.edge(f, index, destination(f, to), f.args(args));
            }
            _ => {
                if self.frame {
                    self.out.push(0xc9);
                }
                self.out.push(0xc3);
            }
        }
    }

    fn edge(&mut self, f: &Ssa, index: usize, to: BlockId, values: &[Val]) {
        let target = &f.blocks[to.index()];
        for (p, &v) in target.params().zip(values) {
            self.queue(self.homes.loc(p), self.homes.loc(v));
        }
        self.shuffle();
        if to.index() < index {
            // Rotate the loop. The exit follows the latch.
            let [(_, Inst::Binary(Bin::Lt, i, bound))] = f.code[target.range()] else {
                unreachable!("expected a counted loop");
            };
            let cc = self.compare(Bin::Lt, i, bound);
            self.out.push(0x0f);
            let End::Branch(_, body, _) = target.end else {
                unreachable!("expected a loop header");
            };
            self.link(0x80 | cc, body);
        } else if !falls_through(f, index, to.index()) {
            self.link(0xe9, to);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Argument placement and register restoration follow the calling convention together."
    )]
    fn call(&mut self, fun: usize, args: &[Val], tail: bool, restart: bool, saved: u32) {
        if !tail {
            self.save(saved);
            for &arg in args.iter().skip(ARGS).rev() {
                self.push_value(arg);
            }
        }
        // A jump to the start finds the parameters in their homes.
        let local = tail && restart;
        let target = |homes: &Homes, i| {
            if local {
                homes.loc(Val::new(i))
            } else {
                argument(i)
            }
        };
        if let [arg] = args {
            self.copy(target(&self.homes, 0), self.homes.loc(*arg));
        } else {
            let count = if tail {
                args.len()
            } else {
                args.len().min(ARGS)
            };
            for (i, &arg) in args[..count].iter().enumerate() {
                self.queue(target(&self.homes, i), self.homes.loc(arg));
            }
            self.shuffle();
        }
        if tail {
            if restart {
                self.link(0xe9, BlockId::new(0));
            } else {
                if self.frame {
                    self.out.push(0xc9);
                }
                self.external(0xe9, fun);
            }
        } else {
            self.external(0xe8, fun);
            if args.len() > ARGS {
                self.out.extend([0x48, 0x81, 0xc4]);
                self.out
                    .extend(&(8 * (args.len() - ARGS)).to_le_bytes()[..4]);
            }
            self.restore(saved);
        }
    }

    fn push_value(&mut self, v: Val) {
        match self.homes.loc(v) {
            loc @ Loc::Slot(_) => self.encode(0x40, 0xff, 6, self.rm(loc)),
            _ => {
                let r = self.input(v, R14);
                self.stack(0x50, r);
            }
        }
    }
}

impl Inst {
    const fn operation(self) -> usize {
        match self {
            Self::Retain(_) => 1,
            Self::Release(_) => 2,
            Self::Recycle(_) => 3,
            _ => unreachable!(),
        }
    }
}

// Whether a block returns once its jumps are followed. Later blocks are known.
#[inline]
fn returning(f: &Ssa, i: usize, returns: &[bool]) -> bool {
    match f.blocks[i].end {
        End::Return(_) => true,
        End::Branch(..) => false,
        End::Jump(to, _) => {
            let to = to.index();
            to > i && returns[to] && f.forwards(&f.blocks[to])
        }
    }
}

// Follow joins that only forward their values.
fn destination(f: &Ssa, mut target: BlockId) -> BlockId {
    loop {
        let block = &f.blocks[target.index()];
        match block.end {
            End::Jump(next, _) if next > target && f.forwards(block) => target = next,
            _ => return target,
        }
    }
}

// No jump is needed when the blocks in between have no code.
fn falls_through(f: &Ssa, index: usize, target: usize) -> bool {
    f.blocks[index + 1..target]
        .iter()
        .all(|b| matches!(b.end, End::Jump(to, _) if to.index() > index) && f.forwards(b))
}
