//! Private calling convention: first five arguments in registers, results in rax and r14, argc at [r15].
//! Each value gets its own register or frame slot. The caller saves live registers.
//! One walk over each function, from its end to its start, assigns registers and writes code.

mod arith;
mod carry;
mod homes;
mod x86;

use crate::elf::{BASE, HEADERS, headers};
use crate::{Bin, Block, End, Inst, Ssa, wide};
use homes::{DOUBLES, Homes, Loc, WORDS, argument};
pub(crate) use x86::Image;
use x86::{LEA, LOAD, LOAD_DOUBLE, R14, R15, RAX, Rm, STORE, STORE_DOUBLE};

const REGS: [u8; 11] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13];
const ARGS: usize = 5;
const HEAP_WORDS: i32 = 8;

// The last 256 function numbers refer to the tables in host.s and heap.s.
pub(crate) const ARG_NAT: usize = 0xffff_ff00;
const HEAP: usize = ARG_NAT + 128;
pub(crate) const PRINT_NAT: usize = ARG_NAT + 1;
pub(crate) const PRINT_INT: usize = ARG_NAT + 2;
pub(crate) const PRINT_TEXT: usize = ARG_NAT + 3;
pub(crate) const REPEAT: usize = ARG_NAT + 4;
pub(crate) const SET: usize = ARG_NAT + 5;
pub(crate) const GET: usize = ARG_NAT + 6;
pub(crate) const COUNT: usize = ARG_NAT + 7;
pub(crate) const COPY: usize = ARG_NAT + 8;
pub(crate) const PRINT_FIXED: usize = ARG_NAT + 9;
pub(crate) const DIVIDE: usize = ARG_NAT + 10;
pub(crate) const UDIVIDE: usize = ARG_NAT + 11;
pub(crate) const REPEAT_WORD: usize = ARG_NAT + 12;
pub(crate) const CHECKPOINT: usize = ARG_NAT + 13;
pub(crate) const RESTORE: usize = ARG_NAT + 14;
pub(crate) const FLATTEN: usize = ARG_NAT + 15;
pub(crate) const WRITE_BYTES: usize = ARG_NAT + 16;
pub(crate) const ARRAY: usize = ARG_NAT + 17;
pub(crate) const CONS: usize = ARG_NAT + 18;
pub(crate) const CONCAT: usize = ARG_NAT + 19;
pub(crate) const SLICE: usize = ARG_NAT + 20;
pub(crate) const SWAP: usize = ARG_NAT + 21;
pub(crate) const APPEND: usize = ARG_NAT + 22;
pub(crate) const ROUND_WORD: usize = ARG_NAT + 23;
pub(crate) const INTEGER_PART: usize = ARG_NAT + 24;
pub(crate) const RECORD_ALLOC: usize = ARG_NAT + 25;
pub(crate) const KEEP_RECORD: usize = ARG_NAT + 26;
pub(crate) const KEEP_RECORDS: usize = ARG_NAT + 27;
pub(crate) const SET_WORD: usize = ARG_NAT + 28;
pub(crate) const FROM_ASCII: usize = ARG_NAT + 29;
pub(crate) const NUMBER_TEXT: usize = ARG_NAT + 30;
pub(crate) const SPLIT_TEXT: usize = ARG_NAT + 31;
pub(crate) const READ_LINE: usize = ARG_NAT + 32;
pub(crate) const READ_ALL: usize = ARG_NAT + 33;
pub(crate) const HEX_TEXT: usize = ARG_NAT + 34;
pub(crate) const ROTATE_RIGHT: usize = ARG_NAT + 35;
pub(crate) const SUBLIST: usize = ARG_NAT + 36;
const FREEZE: usize = ARG_NAT + 37;

/// A loop, from its last block until its header is written.
struct Loop {
    header: usize,
    /// The jump back to the block after the header.
    back: usize,
    /// Where its parameters start in `Code::arrivals`.
    arrivals: usize,
}

/// Positions in the output are distances from its end.
#[derive(Default)]
pub(crate) struct Code {
    out: Image,
    constants: Vec<usize>,
    starts: Vec<u32>,
    calls: Vec<u32>,
    labels: Vec<usize>,
    returns: Vec<bool>,
    homes: Homes,
    moves: Vec<(Loc, Loc)>,
    /// Where jumps back to an open loop put each parameter.
    arrivals: Vec<Loc>,
    loops: Vec<Loop>,
    /// Jumps back to the start, and where they put each parameter.
    restarts: Vec<usize>,
    entry: Vec<Loc>,
    data: Vec<u8>,
    literals: Vec<u32>,
    frame: bool,
}

fn word(bytes: &[u8], at: usize) -> usize {
    wide(u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()))
}

fn field(index: usize) -> i32 {
    8 + 8 * i32::try_from(index).unwrap()
}

impl Code {
    /// The code is usually about as long as the source.
    pub(crate) fn new(source: usize) -> Self {
        Self {
            out: Image::new(4096 + source + source / 4),
            ..Self::default()
        }
    }

    fn startup(&mut self) {
        self.put([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
        // A nonzero live node count at exit is a compiler bug.
        self.put([0x49, 0x83, 0x7f, 0xe0, 0, 0x74, 2, 0x0f, 0x0b]);
        self.external(0xe8, 0);
        // A constant is emitted after the constants it reads.
        for id in std::mem::take(&mut self.constants).into_iter().rev() {
            self.external(0xe8, FREEZE);
            self.put([0x50]); // push rax
            self.external(0xe8, id);
        }
        for _ in 0..HEAP_WORDS {
            self.put([0x6a, 0]); // heap state below argc
        }
        self.put([0x49, 0x89, 0xe7]); // mov r15,rsp
    }

    // Calls can refer to functions whose signatures are known but whose
    // bodies are still being checked.
    pub(crate) fn push(&mut self, id: usize, f: &Ssa) {
        if self.starts.len() <= id {
            self.starts.resize(id + 1, 0);
        }
        if f.constant {
            self.constants.push(id);
        }
        if f.arity != 1 || self.carry(id, f).is_none() {
            let mark = (
                self.out.position(),
                self.calls.len(),
                self.literals.len(),
                self.data.len(),
            );
            self.frame = f.arity > ARGS;
            self.function(id, f);
            if self.homes.frame != 0 && !self.frame {
                // Its returns were written before it needed a frame.
                self.out.rewind(mark.0);
                self.calls.truncate(mark.1);
                self.literals.truncate(mark.2);
                self.data.truncate(mark.3);
                self.frame = true;
                self.function(id, f);
            }
        }
        self.starts[id] = self.out.position().try_into().unwrap();
    }

    pub(crate) const fn count(&self) -> usize {
        self.starts.len()
    }

    /// Return the image and its size. It ends where the buffer does.
    pub(crate) fn finish(mut self) -> Image {
        const HOST_CODE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/host.bin"));
        const HEAP_CODE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/heap.bin"));
        self.startup();
        let entry = self.out.position();
        let mut host = None;
        let mut heap = None;
        for at in self.calls {
            let at = wide(at);
            let target = wide(self.out.read(at));
            let start = if target < ARG_NAT {
                wide(self.starts[target])
            } else {
                let (pos, code, first, skip) = if target < HEAP {
                    (&mut host, HOST_CODE, ARG_NAT, 0)
                } else {
                    (&mut heap, HEAP_CODE, HEAP, 16)
                };
                let base = pos.get_or_insert_with(|| {
                    self.out.slice(&code[skip..]);
                    self.out.position() + skip
                });
                *base - word(code, 4 * (target - first))
            };
            self.out.patch(at, start);
        }
        // Keep literal lists in the read-only image. Each LEA points to the
        // length word, so passing a list takes one register.
        self.out.slice(&self.data);
        let data = self.out.position();
        for at in self.literals {
            let at = wide(at);
            self.out.patch(at, data - wide(self.out.read(at)));
        }
        self.out.slice(&[0; HEADERS]);
        let entry = self.out.position() - entry;
        headers(self.out.written(), BASE + entry);
        self.out
    }

    fn alloc(&mut self, fields: &[usize], mask: u8, v: usize) {
        for &x in fields {
            self.homes.read(x, 0);
        }
        self.give(v, RAX);
        for (i, &x) in fields.iter().enumerate().rev() {
            self.op(STORE, self.input(x, R14), Rm::Mem(RAX, field(i)));
            self.fetch(x, R14);
        }
        self.put([1, 0, 0, 0, 0xc6, 0x40, 4, mask]);
        self.op(0xc7, 0, Rm::Mem(RAX, 0)); // one reference
        self.external(0xe8, HEAP);
    }

    fn external(&mut self, opcode: u8, target: usize) {
        let next = self.out.position();
        // Store an unresolved target directly in the displacement until patching.
        let (delta, known) = match self.starts.get(target) {
            Some(&start) if start != 0 => (next.wrapping_sub(wide(start)), true),
            _ => (target, false),
        };
        let [a, b, c, d, ..] = delta.to_le_bytes();
        self.put([opcode, a, b, c, d]);
        if !known {
            self.calls.push((next + 4).try_into().unwrap());
        }
    }

    // Read memory into a value's home.
    fn load(&mut self, v: usize, from: Rm) {
        if let Loc::Xmm(x) = self.homes.loc(v) {
            return self.sse(0xf2, LOAD_DOUBLE, x, from);
        }
        let r = self.output(v);
        self.give(v, r);
        self.op(LOAD, r, from);
    }

    // The address of an item, once `locate` has run. Items follow the length word.
    fn item(&self, list: usize, index: usize) -> Rm {
        let list = self.input(list, RAX);
        if let Loc::Num(n @ 0..1024) = self.homes.loc(index) {
            return Rm::Mem(list, 8 + 8 * n);
        }
        Rm::Index(list, self.input(index, R14), 3, 8)
    }

    fn locate(&mut self, list: usize, index: usize) {
        if !matches!(self.homes.loc(index), Loc::Num(0..1024)) {
            self.fetch(index, R14);
        }
        self.fetch(list, RAX);
    }

    fn store(&mut self, list: usize, index: usize, item: usize) {
        let to = self.item(list, index);
        match self.homes.loc(item) {
            Loc::Xmm(x) => self.sse(0xf2, STORE_DOUBLE, x, to),
            Loc::Reg(r) => self.op(STORE, r, to),
            _ => {
                self.op(STORE, RAX, Rm::Mem(R14, 0));
                self.fetch(item, RAX);
                self.op(LEA, R14, to);
            }
        }
        self.locate(list, index);
    }

    fn function(&mut self, id: usize, f: &Ssa) {
        self.homes.begin(f);
        self.returns.resize(f.blocks.len(), false);
        self.labels.resize(f.blocks.len(), 0);
        // Parameters are numbered just before the values that follow them.
        let mut first = f.repr.len();
        for (index, block) in f.blocks.iter().enumerate().rev() {
            let returns = returning(f, index, &self.returns);
            self.returns[index] = returns;
            // Jumps skip an empty join that forwards its input.
            if matches!(block.end, End::Jump(..) | End::Return(_))
                && block.code.is_empty()
                && block.param == Some(block.end.operand())
            {
                self.labels[index] = self.out.position();
                first = block.end.operand();
                continue;
            }
            let mut code = &f.code[block.range()];
            if returns {
                code = self.leave(id, f, block, code);
            } else {
                match block.end {
                    End::Branch(test, yes, no) => {
                        code = self.branch(index, code, test, yes, no);
                    }
                    End::Jump(to, a) => self.edge(f, index, destination(f, to), &[a]),
                    End::Pair(to, a, b) => self.edge(f, index, to, &[a, b]),
                    End::Triple(to, a, b, c) => self.edge(f, index, to, &[a, b, c]),
                    End::Return(_) | End::ReturnPair(..) => unreachable!(),
                }
            }
            for i in (0..code.len()).rev() {
                self.instruction(f, code, i);
            }
            if let Some(&(v, _)) = f.code[block.range()].iter().find(|c| c.0 != usize::MAX) {
                first = v;
            }
            if let Some(l) = self.loops.last() {
                if l.header + 1 == index {
                    self.enter(f, l.header);
                } else if l.header == index {
                    self.arrivals.truncate(l.arrivals);
                    self.loops.pop();
                }
            }
            if let Some(p) = block.param {
                for p in p..first {
                    self.homes.release(self.homes.loc(p));
                }
                first = p;
            }
            self.labels[index] = self.out.position();
        }
        self.start(f);
    }

    // Move the parameters to their homes and set up the frame.
    fn start(&mut self, f: &Ssa) {
        if self.restarts.is_empty() {
            for i in 0..f.arity {
                self.queue(self.homes.loc(i), argument(i));
            }
        } else {
            for i in 0..f.arity {
                self.queue(self.homes.loc(i), self.entry[i]);
            }
            self.shuffle();
            let start = self.out.position();
            for at in self.restarts.drain(..) {
                self.out.patch(at, start);
            }
            for i in 0..f.arity {
                self.queue(self.entry[i], argument(i));
            }
        }
        self.shuffle();
        if self.frame {
            if self.homes.frame != 0 {
                self.group(5, Rm::Reg(4), self.homes.frame);
            }
            self.put([0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp,rsp
        }
    }

    // Return, or replace a call by a jump. Give back the code that comes before.
    fn leave<'a>(&mut self, id: usize, f: &'a Ssa, block: &Block, code: Insts<'a>) -> Insts<'a> {
        let operand = block.end.operand();
        let second = match block.end {
            End::ReturnPair(_, b) | End::Pair(_, _, b) => Some(b),
            _ => None,
        };
        if let Some((before, target, args)) = tail(f, code, operand, second) {
            if target == id {
                if self.restarts.is_empty() {
                    self.entry.clear();
                    arrive(&mut self.homes, 0, args, u32::MAX, &mut self.entry);
                }
                let restart = self.back(None);
                self.restarts.push(restart);
                for (i, &x) in args.iter().enumerate() {
                    let from = self.homes.read(x, 0);
                    self.queue(self.entry[i], from);
                }
            } else {
                self.external(0xe9, target);
                if self.frame {
                    self.put([0xc9]);
                }
                self.arguments(args);
            }
            self.shuffle();
            return before;
        }
        self.put([0xc3]);
        if self.frame {
            self.put([0xc9]);
        }
        // The last instruction can leave its result in rax.
        if let Some(&(v, inst)) = code.last()
            && v == operand
            && !matches!(inst, Inst::Num(_))
        {
            self.homes.set(v, Loc::Reg(RAX));
        }
        let from = self.homes.read(operand, 0);
        self.queue(Loc::Reg(RAX), from);
        if let Some(v) = second {
            let from = self.homes.read(v, 0);
            self.queue(Loc::Reg(R14), from);
        }
        self.shuffle();
        code
    }

    fn arguments(&mut self, args: &[usize]) {
        for (i, &x) in args.iter().enumerate() {
            let to = argument(i);
            let from = self.homes.read(x, to.register().unwrap_or(0));
            self.queue(to, from);
        }
    }

    fn branch<'a>(
        &mut self,
        index: usize,
        code: Insts<'a>,
        test: usize,
        yes: usize,
        no: usize,
    ) -> Insts<'a> {
        if yes != index + 1 {
            self.jump(None, self.labels[yes]);
        }
        // Use the flags directly when nothing else needs the result.
        if let Some((&(v, Inst::Binary(op, a, b)), before)) = code.split_last()
            && v == test
            && self.homes.loc(v) == Loc::None
            && let Some(cc) = op.branch()
        {
            self.jump(Some(cc ^ 1), self.labels[no]);
            let a = self.homes.read(wide(a), 0);
            let b = self.homes.read(wide(b), 0);
            self.compare(op, a, b);
            return before;
        }
        self.jump(Some(4), self.labels[no]);
        self.homes.read(test, 0);
        let r = self.input(test, RAX);
        self.op(0x85, r, Rm::Reg(r));
        self.fetch(test, RAX);
        code
    }

    fn edge(&mut self, f: &Ssa, index: usize, to: usize, values: &[usize]) {
        let first = f.blocks[to].param.expect("join parameter");
        if to < index {
            return self.repeat(f, index, to, first, values);
        }
        if !falls_through(f, index, to) {
            self.jump(None, self.labels[to]);
        }
        for (p, &v) in (first..).zip(values) {
            let to = self.homes.loc(p);
            if to != Loc::None {
                let from = self.homes.read(v, to.register().unwrap_or(0));
                self.queue(to, from);
            }
        }
        self.shuffle();
    }

    // End a loop by testing for its next step. The exit follows this block.
    fn repeat(&mut self, f: &Ssa, index: usize, header: usize, first: usize, values: &[usize]) {
        let [(_, Inst::Binary(Bin::Lt, _, bound))] = f.code[f.blocks[header].range()] else {
            unreachable!("expected a counted loop");
        };
        // Values from outside need the same register in the whole loop.
        // Parameters that nothing reads need none.
        let mut used = 0_u32;
        for (i, block) in f.blocks[header..=index].iter().enumerate() {
            let homes = &mut self.homes;
            let mut read = |x: usize| match x.checked_sub(first) {
                None => _ = homes.read(x, 0),
                Some(p) if p < values.len() => used |= 1 << p,
                Some(_) => {}
            };
            for (_, inst) in &f.code[block.range()] {
                inst.inputs(&f.operands, &mut read);
            }
            if header + i != index {
                block.end.operands(read);
            }
        }
        let arrivals = self.arrivals.len();
        arrive(&mut self.homes, first, values, used, &mut self.arrivals);
        let back = self.back(Bin::Lt.condition());
        self.loops.push(Loop {
            header,
            back,
            arrivals,
        });
        let bound = wide(bound);
        let limit = if bound < first {
            self.homes.loc(bound)
        } else {
            self.arrivals[arrivals + bound - first]
        };
        self.compare(Bin::Lt, self.arrivals[arrivals], limit);
        for (i, &v) in values.iter().enumerate() {
            let to = self.arrivals[arrivals + i];
            self.queue(to, self.homes.loc(v));
        }
        self.shuffle();
    }

    // At the top of a loop's body, move its parameters from where they arrive.
    fn enter(&mut self, f: &Ssa, header: usize) {
        let l = self.loops.last().unwrap();
        let (back, start) = (l.back, l.arrivals);
        let first = f.blocks[header].param.unwrap();
        for i in start..self.arrivals.len() {
            let home = self.homes.loc(first + i - start);
            self.homes.release(home);
            self.queue(home, self.arrivals[i]);
        }
        for i in start..self.arrivals.len() {
            self.homes.occupy(self.arrivals[i]);
            self.homes.set(first + i - start, self.arrivals[i]);
        }
        self.shuffle();
        self.out.patch(back, self.out.position());
    }

    fn instruction(&mut self, f: &Ssa, code: Insts<'_>, i: usize) {
        let (v, inst) = code[i];
        match inst {
            Inst::Num(_) => return, // each use has the constant
            Inst::Retain(x) | Inst::Release(x) | Inst::Recycle(x) => {
                let from = self.homes.read(x, 0);
                self.external(0xe8, HEAP + inst.operation());
                return self.copy(Loc::Reg(RAX), from);
            }
            Inst::Store(list, index, item) => {
                // A loop can pass on this value, but nothing looks at it.
                self.homes.release(self.homes.loc(v));
                let (list, index, item) = (wide(list), wide(index), wide(item));
                for x in [list, index, item] {
                    self.homes.read(x, 0);
                }
                return self.store(list, index, item);
            }
            Inst::Call(target, args) => return self.call(v, target, args.get(&f.operands)),
            _ => {}
        }
        // Every other instruction only computes its value.
        let home = self.homes.loc(v);
        if home == Loc::None {
            return;
        }
        self.homes.release(home);
        match inst {
            Inst::Binary(op, a, b) => {
                let (a, b) = (wide(a), wide(b));
                self.homes.read(a, home.register().unwrap_or(0));
                self.homes.read(b, 0);
                match op {
                    _ if op.floating() => self.float(op, a, b, v),
                    Bin::Shl | Bin::Shr => self.shift(op, a, b, v),
                    Bin::Div | Bin::Rem | Bin::UDiv | Bin::URem => {
                        // Adjacent / and % need only one divide.
                        let ready = i > 0
                            && matches!(code[i - 1].1, Inst::Binary(prev, x, y)
                                if (wide(x), wide(y)) == (a, b) && matches!((prev, op),
                                    (Bin::Div, Bin::Rem) | (Bin::Rem, Bin::Div)
                                    | (Bin::UDiv, Bin::URem) | (Bin::URem, Bin::UDiv)))
                            && self.homes.loc(code[i - 1].0) != Loc::None;
                        self.divide(op, a, b, v, ready);
                    }
                    _ => self.binary(op, a, b, v),
                }
            }
            Inst::Second => self.give(v, R14),
            Inst::Global(slot) => {
                let offset = -8 * (HEAP_WORDS + i32::from(slot));
                self.load(v, Rm::Mem(R15, offset));
            }
            Inst::Argc => self.load(v, Rm::Mem(R15, 0)),
            Inst::Field(base, index) => {
                self.homes.read(base, 0);
                self.load(v, Rm::Mem(self.input(base, RAX), field(wide(index))));
                self.fetch(base, RAX);
            }
            Inst::Alloc(fields, mask) => self.alloc(fields.get(&f.operands), mask, v),
            Inst::Literal(first, end) => {
                let r = self.output(v);
                self.give(v, r);
                self.data.extend((-1i64).to_le_bytes()); // read-only list
                self.op(LEA, r, Rm::Image);
                let words = &f.literals[wide(first)..wide(end)];
                self.data.extend(words.len().to_le_bytes());
                for word in words {
                    self.data.extend(word.to_le_bytes());
                }
            }
            Inst::Length(list) => {
                self.homes.read(list, 0);
                self.load(v, Rm::Mem(self.input(list, RAX), 0));
                self.fetch(list, RAX);
            }
            Inst::Read(list, index) => {
                let (list, index) = (wide(list), wide(index));
                self.homes.read(list, 0);
                self.homes.read(index, 0);
                self.load(v, self.item(list, index));
                self.locate(list, index);
            }
            _ => unreachable!(),
        }
    }

    fn call(&mut self, v: usize, target: usize, args: &[usize]) {
        let home = self.homes.loc(v);
        self.homes.release(home);
        // Host routines other than this one keep the registers for doubles.
        let kept = target >= ARG_NAT && target != COUNT;
        let saved = self.homes.held() & if kept { WORDS } else { WORDS | DOUBLES };
        self.give(v, RAX);
        self.restore(saved);
        let (registers, stack) = args.split_at(args.len().min(ARGS));
        if !stack.is_empty() {
            let size = 8 * i32::try_from(stack.len()).unwrap();
            self.group(0, Rm::Reg(4), size);
        }
        self.external(0xe8, target);
        self.arguments(registers);
        self.shuffle();
        for &x in stack {
            match self.homes.read(x, 0) {
                loc @ Loc::Slot(_) => self.encode(0x40, 0xff, 6, self.rm(loc)),
                _ => {
                    self.stack(0x50, self.input(x, R14));
                    self.fetch(x, R14);
                }
            }
        }
        self.save(saved);
    }
}

/// Instructions and the values they define.
type Insts<'a> = &'a [(usize, Inst)];

// Choose where jumps back put the parameters from `first`.
fn arrive(homes: &mut Homes, first: usize, values: &[usize], used: u32, arrivals: &mut Vec<Loc>) {
    let start = arrivals.len();
    let inside = first + values.len();
    for (p, &v) in (first..).zip(values) {
        let to = if used >> (p - first).min(31) & 1 != 0 || homes.loc(p) != Loc::None {
            homes.arrive(p, v, v >= inside, &arrivals[start..])
        } else {
            Loc::None
        };
        arrivals.push(to);
    }
}

// Find a call whose results the block returns unchanged.
fn tail<'a>(
    f: &'a Ssa,
    code: Insts<'a>,
    operand: usize,
    second: Option<usize>,
) -> Option<(Insts<'a>, usize, &'a [usize])> {
    let mut last = code
        .iter()
        .enumerate()
        .rev()
        .filter(|c| !matches!(c.1.1, Inst::Num(_)));
    if let Some(b) = second
        && !matches!(last.next(), Some((_, &(v, Inst::Second))) if v == b)
    {
        return None;
    }
    match last.next() {
        Some((i, &(v, Inst::Call(target, args)))) if v == operand => {
            let args = args.get(&f.operands);
            (args.len() <= f.arity).then_some((&code[..i], target, args))
        }
        _ => None,
    }
}

impl End {
    const fn operand(&self) -> usize {
        match *self {
            Self::Return(v)
            | Self::ReturnPair(v, _)
            | Self::Jump(_, v)
            | Self::Pair(_, v, _)
            | Self::Triple(_, v, ..)
            | Self::Branch(v, ..) => v,
        }
    }

    fn operands(&self, mut mark: impl FnMut(usize)) {
        match *self {
            Self::Return(a) | Self::Jump(_, a) | Self::Branch(a, ..) => mark(a),
            Self::ReturnPair(a, b) | Self::Pair(_, a, b) => [a, b].into_iter().for_each(mark),
            Self::Triple(_, a, b, c) => [a, b, c].into_iter().for_each(mark),
        }
    }
}

impl Inst {
    const fn operation(&self) -> usize {
        match self {
            Self::Retain(_) => 1,
            Self::Release(_) => 2,
            Self::Recycle(_) => 3,
            _ => unreachable!(),
        }
    }

    #[inline]
    pub(crate) fn inputs(&self, operands: &[usize], mut mark: impl FnMut(usize)) {
        match self {
            Self::Store(a, b, c) => [*a, *b, *c].into_iter().for_each(|x| mark(wide(x))),
            Self::Read(a, b) | Self::Binary(_, a, b) => {
                mark(wide(*a));
                mark(wide(*b));
            }
            Self::Call(_, args) | Self::Alloc(args, _) => {
                args.get(operands).iter().copied().for_each(mark);
            }
            Self::Length(v)
            | Self::Retain(v)
            | Self::Release(v)
            | Self::Recycle(v)
            | Self::Field(v, _) => mark(*v),
            _ => {}
        }
    }
}

// Whether a block returns once its jumps are followed. Later blocks are known.
#[inline]
fn returning(f: &Ssa, i: usize, returns: &[bool]) -> bool {
    match f.blocks[i].end {
        End::Return(_) | End::ReturnPair(..) => true,
        End::Branch(..) | End::Triple(..) => false,
        End::Pair(to, ..) => {
            let join = &f.blocks[to];
            to > i
                && returns[to]
                && join.code.is_empty()
                && matches!(join.end, End::ReturnPair(a, b) | End::Pair(_, a, b)
                    if join.param == Some(a) && b == a + 1)
        }
        End::Jump(to, _) => {
            let join = &f.blocks[to];
            returns[to]
                && matches!(join.end, End::Return(_) | End::Jump(..))
                && join.code.is_empty()
                && join.param == Some(join.end.operand())
        }
    }
}

// Follow joins that only forward a value.
fn destination(f: &Ssa, mut target: usize) -> usize {
    loop {
        let block = &f.blocks[target];
        match block.end {
            End::Jump(next, v) if block.code.is_empty() && block.param == Some(v) => target = next,
            _ => return target,
        }
    }
}

// No jump is needed when the blocks in between have no code.
fn falls_through(f: &Ssa, index: usize, target: usize) -> bool {
    f.blocks[index + 1..target]
        .iter()
        .all(|b| matches!(b.end, End::Jump(_, v) if b.code.is_empty() && b.param == Some(v)))
}
