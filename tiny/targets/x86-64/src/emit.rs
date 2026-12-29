//! Private calling convention: first six arguments in registers, results in rax, r14 and xmm0, argc at `[r15]`.
//! Each value gets its own register or frame slot. The caller saves live registers.
//! One walk over each function, from its end to its start, assigns registers and writes code.

mod arith;
mod carry;
mod exact;
mod homes;
mod x86;

use crate::elf::{BASE, HEADERS, headers};
use faun_tiny::Emitter;
use faun_tiny::ssa::{
    Bin, BlockId, End, FunId, Host, Inst, Owned, Repr, Ssa, Val, fits, literal, narrow, wide,
};
use homes::{DOUBLES, Homes, Loc, WORDS, argument};
use x86::Image;
use x86::{
    LEA, LOAD, LOAD_BYTE, LOAD_DOUBLE, LOAD_SHORT, R14, R15, RAX, Rm, STORE, STORE_BYTE,
    STORE_DOUBLE,
};

const REGS: [u8; 11] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13];
const ARGS: usize = 6;
/// Where a routine takes the size of an item.
const STRIDE: u8 = REGS[ARGS - 1];
const RESULTS: [Loc; 3] = [Loc::Reg(RAX), Loc::Reg(R14), Loc::Xmm(0)];
const LESS: u8 = 12; // the condition code of a signed comparison
const HEAP_WORDS: i32 = 15;

// In an unresolved call the last 256 numbers refer to the table in host.s.
const HOST: usize = 0xffff_ff00;

// The registers that allocating a record changes: rax, rcx, rsi, rdi and r13.
const ALLOCATE: u32 = 1 << 13 | 1 << 7 | 1 << 6 | 1 << 1 | 1;

const fn changes(routine: Host) -> u32 {
    if matches!(routine, Host::Cell) {
        ALLOCATE
    } else {
        WORDS
    }
}

#[expect(clippy::as_conversions, reason = "The table is in the enum's order.")]
const fn host(routine: Host) -> usize {
    HOST + routine as usize
}

/// A loop, from its last block until its header is written.
struct Loop {
    header: usize,
    body: usize,
    /// The jump back to its body.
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
    homes: Homes,
    moves: Vec<(Loc, Loc)>,
    /// Where jumps back to an open loop put each parameter.
    arrivals: Vec<Loc>,
    loops: Vec<Loop>,
    data: Vec<u8>,
    literals: Vec<u32>,
    frame: bool,
    views: bool,
    slow: Vec<exact::Slow>,
}

fn word(bytes: &[u8], at: usize) -> usize {
    wide(u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()))
}

fn field(index: usize) -> i32 {
    8 + 8 * i32::try_from(index).unwrap()
}

impl Code {
    /// Allow room for the runtime and a few bytes of code per source byte.
    pub(crate) fn new(source: usize) -> Self {
        Self {
            out: Image::new(8192 + 3 * source),
            ..Self::default()
        }
    }

    fn startup(&mut self) {
        self.put([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
        // A nonzero live node count at exit is a compiler bug.
        self.put([0x49, 0x83, 0x7f, 0xf0, 0, 0x74, 2, 0x0f, 0x0b]);
        self.external(0xe8, 0);
        if self.views {
            self.put([0x41, 0xc6, 0x47, 0x88, 1]); // mov byte ptr [r15-120],1
        }
        // A constant is emitted after the constants it reads.
        for id in std::mem::take(&mut self.constants).into_iter().rev() {
            self.external(0xe8, host(Host::Freeze));
            self.put([0x50]); // push rax
            self.external(0xe8, id);
        }
        for _ in 0..HEAP_WORDS {
            self.put([0x6a, 0]); // heap state below argc
        }
        // Let the stack grow to 128 MB: setrlimit(RLIMIT_STACK, [limit, limit]).
        self.put([0x5e, 0x5e]); // pop rsi twice
        self.put([0x54, 0x5e, 0x6a, 3, 0x5f, 0xb0, 160, 0x0f, 0x05]);
        self.put([0xb8, 0, 0, 0, 8, 0x50, 0x50, 0x31, 0xc0]);
        self.put([0x49, 0x89, 0xe7]); // mov r15,rsp
    }

    /// Add the startup code and the runtime, and return the executable.
    fn link(&mut self) -> &[u8] {
        const HOST_CODE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/host.bin"));
        const _: () = assert!(HOST_CODE.len() <= 65535);
        self.startup();
        let entry = self.out.position();
        fits(entry);
        let mut skip = HOST_CODE.len();
        for at in std::mem::take(&mut self.calls) {
            let at = wide(at);
            let target = wide(self.out.read(at));
            let start = if target < HOST {
                wide(self.starts[target])
            } else {
                // Positions count from the end, so the call displacement
                // stays valid if a later call needs a longer runtime suffix.
                let routine = word(HOST_CODE, 4 * (target - HOST));
                skip = skip.min(routine >> 16);
                entry + HOST_CODE.len() - (routine & 0xffff)
            };
            self.out.patch(at, start);
        }
        self.out.slice(&HOST_CODE[skip..]);
        // Keep literal lists in the read-only image. Each LEA points to the
        // length word, so passing a list takes one register.
        self.out.slice(&self.data);
        let data = self.out.position();
        for at in std::mem::take(&mut self.literals) {
            let at = wide(at);
            self.out.patch(at, data - wide(self.out.read(at)));
        }
        self.out.slice(&[0; HEADERS]);
        let entry = self.out.position() - entry;
        headers(self.out.written(), BASE + entry);
        self.out.written()
    }

    fn fill(&mut self, fields: &[Val], v: Val) {
        for &x in fields {
            self.homes.read(x, 0);
        }
        self.give(v, RAX);
        for (i, &x) in fields.iter().enumerate().rev() {
            self.op(STORE, self.input(x, R14), Rm::Mem(RAX, field(i)));
            self.fetch(x, R14);
        }
    }

    fn record(&mut self, fields: &[Val], mask: i64, v: Val) {
        self.fill(fields, v);
        let saved = self.homes.held() & ALLOCATE;
        self.restore(saved);
        self.external(0xe8, host(Host::Record));
        self.number(REGS[1], 24 + 8 * i64::try_from(fields.len()).unwrap());
        self.number(REGS[0], mask);
        self.save(saved);
    }

    fn alloc(&mut self, fields: &[Val], mask: u8, v: Val) {
        self.fill(fields, v);
        self.put([1, 0, 0, 0, 0xc6, 0x40, 4, mask]);
        self.op(0xc7, 0, Rm::Mem(RAX, 0)); // one reference
        self.external(0xe8, host(Host::Alloc));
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
            self.calls.push(narrow(next + 4));
        }
    }

    // Read memory into a value's home.
    fn load(&mut self, v: Val, from: Rm, size: u8) {
        if let Loc::Xmm(x) = self.homes.loc(v) {
            return self.sse(0xf2, LOAD_DOUBLE, x, from);
        }
        let r = self.output(v);
        self.give(v, r);
        let (rex, opcode) = match size {
            1 => (0x40, LOAD_BYTE),
            2 => (0x40, LOAD_SHORT),
            4 => (0x40, LOAD),
            _ => (0x48, LOAD),
        };
        self.encode(rex, opcode, r, from);
    }

    // Where an item is, once `locate` has run, and its size. Items follow the
    // length word, which has index -1.
    fn item(&self, list: Val, index: Val) -> (Rm, u8) {
        let size = self.stride(list);
        let list = self.input(list, RAX);
        match self.homes.loc(index) {
            Loc::Num(-1) => (Rm::Mem(list, 0), 8),
            Loc::Num(n @ 0..1024) => (Rm::Mem(list, 8 + i32::from(size) * n), size),
            _ => (Rm::Index(list, self.input(index, R14), size, 8), size),
        }
    }

    fn stride(&self, list: Val) -> u8 {
        self.homes.ty(list).stride()
    }

    fn locate(&mut self, list: Val, index: Val) {
        if !matches!(self.homes.loc(index), Loc::Num(-1..1024)) {
            self.fetch(index, R14);
        }
        self.fetch(list, RAX);
    }

    fn read(&mut self, list: Val, index: Val, result: Val) {
        self.homes.read(list, 0);
        self.homes.read(index, 0);
        let (from, size) = self.item(list, index);
        self.load(result, from, size);
        self.locate(list, index);
    }

    fn put_item(&mut self, r: u8, to: Rm, size: u8) {
        match size {
            1 => self.encode(0x40, STORE_BYTE, r, to),
            2 => {
                self.encode(0x40, STORE, r, to);
                self.put([0x66]);
            }
            4 => self.encode(0x40, STORE, r, to),
            _ => self.op(STORE, r, to),
        }
    }

    fn store(&mut self, list: Val, index: Val, item: Val) {
        for input in [list, index, item] {
            self.homes.read(input, 0);
        }
        let (to, size) = self.item(list, index);
        match self.homes.loc(item) {
            Loc::Xmm(x) => self.sse(0xf2, STORE_DOUBLE, x, to),
            Loc::Reg(r) => self.put_item(r, to, size),
            Loc::Num(n) if size == 8 => {
                self.put(n.to_le_bytes());
                self.op(0xc7, 0, to);
            }
            _ => {
                self.put_item(RAX, Rm::Mem(R14, 0), size);
                self.fetch(item, RAX);
                self.op(LEA, R14, to);
            }
        }
        self.locate(list, index);
    }

    fn body(&mut self, f: &Ssa) {
        self.homes.begin(f);
        self.labels.resize(f.blocks.len(), 0);
        for (index, block) in f.blocks.iter().enumerate().rev() {
            if index > 0 && self.skips(f, index) {
                self.labels[index] = self.out.position();
                continue;
            }
            self.block(f, index);
            if self.loops.last().is_some_and(|l| l.body == index) {
                self.enter(f);
            }
            // Nothing needs a register above the entry block.
            if index > 0 {
                for p in block.params() {
                    self.homes.release(self.homes.loc(p));
                }
            }
            if let Some(l) = self.loops.pop_if(|l| l.header == index) {
                self.arrivals.truncate(l.arrivals);
            }
            self.labels[index] = self.out.position();
        }
        debug_assert!(self.frame || self.homes.frame == 0);
        for (i, p) in f.blocks[0].params().enumerate() {
            self.queue(self.homes.loc(p), argument(i, self.homes.double(p)));
        }
        self.shuffle();
        if self.frame {
            if self.homes.frame != 0 {
                self.group(5, Rm::Reg(4), self.homes.frame);
            }
            self.put([0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp,rsp
        }
    }

    /// Whether jumps skip a block, because it only forwards its values.
    fn skips(&self, f: &Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        f.forwards(block)
            && match block.end {
                // Only a branch can go to a block without parameters. The code
                // that follows then has to be what the block jumps to.
                End::Jump(to, _) => {
                    to.index() > index
                        && (!block.params.is_empty() || self.falls_through(destination(f, to)))
                }
                _ => true,
            }
    }

    // Emit the terminator first. A branch can consume a comparison, and
    // a return can consume a call. Emit the instructions that remain.
    fn block(&mut self, f: &Ssa, index: usize) {
        let block = &f.blocks[index];
        let code = &f.code[block.range()];
        let code = match block.end {
            End::Return(args) => self.leave(f, code, f.args(args)),
            End::Branch(test, yes, no) => self.branch(index, code, test, yes, destination(f, no)),
            End::Jump(to, args) => {
                let to = destination(f, to);
                let target = &f.blocks[to.index()];
                if matches!(target.end, End::Return(_)) && f.forwards(target) {
                    self.leave(f, code, f.args(args))
                } else {
                    self.edge(f, index, to, f.args(args));
                    code
                }
            }
        };
        for i in (0..code.len()).rev() {
            self.instruction(f, code, i);
        }
    }

    // Return, or replace a call by a jump. Give back the code that comes before.
    fn leave<'a>(&mut self, f: &'a Ssa, code: Insts<'a>, results: &[Val]) -> Insts<'a> {
        if let Some((before, target, args, stride)) = tail(f, code, results) {
            self.external(0xe9, target);
            if self.frame {
                self.put([0xc9]);
            }
            self.arguments(args, target < HOST, stride);
            return before;
        }
        self.put([0xc3]);
        if self.frame {
            self.put([0xc9]);
        }
        // The last instruction can leave its result in rax.
        if let Some(&(v, inst)) = code.last()
            && v == results[0]
            && !matches!(inst, Inst::Num(_))
        {
            self.homes.set(v, Loc::Reg(RAX));
        }
        for (&v, to) in results.iter().zip(RESULTS) {
            let from = self.homes.read(v, 0);
            self.queue(to, from);
        }
        self.shuffle();
        code
    }

    fn arguments(&mut self, args: &[Val], native: bool, stride: Option<u8>) {
        if let Some(size) = stride {
            self.number(STRIDE, size.into());
        }
        for (i, &x) in args.iter().enumerate() {
            let to = argument(i, native && self.homes.double(x));
            let from = self.homes.read(x, to.register().unwrap_or(0));
            self.queue(to, from);
        }
        self.shuffle();
    }

    fn branch<'a>(
        &mut self,
        index: usize,
        code: Insts<'a>,
        test: Val,
        yes: BlockId,
        no: BlockId,
    ) -> Insts<'a> {
        if yes.index() != index + 1 {
            self.jump(None, self.labels[yes.index()]);
        }
        // Use the flags directly when nothing else needs the result.
        if let Some((&(v, Inst::Binary(op, a, b)), before)) = code.split_last()
            && v == test
            && self.homes.loc(v) == Loc::None
            && let Some(cc) = self.condition(op, a, b)
        {
            self.jump(Some(cc ^ 1), self.labels[no.index()]);
            self.homes.read(a, 0);
            self.homes.read(b, 0);
            self.compare(a, b);
            return before;
        }
        self.jump(Some(4), self.labels[no.index()]);
        self.homes.read(test, 0);
        let r = self.input(test, RAX);
        self.op(0x85, r, Rm::Reg(r));
        self.fetch(test, RAX);
        code
    }

    /// Whether the code written last, which runs next, belongs to a block.
    fn falls_through(&self, to: BlockId) -> bool {
        self.labels[to.index()] == self.out.position()
    }

    fn edge(&mut self, f: &Ssa, index: usize, to: BlockId, values: &[Val]) {
        let target = &f.blocks[to.index()];
        if to.index() < index {
            return self.repeat(f, index, to.index(), values);
        }
        if !self.falls_through(to) {
            self.jump(None, self.labels[to.index()]);
        }
        for (p, &v) in target.params().zip(values) {
            let to = self.homes.loc(p);
            if to != Loc::None {
                let from = self.homes.read(v, to.register().unwrap_or(0));
                self.queue(to, from);
            }
        }
        self.shuffle();
    }

    // End a loop by testing for its next step. The exit follows this block.
    fn repeat(&mut self, f: &Ssa, index: usize, header: usize, values: &[Val]) {
        let target = &f.blocks[header];
        let (&[(_, Inst::Binary(Bin::Lt, count, bound))], End::Branch(_, body, _)) =
            (&f.code[target.range()], target.end)
        else {
            unreachable!("expected a counted loop");
        };
        let first = target.params().next().unwrap();
        let used = self.loop_inputs(f, header, index, first);
        let arrivals = self.arrivals.len();
        arrive(&mut self.homes, first, values, used, &mut self.arrivals);
        let back = self.back(Some(LESS));
        self.loops.push(Loop {
            header,
            body: body.index(),
            back,
            arrivals,
        });
        let [count, bound] = [count, bound].map(|v| {
            if v < first {
                self.homes.loc(v)
            } else {
                self.arrivals[arrivals + v.index() - first.index()]
            }
        });
        self.compare_words(count, bound);
        for (i, &v) in values.iter().enumerate() {
            self.queue(self.arrivals[arrivals + i], self.homes.loc(v));
        }
        self.shuffle();
    }

    fn loop_inputs(&mut self, f: &Ssa, header: usize, index: usize, first: Val) -> u32 {
        let params = f.blocks[header].params.len();
        // Values from outside need the same register in the whole loop.
        // Parameters that nothing reads need none.
        let mut used = 0_u32;
        let homes = &mut self.homes;
        f.inputs(header, index, |v| {
            match v.index().checked_sub(first.index()) {
                None => homes.outside(v),
                Some(p) if p < params => used |= 1 << p.min(31),
                Some(_) => {}
            }
        });
        used
    }

    // At the top of a loop's body, move its parameters from where they arrive.
    fn enter(&mut self, f: &Ssa) {
        let l = self.loops.last().unwrap();
        let (header, back, start) = (l.header, l.back, l.arrivals);
        for (i, p) in (start..).zip(f.blocks[header].params()) {
            let home = self.homes.loc(p);
            self.homes.release(home);
            self.queue(home, self.arrivals[i]);
        }
        for (i, p) in (start..).zip(f.blocks[header].params()) {
            self.homes.occupy(self.arrivals[i]);
            self.homes.set(p, self.arrivals[i]);
        }
        self.shuffle();
        self.out.patch(back, self.out.position());
    }

    fn instruction(&mut self, f: &Ssa, code: Insts<'_>, index: usize) {
        let (value, inst) = code[index];
        let home = (value != Val::NONE).then(|| self.homes.loc(value));
        let home = home.unwrap_or(Loc::None);
        self.homes.release(home);
        match inst {
            Inst::Retain(x) => self.reference(x, Host::Retain),
            Inst::Release(x) => self.reference(x, Host::Release),
            Inst::Recycle(x) => self.reference(x, Host::Recycle),
            Inst::Share(x, parent, own, outer) => self.share((x, own), (parent, outer)),
            Inst::Store(list, at, item) => self.store(list, at, item),
            Inst::Call(target, args) => {
                self.call(value, target.index(), f.args(args), WORDS | DOUBLES, None);
            }
            Inst::Host(routine, args) => {
                let (args, stride) = (f.args(args), f.stride(code[index]));
                self.call(value, host(routine), args, changes(routine), stride);
            }
            Inst::Num(_) => (),
            _ if home == Loc::None => (),
            Inst::Binary(op, a, b) => self.arithmetic(op, a, b, value, &code[..index]),
            Inst::Second => self.copy(home, RESULTS[1]),
            Inst::Third => self.copy(home, RESULTS[2]),
            Inst::Global(slot) => {
                let offset = -8 * (HEAP_WORDS + i32::from(slot));
                self.load(value, Rm::Mem(R15, offset), 8);
            }
            Inst::Argc => self.load(value, Rm::Mem(R15, 0), 8),
            Inst::Field(base, i) => self.load_field(value, base, field(wide(i))),
            Inst::Length(base) => self.load_field(value, base, 0),
            Inst::Record(fields, mask) => {
                self.record(f.args(fields), f.literals[wide(mask)], value);
            }
            Inst::Alloc(fields, mask) => self.alloc(f.args(fields), mask, value),
            Inst::Numeral(first, end) | Inst::Literal(first, end) => {
                let words = &f.literals[wide(first)..wide(end)];
                self.literal(value, inst, words);
            }
            Inst::Read(list, at) => self.read(list, at, value),
        }
    }

    fn reference(&mut self, input: Val, op: Host) {
        let from = self.homes.read(input, 0);
        self.external(0xe8, host(op));
        self.copy(Loc::Reg(RAX), from);
    }

    /// Set a value's bit, unless it's an error or it's already set. A
    /// literal's bit is always set.
    fn share(&mut self, (x, own): (Val, Owned), (parent, outer): (Val, Owned)) {
        let end = self.out.position();
        self.homes.read(x, 0);
        let r = self.input(x, RAX);
        self.put([4]);
        self.encode(0x40, 0x80, 1, Rm::Mem(r, own.offset()));
        self.skip_to(end, 0x75);
        self.put([4]);
        self.encode(0x40, 0xf6, 0, Rm::Mem(r, own.offset()));
        self.skip_to(end, 0x7e);
        self.op(0x85, r, Rm::Reg(r));
        self.fetch(x, RAX);
        if parent != Val::NONE {
            self.skip_to(end, 0x74);
            self.homes.read(parent, 0);
            self.put([4]);
            let outside = Rm::Mem(self.input(parent, RAX), outer.offset());
            self.encode(0x40, 0xf6, 0, outside);
            self.fetch(parent, RAX);
        }
    }

    /// A short conditional jump to code that is already written.
    fn skip_to(&mut self, end: usize, opcode: u8) {
        let distance = self.out.position() - end;
        self.put([opcode, u8::try_from(distance).unwrap()]);
    }

    fn load_field(&mut self, value: Val, base: Val, offset: i32) {
        self.homes.read(base, 0);
        let from = Rm::Mem(self.input(base, RAX), offset);
        let size = if self.homes.ty(value) == Repr::HALF {
            4
        } else {
            8
        };
        self.load(value, from, size);
        self.fetch(base, RAX);
    }

    fn literal(&mut self, value: Val, inst: Inst, words: &[i64]) {
        let reg = self.output(value);
        self.give(value, reg);
        if matches!(inst, Inst::Literal(..)) {
            let size = self.stride(value);
            let at = literal(&mut self.data, words, size);
            return self.op(LEA, reg, Rm::Image(at));
        }
        if self.homes.ty(value).exact() {
            self.put([62]);
            self.encode(0x48, 0x0fba, 5, Rm::Reg(reg)); // bts reg,62 tags a positive pointer
        } else {
            return self.number(reg, words[0]);
        }
        self.op(LEA, reg, Rm::Image(self.data.len()));
        self.data.extend(words.len().to_le_bytes());
        for word in words {
            self.data.extend(word.to_le_bytes());
        }
    }

    fn arithmetic(&mut self, op: Bin, a: Val, b: Val, result: Val, before: Insts<'_>) {
        let home = self.homes.loc(result);
        self.homes.read(a, home.register().unwrap_or(0));
        self.homes.read(b, 0);
        match op {
            _ if op.compares() => self.comparison(op, a, b, result),
            Bin::To if !self.homes.double(result) => self.convert(a, result),
            _ if self.homes.double(result) && op != Bin::Xor => self.float(op, a, b, result),
            Bin::Div | Bin::Rem => {
                // Adjacent / and % need only one divide.
                let other = if op == Bin::Div { Bin::Rem } else { Bin::Div };
                let ready = matches!(before.last(), Some(&(value, Inst::Binary(prev, x, y)))
                    if (prev, x, y) == (other, a, b) && self.homes.loc(value) != Loc::None);
                self.divide(op, a, b, result, ready);
            }
            _ if self.homes.ty(result).exact() => self.exact(op, a, b, result),
            // A product that only adds to an index.
            Bin::Mul if self.homes.ty(a).exact() || self.homes.ty(b).exact() => {
                self.exact(op, a, b, result);
            }
            Bin::Shl | Bin::Shr => self.shift(op, a, b, result),
            _ => self.binary(op, a, b, result),
        }
    }

    fn call(&mut self, v: Val, target: usize, args: &[Val], changed: u32, stride: Option<u8>) {
        let saved = self.homes.held() & changed;
        self.give(v, RAX);
        self.restore(saved);
        let (registers, stack) = args.split_at(args.len().min(ARGS));
        if !stack.is_empty() {
            let size = 8 * i32::try_from(stack.len()).unwrap();
            self.group(0, Rm::Reg(4), size);
        }
        self.external(0xe8, target);
        self.arguments(registers, target < HOST, stride);
        for &x in stack {
            if let loc @ Loc::Slot(_) = self.homes.read(x, 0) {
                self.encode(0x40, 0xff, 6, self.rm(loc));
            } else {
                self.stack(0x50, self.input(x, R14));
                self.fetch(x, R14);
            }
        }
        self.save(saved);
    }
}

impl Emitter for Code {
    fn function(&mut self, id: FunId, f: &Ssa) {
        let id = id.index();
        if self.starts.len() <= id {
            self.starts.resize(id + 1, 0);
        }
        if f.constant {
            self.constants.push(id);
        }
        if f.arity() != 1 || self.carry(id, f).is_none() {
            // A straight-line body fits without a frame if every value can
            // have its own register. Loops reserve registers for the body.
            self.frame = f.arity() > ARGS
                || f.repr.len() > REGS.len()
                || f.blocks
                    .iter()
                    .enumerate()
                    .any(|(i, b)| matches!(b.end, End::Jump(to, _) if to.index() <= i));
            self.slow.clear();
            self.body(f);
        }
        self.starts[id] = narrow(self.out.position());
        self.slow_paths();
    }

    fn allow_list_views(&mut self) {
        self.views = true;
    }

    fn finish(&mut self) -> &[u8] {
        self.link()
    }
}

/// Instructions and the values they define.
type Insts<'a> = &'a [(Val, Inst)];

// Choose where jumps back put the parameters from `first`, if they're used.
fn arrive(homes: &mut Homes, first: Val, values: &[Val], used: u32, arrivals: &mut Vec<Loc>) {
    let start = arrivals.len();
    for (i, &v) in values.iter().enumerate() {
        let p = first + i;
        let to = if used >> i.min(31) & 1 != 0 || homes.loc(p) != Loc::None {
            homes.arrive(p, v, v >= first + values.len(), &arrivals[start..])
        } else {
            Loc::None
        };
        arrivals.push(to);
    }
}

// Find a call whose results the function returns unchanged.
fn tail<'a>(
    f: &'a Ssa,
    code: Insts<'a>,
    results: &[Val],
) -> Option<(Insts<'a>, usize, &'a [Val], Option<u8>)> {
    let mut last = code
        .iter()
        .enumerate()
        .rev()
        .filter(|c| !matches!(c.1.1, Inst::Num(_)));
    if let Some(third) = results.get(2)
        && !matches!(last.next(), Some((_, (v, Inst::Third))) if v == third)
    {
        return None;
    }
    if let Some(second) = results.get(1)
        && !matches!(last.next(), Some((_, (v, Inst::Second))) if v == second)
    {
        return None;
    }
    let (i, &(v, inst)) = last.next()?;
    let (target, args) = match inst {
        Inst::Call(fun, args) => (fun.index(), args),
        Inst::Host(routine, args) => (host(routine), args),
        _ => return None,
    };
    (v == results[0] && args.len() <= f.arity().max(ARGS))
        .then(|| (&code[..i], target, f.args(args), f.stride((v, inst))))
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

#[test]
fn table_has_every_routine_in_order() {
    let source = include_str!("../runtime/host.s");
    // Each line lists the start of the code, then the routines.
    let entries = source
        .lines()
        .filter_map(|line| line.strip_prefix("  entries "))
        .flat_map(|line| line.split(", ").skip(1));
    let snake = |routine: &Host| {
        let mut name = String::new();
        for c in format!("{routine:?}").chars() {
            if c.is_ascii_uppercase() && !name.is_empty() {
                name.push('_');
            }
            name.push(c.to_ascii_lowercase());
        }
        name
    };
    let expected: Vec<_> = Host::ALL.iter().map(snake).collect();
    let actual: Vec<_> = entries.take(expected.len()).collect();
    assert_eq!(actual, expected);
}
