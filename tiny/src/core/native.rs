//! Private calling convention: first five arguments in registers, results in rax and r14, argc at `[r15]`.
//! Each value gets its own register or frame slot. The caller saves live registers.
//! One walk over each function, from its end to its start, assigns registers and writes code.

#![expect(
    clippy::too_many_lines,
    reason = "functions here predate the limits and are still to split"
)]
#![expect(
    clippy::many_single_char_names,
    reason = "names follow their roles in SSA, such as `v` for a value"
)]

mod arith;
mod carry;
mod exact;
mod homes;
mod x86;

use crate::elf::{BASE, HEADERS, headers};
use crate::ssa::{Bin, BlockId, End, Host, Inst, Ssa, Val, fits, narrow, wide};
use homes::{DOUBLES, Homes, Loc, WORDS, argument};
pub(crate) use x86::Image;
use x86::{LEA, LOAD, LOAD_DOUBLE, R14, R15, RAX, Rm, STORE, STORE_DOUBLE};

const REGS: [u8; 11] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13];
const ARGS: usize = 5;
const LESS: u8 = 12; // the condition code of a signed comparison
const HEAP_WORDS: i32 = 9;

// In an unresolved call the last 256 numbers refer to the tables in host.s and heap.s.
const HOST: usize = 0xffff_ff00;
const HEAP: usize = HOST + 128;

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
    slow: Vec<exact::Slow>,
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
            out: Image::new(8192 + source + source / 4),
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
            self.external(0xe8, host(Host::Freeze));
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
        if f.arity() != 1 || self.carry(id, f).is_none() {
            let mark = (
                self.out.position(),
                self.calls.len(),
                self.literals.len(),
                self.data.len(),
            );
            self.frame = f.arity() > ARGS;
            self.slow.clear();
            if !self.function(id, f) {
                self.out.rewind(mark.0);
                self.calls.truncate(mark.1);
                self.literals.truncate(mark.2);
                self.data.truncate(mark.3);
                self.arrivals.clear();
                self.loops.clear();
                self.restarts.clear();
                self.frame = true;
                self.slow.clear();
                self.function(id, f);
            }
        }
        self.starts[id] = narrow(self.out.position());
        self.slow_paths();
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
        fits(entry);
        let mut host = None;
        let mut heap = None;
        for at in self.calls {
            let at = wide(at);
            let target = wide(self.out.read(at));
            let start = if target < HOST {
                wide(self.starts[target])
            } else {
                let (pos, code, first, skip) = if target < HEAP {
                    (&mut host, HOST_CODE, HOST, 0)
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

    fn alloc(&mut self, fields: &[Val], mask: u8, v: Val) {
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
            self.calls.push(narrow(next + 4));
        }
    }

    // Read memory into a value's home.
    fn load(&mut self, v: Val, from: Rm) {
        if let Loc::Xmm(x) = self.homes.loc(v) {
            return self.sse(0xf2, LOAD_DOUBLE, x, from);
        }
        let r = self.output(v);
        self.give(v, r);
        self.op(LOAD, r, from);
    }

    // The address of an item, once `locate` has run. Items follow the length word.
    fn item(&self, list: Val, index: Val) -> Rm {
        let list = self.input(list, RAX);
        if let Loc::Num(n @ 0..1024) = self.homes.loc(index) {
            return Rm::Mem(list, 8 + 8 * n);
        }
        Rm::Index(list, self.input(index, R14), 3, 8)
    }

    fn locate(&mut self, list: Val, index: Val) {
        if !matches!(self.homes.loc(index), Loc::Num(0..1024)) {
            self.fetch(index, R14);
        }
        self.fetch(list, RAX);
    }

    fn store(&mut self, list: Val, index: Val, item: Val) {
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

    // Stop and return false if the function needs a frame that its returns,
    // Return false if the function turns out to need a frame. Its returns are
    // already written without one, so the caller has to start over.
    fn function(&mut self, id: usize, f: &Ssa) -> bool {
        self.homes.begin(f);
        self.returns.resize(f.blocks.len(), false);
        self.labels.resize(f.blocks.len(), 0);
        for (index, block) in f.blocks.iter().enumerate().rev() {
            let returns = returning(f, index, &self.returns);
            self.returns[index] = returns;
            // Jumps skip a join that only forwards its values.
            if index > 0
                && f.forwards(block)
                && !matches!(block.end, End::Jump(to, _) if to.index() < index)
            {
                self.labels[index] = self.out.position();
                continue;
            }
            let mut code = &f.code[block.range()];
            match block.end {
                End::Return(args) | End::Jump(_, args) if returns => {
                    code = self.leave(id, f, code, f.args(args));
                }
                End::Return(_) => unreachable!("every return ends the function"),
                End::Branch(test, yes, no) => code = self.branch(index, code, test, yes, no),
                End::Jump(to, args) => self.edge(f, index, destination(f, to), f.args(args)),
            }
            for i in (0..code.len()).rev() {
                self.instruction(f, code, i);
            }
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
            if self.homes.frame != 0 && !self.frame {
                return false;
            }
            self.labels[index] = self.out.position();
        }
        self.start(f);
        true
    }

    // Move the parameters to their homes and set up the frame.
    fn start(&mut self, f: &Ssa) {
        let params = f.blocks[0].params().enumerate();
        if self.restarts.is_empty() {
            for (i, p) in params {
                self.queue(self.homes.loc(p), argument(i));
            }
        } else {
            for (i, p) in params {
                self.queue(self.homes.loc(p), self.entry[i]);
            }
            self.shuffle();
            let start = self.out.position();
            for at in self.restarts.drain(..) {
                self.out.patch(at, start);
            }
            for i in 0..f.arity() {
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
    fn leave<'a>(&mut self, id: usize, f: &'a Ssa, code: Insts<'a>, results: &[Val]) -> Insts<'a> {
        if let Some((before, target, args)) = tail(f, code, results) {
            if target == id {
                if self.restarts.is_empty() {
                    self.entry.clear();
                    arrive(
                        &mut self.homes,
                        Val::new(0),
                        args,
                        u32::MAX,
                        &mut self.entry,
                    );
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
            && v == results[0]
            && !matches!(inst, Inst::Num(_))
        {
            self.homes.set(v, Loc::Reg(RAX));
        }
        for (&v, r) in results.iter().zip([RAX, R14]) {
            let from = self.homes.read(v, 0);
            self.queue(Loc::Reg(r), from);
        }
        self.shuffle();
        code
    }

    fn arguments(&mut self, args: &[Val]) {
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

    fn edge(&mut self, f: &Ssa, index: usize, to: BlockId, values: &[Val]) {
        let target = &f.blocks[to.index()];
        if to.index() < index {
            return self.repeat(f, index, to.index(), values);
        }
        if !falls_through(f, index, to.index()) {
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
        // Values from outside need the same register in the whole loop.
        // Parameters that nothing reads need none.
        let mut used = 0_u32;
        let homes = &mut self.homes;
        let mut read = |v: Val| match v.index().checked_sub(first.index()) {
            None => homes.outside(v),
            Some(p) if p < values.len() => used |= 1 << p.min(31),
            Some(_) => {}
        };
        // Loops inside this one choose first.
        for nested in [true, false] {
            let mut inner = usize::MAX;
            for i in (header..=index).rev() {
                let block = &f.blocks[i];
                if let End::Jump(to, _) = block.end
                    && to.index() <= i
                    && i != index
                {
                    inner = inner.min(to.index());
                }
                if (i >= inner) == nested {
                    for (_, inst) in &f.code[block.range()] {
                        inst.inputs(&f.operands, &mut read);
                    }
                    match block.end {
                        End::Branch(v, ..) => read(v),
                        End::Jump(_, args) | End::Return(args) if i != index => {
                            f.args(args).iter().copied().for_each(&mut read);
                        }
                        _ => {}
                    }
                }
                if i == inner {
                    inner = usize::MAX;
                }
            }
        }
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
                for x in [list, index, item] {
                    self.homes.read(x, 0);
                }
                return self.store(list, index, item);
            }
            Inst::Call(target, args) => {
                return self.call(v, target.index(), f.args(args), WORDS | DOUBLES);
            }
            Inst::Host(routine, args) => {
                return self.call(v, host(routine), f.args(args), WORDS);
            }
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
                self.homes.read(a, home.register().unwrap_or(0));
                self.homes.read(b, 0);
                match op {
                    _ if op.compares() => self.comparison(op, a, b, v),
                    Bin::To if !self.homes.double(v) => self.convert(a, v),
                    _ if self.homes.double(v) && op != Bin::Xor => self.float(op, a, b, v),
                    Bin::Div | Bin::Rem => {
                        // Adjacent / and % need only one divide.
                        let ready = i > 0
                            && matches!(code[i - 1].1, Inst::Binary(prev, x, y)
                                if (x, y) == (a, b) && matches!((prev, op),
                                    (Bin::Div, Bin::Rem) | (Bin::Rem, Bin::Div)))
                            && self.homes.loc(code[i - 1].0) != Loc::None;
                        self.divide(op, a, b, v, ready);
                    }
                    _ if self.homes.ty(v).exact() => self.exact(op, a, b, v),
                    // A product that only adds to an index.
                    Bin::Mul if self.homes.ty(a).exact() || self.homes.ty(b).exact() => {
                        self.exact(op, a, b, v);
                    }
                    Bin::Shl | Bin::Shr => self.shift(op, a, b, v),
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
            Inst::Alloc(fields, mask) => self.alloc(f.args(fields), mask, v),
            Inst::Numeral(first, end) => {
                let r = self.output(v);
                self.give(v, r);
                let digits = &f.literals[wide(first)..wide(end)];
                if self.homes.ty(v).exact() {
                    self.numeral(r, digits);
                } else {
                    self.number(r, digits[0]);
                }
            }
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
                self.homes.read(list, 0);
                self.homes.read(index, 0);
                self.load(v, self.item(list, index));
                self.locate(list, index);
            }
            _ => unreachable!(),
        }
    }

    fn call(&mut self, v: Val, target: usize, args: &[Val], changed: u32) {
        let home = self.homes.loc(v);
        self.homes.release(home);
        let saved = self.homes.held() & changed;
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
fn tail<'a>(f: &'a Ssa, code: Insts<'a>, results: &[Val]) -> Option<(Insts<'a>, usize, &'a [Val])> {
    let mut last = code
        .iter()
        .enumerate()
        .rev()
        .filter(|c| !matches!(c.1.1, Inst::Num(_)));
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
    (v == results[0] && args.len() <= f.arity()).then(|| (&code[..i], target, f.args(args)))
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
