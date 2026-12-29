//! Private calling convention: first six arguments in registers, results in rax, r14 and xmm0, argc at `[r15]`.
//! Each value gets its own register or frame slot. The caller saves the live
//! registers that the callee can change.
//! One walk over each function, from its end to its start, assigns registers and writes code.

mod arith;
mod exact;
#[path = "../../homes.rs"]
mod homes;
mod x86;

use crate::elf::{BASE, HEADERS, headers};
use faun_tiny::Emitter;
use faun_tiny::ssa::{Bin, End, FunId, Host, Inst, Repr, Ssa, Val, fits, literal, narrow, wide};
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
pub(super) type Mask = u32;
pub(super) const SPARE: u32 = 8;
const RESULTS: [Loc; 3] = [Loc::Reg(RAX), Loc::Reg(R14), Loc::Double(0)];
const LESS: u8 = 12; // the condition code of a signed comparison
const HEAP_WORDS: i32 = 4;

// In an unresolved call the last 256 numbers refer to the table in host.s.
const HOST: usize = 0xffff_ff00;

// The registers that allocating a record changes: rax, rcx, rsi, rdi and r13.
const ALLOCATE: u32 = 1 << 13 | 1 << 7 | 1 << 6 | 1 << 1 | 1;

#[expect(clippy::as_conversions, reason = "The table is in the enum's order.")]
const fn host(routine: Host) -> usize {
    HOST + routine as usize
}

#[path = "../../carry.rs"]
mod carry;
#[path = "../../flow.rs"]
mod flow;
use flow::Loop;

/// Positions in the output are distances from its end.
#[derive(Default)]
pub(crate) struct Code {
    out: Image,
    constants: Vec<usize>,
    starts: Vec<u32>,
    /// The registers that each function changes.
    changed: Vec<Mask>,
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
        self.external(0xe8, 0);
        // A constant is emitted after the constants it reads.
        for id in std::mem::take(&mut self.constants).into_iter().rev() {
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

    fn record(&mut self, fields: &[Val], mask: i64, v: Val) {
        for &x in fields {
            self.homes.read(x, 0);
        }
        self.give(v, RAX);
        for (i, &x) in fields.iter().enumerate().rev() {
            self.op(STORE, self.input(x, R14), Rm::Mem(RAX, field(i)));
            self.fetch(x, R14);
        }
        self.homes.written |= ALLOCATE;
        let saved = self.homes.held() & ALLOCATE;
        self.restore(saved);
        self.external(0xe8, host(Host::Record));
        self.number(REGS[1], 24 + 8 * i64::try_from(fields.len()).unwrap());
        self.number(REGS[0], mask);
        self.save(saved);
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
        if let Loc::Double(x) = self.homes.loc(v) {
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
            Loc::Double(x) => self.sse(0xf2, STORE_DOUBLE, x, to),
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

    const fn position(&self) -> usize {
        self.out.position()
    }

    fn patch(&mut self, at: usize, to: usize) {
        self.out.patch(at, to);
    }

    fn prologue(&mut self) {
        if self.homes.frame != 0 {
            self.group(5, Rm::Reg(4), self.homes.frame);
        }
        self.put([0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp,rsp
    }

    // Return, or replace a call by a jump. Give back the code that comes before.
    fn leave<'a>(&mut self, f: &'a Ssa, code: Insts<'a>, results: &[Val]) -> Insts<'a> {
        if let Some((before, target, args, stride)) = tail(f, code, results) {
            self.external(0xe9, target);
            if self.frame {
                self.put([0xc9]);
            }
            self.homes.written |= if target < HOST {
                self.changes(target, args)
            } else {
                WORDS
            };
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

    fn repeat_step(&mut self) -> usize {
        self.put([0xc3]);
        let repeat = self.back(Some(3)); // no borrow
        self.group(5, Rm::Reg(REGS[0]), 1);
        repeat
    }

    fn check_seed(&mut self, width: u8) {
        self.put([0x73, 1, 0xc3]); // return on borrow
        self.group(5, Rm::Reg(REGS[0]), i32::from(width));
    }

    fn jump_if_zero(&mut self, test: Val, target: usize) {
        self.jump(Some(4), target);
        self.homes.read(test, 0);
        let r = self.input(test, RAX);
        self.op(0x85, r, Rm::Reg(r));
        self.fetch(test, RAX);
    }

    fn instruction(&mut self, f: &Ssa, code: Insts<'_>, index: usize) {
        let (value, inst) = code[index];
        let home = (value != Val::NONE).then(|| self.homes.loc(value));
        let home = home.unwrap_or(Loc::None);
        self.homes.release(home);
        match inst {
            Inst::Host(op, a) if value == Val::NONE => self.reference(f.args(a)[0], op),
            Inst::Store(list, at, item) => self.store(list, at, item),
            Inst::Call(target, args) => {
                let (target, args) = (target.index(), f.args(args));
                self.call(value, target, args, self.changes(target, args), None);
            }
            Inst::Host(routine, args) => {
                let (args, stride) = (f.args(args), f.stride(code[index]));
                self.call(value, host(routine), args, WORDS, stride);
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
        self.homes.written |= changed;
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
            self.changed.resize(id + 1, WORDS | DOUBLES);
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
            self.changed[id] = self.homes.written;
        }
        self.starts[id] = narrow(self.out.position());
        self.slow_paths();
    }

    fn finish(&mut self) -> &[u8] {
        self.link()
    }
}

/// Instructions and the values they define.
type Insts<'a> = &'a [(Val, Inst)];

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
