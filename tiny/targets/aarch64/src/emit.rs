//! The private calling convention: the first seven arguments from x1, where C
//! has them after the heap, and results in x0, x17 and d0. Doubles have the
//! same numbers from d2. The caller saves the registers in use that the
//! callee can change, and the link register too in a function without a frame.
//!
//! Each value gets its own register or frame slot. One walk over each function,
//! from its end to its start, assigns registers and writes code.
use crate::System;
use crate::encode::{
    ADD, FLOOR, FRAME, HEAP, LESS, LINK, LOAD, LOAD_BYTE, LOAD_DOUBLE, LOAD_HALF, LOAD_SHORT,
    NO_BORROW, POP_PAIR, PUSH_PAIR, ROTATE, SP, STORE, STORE_BYTE, STORE_DOUBLE, STORE_HALF,
    STORE_SHORT, SUBS, WIDE, X0, X17, ZERO, shifted_left,
};
use crate::exact::Slow;
use crate::homes::{DOUBLES, Homes, Loc, WORDS, argument};
use crate::runtime::{ARGC, Callee, GLOBALS, Own};
use faun_tiny::Emitter;
use faun_tiny::ssa::{Bin, End, FunId, Host, Inst, Repr, Ssa, Val, fits, literal, narrow, wide};

/// Arguments use the first of these. C routines keep the last ones, which
/// values get first.
pub(super) const REGS: [u8; 24] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27,
];
pub(super) const ARGS: usize = 7;
pub(super) type Mask = u64;
pub(super) const SPARE: u32 = 12;
const RESULTS: [Loc; 3] = [Loc::Reg(X0), Loc::Reg(X17), Loc::Double(0)];

/// The registers that a C routine can change.
pub(super) const C: u64 = WORDS & 0xffff | 0xffff_00ff << 32;
/// The ones that a routine marked `QUICK` can change.
const QUICK: u64 = C & !0xfe00;

const fn routine_changes(routine: Host) -> u64 {
    match routine {
        Host::Record
        | Host::Hold
        | Host::Drop
        | Host::Manage
        | Host::ShareItems
        | Host::TakeItem => QUICK,
        _ => C,
    }
}

#[path = "../../carry.rs"]
mod carry;
#[path = "../../flow.rs"]
mod flow;
use flow::Loop;

/// Positions in the output are distances from its end, in instructions.
pub(super) struct Code {
    system: System,
    /// Instructions, from the last to the first.
    pub(super) out: Vec<u32>,
    constants: Vec<usize>,
    pub(super) starts: Vec<u32>,
    /// The registers that each function changes.
    changed: Vec<Mask>,
    /// The calls and jumps to a function that hadn't arrived.
    pub(super) calls: Vec<u32>,
    labels: Vec<usize>,
    pub(super) homes: Homes,
    pub(super) moves: Vec<(Loc, Loc)>,
    /// Where jumps back to an open loop put each parameter.
    arrivals: Vec<Loc>,
    loops: Vec<Loop>,
    pub(super) data: Vec<u8>,
    /// The instructions with an address in `data`, and the offset.
    pub(super) pages: Vec<(u32, u32)>,
    pub(super) frame: bool,
    pub(super) slow: Vec<Slow>,
    image: Vec<u8>,
}

fn field(index: usize) -> i32 {
    8 + 8 * i32::try_from(index).unwrap()
}

impl Code {
    /// Allow room for a few bytes of code per source byte.
    pub(super) fn new(system: System, source: usize) -> Self {
        Self {
            system,
            out: Vec::with_capacity(1024 + source),
            constants: vec![],
            starts: vec![],
            changed: vec![],
            calls: vec![],
            labels: vec![],
            homes: Homes::default(),
            moves: vec![],
            arrivals: vec![],
            loops: vec![],
            data: vec![],
            pages: vec![],
            frame: false,
            slow: vec![],
            image: vec![],
        }
    }

    fn startup(&mut self) {
        self.call(Own::Exit);
        self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        self.copy(Loc::Reg(1), Loc::Reg(X0));
        self.call(Callee(0));
        // A constant is emitted after the constants it reads.
        for id in std::mem::take(&mut self.constants).into_iter().rev() {
            self.call(Host::Freeze);
            self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
            self.copy(Loc::Reg(1), Loc::Reg(X0));
            self.call(Callee(id));
        }
        self.copy_stack(SP, HEAP);
        self.copy(Loc::Reg(HEAP), Loc::Reg(X0));
        self.call(Own::Start);
        if self.system == System::Linux {
            self.copy_stack(X0, SP);
        }
    }

    /// Add the startup code, the runtime and the constants.
    fn link(&mut self) {
        self.startup();
        let runtime = self.system.runtime();
        for at in std::mem::take(&mut self.calls) {
            let at = wide(at);
            let callee = Callee(wide(self.out[at - 1] & 0x3ff_ffff));
            if let Some(routine) = callee.routine() {
                // The runtime comes after the code.
                let start = &runtime[4 * routine..][..4];
                let start = wide(u32::from_le_bytes(start.try_into().unwrap()));
                debug_assert!(start != 0, "the runtime has no routine {routine}");
                self.patch_routine(at, start / 4);
            } else {
                self.patch(at, wide(self.starts[callee.0]));
            }
        }
        let headers = self.system.headers();
        let end = headers + 4 * self.out.len();
        let data = (end + runtime.len()).next_multiple_of(8);
        for (at, offset) in std::mem::take(&mut self.pages) {
            let at = wide(at);
            let (from, to) = (end - 4 * at, data + wide(offset));
            fits(to);
            let page = narrow((to >> 12) - (from >> 12));
            self.out[at - 1] |= (page & 3) << 29 | page >> 2 << 5;
            // The next instruction adds the offset in the page. A load counts
            // it in words.
            let next = &mut self.out[at - 2];
            let scale = if *next >> 22 == LOAD_DOUBLE >> 22 {
                3
            } else {
                0
            };
            *next |= narrow(to & 0xfff) >> scale << 10;
        }
        self.image.reserve(data + self.data.len() + (1 << 16));
        self.image.resize(headers, 0);
        let code = self.out.iter().rev().flat_map(|word| word.to_le_bytes());
        self.image.extend(code);
        self.image.extend(runtime);
        self.image.resize(data, 0);
        self.image.extend(&self.data);
        self.system.finish(&mut self.image);
    }

    /// The registers to save around a call that changes these.
    pub(super) const fn saved(&mut self, changed: u64) -> u64 {
        self.homes.written |= changed;
        let link = if self.frame { 0 } else { 1 << LINK };
        self.homes.held() & changed | link
    }

    fn record(&mut self, fields: &[Val], mask: i64, v: Val) {
        for &x in fields {
            self.homes.read(x, 0);
        }
        self.give(v, X0);
        for (i, &x) in fields.iter().enumerate().rev() {
            self.put_item(x, (X0, field(i)), X17, 8);
        }
        let saved = self.saved(QUICK);
        self.restore(saved);
        self.call(Host::Record);
        self.number(2, 24 + 8 * i64::try_from(fields.len()).unwrap());
        self.number(1, mask);
        self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        self.save(saved);
    }

    // Read memory into a value's home.
    fn load(&mut self, v: Val, from: u8, offset: i32, size: u8) {
        if let Loc::Double(x) = self.homes.loc(v) {
            return self.memory(LOAD_DOUBLE, x, from, offset);
        }
        let r = self.output(v);
        self.give(v, r);
        let op = match size {
            1 => LOAD_BYTE,
            2 => LOAD_SHORT,
            4 => LOAD_HALF,
            _ => LOAD,
        };
        self.memory(op, r, from, offset);
    }

    /// Write a value to memory, through a scratch register if it needs one.
    fn put_item(&mut self, v: Val, (base, offset): (u8, i32), scratch: u8, size: u8) {
        let op = match size {
            1 => STORE_BYTE,
            2 => STORE_SHORT,
            4 => STORE_HALF,
            _ => STORE,
        };
        match self.homes.loc(v) {
            Loc::Double(x) => self.memory(STORE_DOUBLE, x, base, offset),
            Loc::Num(0) => self.memory(op, ZERO, base, offset),
            loc => {
                self.memory(op, Self::source(loc, scratch), base, offset);
                self.bring(loc, scratch);
            }
        }
    }

    /// The base and offset of an item, once `locate` has run, and its size.
    /// Items follow the length word, which has index -1.
    fn item(&self, list: Val, index: Val) -> ((u8, i32), u8) {
        let size = self.stride(list);
        match self.homes.loc(index) {
            Loc::Num(-1) => ((self.input(list, X0), 0), 8),
            Loc::Num(n @ 0..1024) => ((self.input(list, X0), 8 + i32::from(size) * n), size),
            _ => ((X17, 8), size),
        }
    }

    fn stride(&self, list: Val) -> u8 {
        self.homes.ty(list).stride()
    }

    fn locate(&mut self, list: Val, index: Val) {
        if !matches!(self.homes.loc(index), Loc::Num(-1..1024)) {
            let (base, index_register) = (self.input(list, X0), self.input(index, X17));
            let scale = self.stride(list).trailing_zeros();
            self.op(shifted_left(ADD, scale), X17, base, index_register);
            self.fetch(index, X17);
        }
        self.fetch(list, X0);
    }

    fn read(&mut self, list: Val, index: Val, result: Val) {
        self.homes.read(list, 0);
        self.homes.read(index, 0);
        let ((base, offset), size) = self.item(list, index);
        self.load(result, base, offset, size);
        self.locate(list, index);
    }

    fn store(&mut self, list: Val, index: Val, item: Val) {
        for input in [list, index, item] {
            self.homes.read(input, 0);
        }
        let (to, size) = self.item(list, index);
        // The list can be in the other scratch register.
        let scratch = if to.0 == X0 { X17 } else { X0 };
        self.put_item(item, to, scratch, size);
        self.locate(list, index);
    }

    fn prologue(&mut self) {
        if self.homes.frame != 0 {
            self.move_stack(-((self.homes.frame + 15) & !15));
        }
        self.copy_stack(FRAME, SP);
        self.pair(PUSH_PAIR, FRAME, LINK, -16);
    }

    // Return, or replace a call by a jump. Give back the code that comes before.
    fn leave<'a>(&mut self, f: &'a Ssa, code: Insts<'a>, results: &[Val]) -> Insts<'a> {
        if let Some((before, target, args, stride)) = tail(f, code, results) {
            self.go(target, false);
            self.drop_frame();
            self.homes.written |= if target.routine().is_none() {
                self.changes(target.0, args)
            } else {
                C
            };
            self.arguments(args, target, stride);
            return before;
        }
        self.ret();
        self.drop_frame();
        // The last instruction can leave its result in x0.
        if let Some(&(v, inst)) = code.last()
            && v == results[0]
            && !matches!(inst, Inst::Num(_))
        {
            self.homes.set(v, Loc::Reg(X0));
        }
        for (&v, to) in results.iter().zip(RESULTS) {
            let from = self.homes.read(v, 0);
            self.queue(to, from);
        }
        self.shuffle();
        code
    }

    fn drop_frame(&mut self) {
        if self.frame {
            self.pair(POP_PAIR, FRAME, LINK, 16);
            self.copy_stack(SP, FRAME);
        }
    }

    fn arguments(&mut self, args: &[Val], callee: Callee, stride: Option<u8>) {
        if let Some(size) = stride {
            self.copy(argument(args.len(), false), Loc::Num(size.into()));
        }
        let native = callee.routine().is_none();
        if !native {
            self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        }
        for (i, &x) in args.iter().enumerate() {
            let to = argument(i, native && self.homes.double(x));
            let from = self.homes.read(x, to.register().unwrap_or(0));
            self.queue(to, from);
        }
        self.shuffle();
    }

    fn repeat_step(&mut self) -> usize {
        self.ret();
        let repeat = self.back(Some(NO_BORROW));
        self.apply(SUBS, REGS[0], REGS[0], Loc::Num(1));
        repeat
    }

    fn check_seed(&mut self, width: u8) {
        let enough = self.position();
        self.ret();
        self.jump(Some(NO_BORROW), enough);
        self.apply(SUBS, REGS[0], REGS[0], Loc::Num(width.into()));
    }

    fn jump_if_zero(&mut self, test: Val, target: usize) {
        self.homes.read(test, 0);
        let at = self.back_zero(self.input(test, X0), true);
        self.patch(at, target);
        self.fetch(test, X0);
    }

    fn instruction(&mut self, f: &Ssa, code: Insts<'_>, index: usize) {
        let (value, inst) = code[index];
        let home = (value != Val::NONE).then(|| self.homes.loc(value));
        let home = home.unwrap_or(Loc::None);
        self.homes.release(home);
        match inst {
            Inst::Store(list, at, item) => self.store(list, at, item),
            Inst::Call(target, args) => {
                let (target, args) = (target.index(), f.args(args));
                let changed = self.changes(target, args);
                self.call_with(value, Callee(target), args, changed, None);
            }
            Inst::Host(routine, args) => {
                self.host(routine, value, f.args(args), f.stride(code[index]));
            }
            Inst::Num(_) => (),
            _ if home == Loc::None => (),
            Inst::Binary(op, a, b) => self.arithmetic(op, a, b, value),
            Inst::Second => self.copy(home, RESULTS[1]),
            Inst::Third => self.copy(home, RESULTS[2]),
            Inst::Global(slot) => {
                self.load(value, HEAP, GLOBALS + 8 * (i32::from(slot) - 1), 8);
            }
            Inst::Argc => self.load(value, HEAP, ARGC, 8),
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

    fn host(&mut self, routine: Host, value: Val, args: &[Val], stride: Option<u8>) {
        match (routine, args) {
            (Host::Floor, &[x]) => {
                self.homes.read(x, 0);
                let out = self.double_output(value);
                self.copy(self.homes.loc(value), Loc::Double(out));
                self.unary(FLOOR, out, self.double_source(x, 0));
                self.bring_double(x, 0);
            }
            (Host::RotateRight, &[x, n]) => {
                self.homes.read(x, 0);
                self.homes.read(n, 0);
                let out = self.output(value);
                self.give(value, out);
                self.op(ROTATE & !WIDE, out, self.input(x, X0), self.input(n, X17));
                self.fetch(n, X17);
                self.fetch(x, X0);
            }
            _ => self.call_with(
                value,
                routine.into(),
                args,
                routine_changes(routine),
                stride,
            ),
        }
    }

    fn load_field(&mut self, value: Val, base: Val, offset: i32) {
        self.homes.read(base, 0);
        let from = self.input(base, X0);
        let size = if self.homes.ty(value) == Repr::HALF {
            4
        } else {
            8
        };
        self.load(value, from, offset, size);
        self.fetch(base, X0);
    }

    fn literal(&mut self, value: Val, inst: Inst, words: &[i64]) {
        let reg = self.output(value);
        self.give(value, reg);
        if matches!(inst, Inst::Literal(..)) {
            let size = self.stride(value);
            let at = literal(&mut self.data, words, size);
            return self.address(reg, at);
        }
        if self.homes.ty(value).exact() {
            self.set_bits(reg, 1 << 62); // the tag of a positive pointer
        } else {
            return self.number(reg, words[0]);
        }
        self.address(reg, self.data.len());
        self.data.extend(words.len().to_le_bytes());
        for word in words {
            self.data.extend(word.to_le_bytes());
        }
    }

    fn arithmetic(&mut self, op: Bin, a: Val, b: Val, result: Val) {
        let home = self.homes.loc(result);
        self.homes.read(a, home.register().unwrap_or(0));
        self.homes.read(b, 0);
        match op {
            _ if op.compares() => self.comparison(op, a, b, result),
            Bin::To if !self.homes.double(result) => self.convert(a, result),
            _ if self.homes.double(result) && op != Bin::Xor => self.float(op, a, b, result),
            Bin::Div | Bin::Rem => self.divide(op, a, b, result),
            _ if self.homes.ty(result).exact() => self.exact(op, a, b, result),
            // A product that only adds to an index.
            Bin::Mul if self.homes.ty(a).exact() || self.homes.ty(b).exact() => {
                self.exact(op, a, b, result);
            }
            Bin::Shl | Bin::Shr => self.shift(op, a, b, result),
            _ => self.binary(op, a, b, result),
        }
    }

    pub(super) fn call_with(
        &mut self,
        v: Val,
        callee: Callee,
        args: &[Val],
        changed: u64,
        stride: Option<u8>,
    ) {
        let saved = self.saved(changed);
        if v != Val::NONE {
            self.give(v, X0);
        }
        self.restore(saved);
        let (registers, stack) = args.split_at(args.len().min(ARGS));
        let size = 8 * i32::try_from(stack.len().next_multiple_of(2)).unwrap();
        self.move_stack(size);
        self.go(callee, true);
        self.arguments(registers, callee, stride);
        for (i, &x) in (0..).zip(stack) {
            self.homes.read(x, 0);
            self.put_item(x, (SP, 8 * i), X17, 8);
        }
        self.move_stack(-size);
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
        self.starts[id] = narrow(self.position());
        self.slow_paths();
    }

    fn finish(&mut self) -> &[u8] {
        self.link();
        &self.image
    }
}

/// Instructions and the values they define.
type Insts<'a> = &'a [(Val, Inst)];

// Find a call whose results the function returns unchanged.
fn tail<'a>(
    f: &'a Ssa,
    code: Insts<'a>,
    results: &[Val],
) -> Option<(Insts<'a>, Callee, &'a [Val], Option<u8>)> {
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
        Inst::Call(fun, args) => (Callee(fun.index()), args),
        // These need no call.
        Inst::Host(Host::Floor | Host::RotateRight, _) => return None,
        Inst::Host(routine, args) => (routine.into(), args),
        _ => return None,
    };
    (v == results[0] && args.len() <= f.arity().max(ARGS))
        .then(|| (&code[..i], target, f.args(args), f.stride((v, inst))))
}
