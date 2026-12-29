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
use faun_tiny::ssa::{FunId, Host, Inst, Val, fits, narrow, wide};

/// Arguments use the first of these. C routines keep the last ones, which
/// values get first.
pub(super) const REGS: [u8; 24] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27,
];
pub(super) const ARGS: usize = 7;
pub(super) type Mask = u64;
pub(super) const SPARE: u32 = 12;
const PAIRED_DIVIDE: bool = false;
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
#[path = "../../select.rs"]
mod select;
use flow::Loop;
use select::Insts;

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
    fn link(&mut self) -> &[u8] {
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
        &self.image
    }

    /// The registers to save around a call that changes these.
    pub(super) const fn saved(&mut self, changed: u64) -> u64 {
        self.homes.written |= changed;
        let link = if self.frame { 0 } else { 1 << LINK };
        self.homes.held() & changed | link
    }

    fn write_field(&mut self, x: Val, offset: i32) {
        self.put_item(x, (X0, offset), X17, 8);
    }

    fn allocate(&mut self, mask: i64, size: i64) {
        let saved = self.saved(QUICK);
        self.restore(saved);
        self.call(Host::Record);
        self.number(2, size);
        self.number(1, mask);
        self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        self.save(saved);
    }

    // Read memory into a value's home.
    fn load(&mut self, v: Val, (from, offset): (u8, i32), size: u8) {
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

    fn locate(&mut self, list: Val, index: Val) {
        if !matches!(self.homes.loc(index), Loc::Num(-1..1024)) {
            let (base, index_register) = (self.input(list, X0), self.input(index, X17));
            let scale = self.stride(list).trailing_zeros();
            self.op(shifted_left(ADD, scale), X17, base, index_register);
            self.fetch(index, X17);
        }
        self.fetch(list, X0);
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

    fn tail_call(&mut self, inst: Inst, args: &[Val], stride: Option<u8>) -> bool {
        let target = match inst {
            Inst::Call(fun, _) => Callee(fun.index()),
            Inst::Host(Host::Floor | Host::RotateRight, _) => return false,
            Inst::Host(routine, _) => routine.into(),
            _ => unreachable!(),
        };
        self.go(target, false);
        self.drop_frame();
        self.homes.written |= if target.routine().is_none() {
            self.changes(target.0, args)
        } else {
            C
        };
        self.arguments(args, target, stride);
        true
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
        self.pass(args, native);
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

    fn direct(&mut self, value: Val, target: FunId, args: &[Val]) {
        self.call_with(
            value,
            Callee(target.index()),
            args,
            self.changes(target.index(), args),
            None,
        );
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

    fn global(&mut self, value: Val, slot: u16) {
        let offset = if slot == 0 {
            ARGC
        } else {
            GLOBALS + 8 * (i32::from(slot) - 1)
        };
        self.load(value, (HEAP, offset), 8);
    }

    fn memory_at(&self, base: Val, offset: i32) -> (u8, i32) {
        (self.input(base, X0), offset)
    }

    fn tag_pointer(&mut self, reg: u8) {
        self.set_bits(reg, 1 << 62);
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
