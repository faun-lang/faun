//! Private calling convention: first six arguments in registers, results in rax, r14 and xmm0, argc at `[r15]`.
//! Each value gets its own register or frame slot. The caller saves the live
//! registers that the callee can change.
//! One walk over each function, from its end to its start, assigns registers and writes code.

mod arith;
mod exact;
#[path = "../../homes.rs"]
mod homes;
mod x86;

use crate::elf::{HEADERS, headers};
use crate::runtime::{ARGC, Callee, GLOBALS, LINUX, Own as Exact};
use faun_tiny::ssa::{Bin, Host, Val, fits, narrow, wide};
use homes::{DOUBLES, Homes, Loc, WORDS, argument};
use x86::Image;
use x86::{
    LEA, LOAD, LOAD_BYTE, LOAD_DOUBLE, LOAD_SHORT, R14, R15, RAX, Rm, STORE, STORE_BYTE,
    STORE_DOUBLE,
};

// The first five also pass arguments to C after the heap in rdi.
const REGS: [u8; 11] = [6, 2, 1, 8, 9, 7, 10, 11, 3, 12, 13];
const ARGS: usize = 6;
const HEAP: u8 = R15;
const C_ARG: u8 = 7;
pub(super) type Mask = u32;
pub(super) const SPARE: u32 = 8;
const PAIRED_DIVIDE: bool = true;
const EQUAL: u8 = 4;
const BELOW: u8 = 2;
const BELOW_EQUAL: u8 = 6;
const LESS_EQUAL: u8 = 14;
const RESULT: u8 = RAX;
const RESULTS: [Loc; 3] = [Loc::Reg(RESULT), Loc::Reg(R14), Loc::Double(0)];
const LESS: u8 = 12; // the condition code of a signed comparison
// C preserves rbx, rbp and r12 to r15. A QUICK routine also preserves
// the other words, apart from r11 and the registers we put arguments in.
const C: u32 = 0xfc6 | DOUBLES;
const QUICK: u32 = 0x8c4 | DOUBLES;

#[path = "../../carry.rs"]
mod carry;
#[path = "../../flow.rs"]
mod flow;
#[path = "../../select.rs"]
mod select;
use flow::Loop;
use select::{Insts, Slow};

/// Positions in the output are distances from its end.
#[derive(Default)]
pub(crate) struct Code {
    out: Image,
    constants: Vec<usize>,
    /// Entry position and registers changed by each function.
    functions: Vec<(u32, Mask)>,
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
    slow: Vec<Slow>,
}

impl Code {
    /// Allow room for the runtime and a few bytes of code per source byte.
    pub(crate) fn new(source: usize) -> Self {
        Self {
            out: Image::new(LINUX.len() + 3 * source),
            ..Self::default()
        }
    }

    fn startup(&mut self) {
        self.start_program();
        self.copy(Loc::Reg(4), Loc::Reg(RAX));
        self.copy(Loc::Reg(R15), Loc::Reg(RAX));
        self.call(Exact::Start);
        self.copy(Loc::Reg(7), Loc::Reg(4));
    }

    /// Add the startup code and the runtime, and return the executable.
    fn link(&mut self) -> &[u8] {
        self.startup();
        let entry = self.out.position();
        fits(entry);
        self.out.slice(LINUX);
        for at in std::mem::take(&mut self.calls) {
            let at = wide(at);
            let target = Callee(wide(self.out.read(at)));
            let start = if let Some(id) = target.routine() {
                let offset = wide(u32::from_le_bytes(LINUX[4 * id..][..4].try_into().unwrap()));
                debug_assert_ne!(offset, 0);
                entry + LINUX.len() - offset
            } else {
                wide(self.functions[target.0].0)
            };
            self.out.patch(at, start);
        }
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
        headers(self.out.written(), entry, 62, 4096); // EM_X86_64
        self.out.written()
    }

    fn write_field(&mut self, x: Val, offset: i32) {
        self.op(STORE, self.input(x, R14), Rm::Mem(RAX, offset));
        self.fetch(x, R14);
    }

    const fn saved(&mut self, changed: u32) -> u32 {
        self.homes.written |= changed;
        self.homes.held() & changed
    }

    fn call(&mut self, callee: impl Into<Callee>) {
        self.go(callee.into(), true);
    }

    fn go(&mut self, Callee(target): Callee, call: bool) {
        let opcode = if call { 0xe8 } else { 0xe9 };
        let next = self.out.position();
        // Store an unresolved target directly in the displacement until patching.
        let (delta, known) = match self.functions.get(target) {
            Some(&(start, _)) if start != 0 => (next.wrapping_sub(wide(start)), true),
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
    fn item(&self, list: Val, index: Val, field: u8) -> (Rm, u8) {
        let size = self.stride(list);
        let list = self.input(list, RAX);
        let first = 8 + 8 * i32::from(field);
        match self.homes.loc(index) {
            Loc::Num(-1) => (Rm::Mem(list, 0), 8),
            Loc::Num(n @ 0..1024) => (Rm::Mem(list, first + i32::from(size) * n), size),
            _ => (Rm::Index(list, self.input(index, R14), size, first), size),
        }
    }

    fn locate(&mut self, list: Val, index: Val) {
        if !matches!(self.homes.loc(index), Loc::Num(-1..1024)) {
            self.fetch(index, R14);
        }
        self.fetch(list, RAX);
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

    fn store(&mut self, (list, index, i): (Val, Val, u8), item: Val) {
        for input in [list, index, item] {
            self.homes.read(input, 0);
        }
        let (to, size) = self.item(list, index, i);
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

    fn drop_frame(&mut self) {
        if self.frame {
            self.put([0xc9]);
        }
    }

    fn ret(&mut self) {
        self.put([0xc3]);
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

    fn host(&mut self, op: Host, v: Val, args: &[Val], stride: Option<u8>) {
        if let (Host::RotateRight, &[x, n]) = (op, args) {
            self.homes.read(x, 0);
            self.homes.read(n, 0);
            self.give(v, RAX);
            self.put([0xd3, 0xc8, 0x59]); // ror eax,cl; pop rcx
            self.copy(Loc::Reg(1), self.homes.loc(n));
            self.copy(Loc::Reg(RAX), self.homes.loc(x));
            self.put([0x51]); // push rcx
            return;
        }
        self.runtime(op, v, args, stride);
    }

    fn global(&mut self, value: Val, slot: u16) {
        let offset = if slot == 0 {
            ARGC
        } else {
            GLOBALS + 8 * (i32::from(slot) - 1)
        };
        self.load(value, Rm::Mem(R15, offset), 8);
    }

    fn memory_at(&self, base: Val, offset: i32) -> Rm {
        Rm::Mem(self.input(base, RAX), offset)
    }

    fn tag_pointer(&mut self, reg: u8) {
        self.put([62]);
        self.encode(0x48, 0x0fba, 5, Rm::Reg(reg));
    }

    fn address(&mut self, reg: u8, at: usize) {
        self.op(LEA, reg, Rm::Image(at));
    }

    fn pop_args(&mut self, count: usize) -> i32 {
        if count > 0 {
            self.group(0, Rm::Reg(4), 8 * i32::try_from(count).unwrap());
        }
        0
    }

    fn push_args(&mut self, stack: &[Val], _: i32) {
        for &x in stack {
            if let loc @ Loc::Slot(_) = self.homes.read(x, 0) {
                self.encode(0x40, 0xff, 6, self.rm(loc));
            } else {
                self.stack(0x50, self.input(x, R14));
                self.fetch(x, R14);
            }
        }
    }
}
