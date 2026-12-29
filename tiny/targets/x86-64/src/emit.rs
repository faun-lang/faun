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
use exact::Exact;
use faun_tiny::ssa::{Bin, Host, Inst, Val, fits, narrow, wide};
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
const PAIRED_DIVIDE: bool = true;
const EQUAL: u8 = 4;
const BELOW: u8 = 2;
const BELOW_EQUAL: u8 = 6;
const LESS_EQUAL: u8 = 14;
const RESULT: u8 = RAX;
const RESULTS: [Loc; 3] = [Loc::Reg(RESULT), Loc::Reg(R14), Loc::Double(0)];
const LESS: u8 = 12; // the condition code of a signed comparison
const HEAP_WORDS: i32 = 5;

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
#[path = "../../select.rs"]
mod select;
use flow::Loop;
use select::Insts;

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
    slow: Vec<exact::Slow>,
}

fn word(bytes: &[u8], at: usize) -> usize {
    wide(u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()))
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
        // Reserve 64 KiB for printed text, and store the address of its length.
        self.put([0x49, 0x89, 0x67, 0xd8]); // mov [r15-40],rsp
        self.put([0x6a, 0]);
        self.put([0x48, 0x81, 0xec, 0, 0, 1, 0]); // sub rsp,65536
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
                wide(self.functions[target].0)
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
        headers(self.out.written(), entry, 62, 4096); // EM_X86_64
        self.out.written()
    }

    fn write_field(&mut self, x: Val, offset: i32) {
        self.op(STORE, self.input(x, R14), Rm::Mem(RAX, offset));
        self.fetch(x, R14);
    }

    fn allocate(&mut self, mask: i64, size: i64) {
        self.homes.written |= ALLOCATE;
        let saved = self.homes.held() & ALLOCATE;
        self.restore(saved);
        self.external(0xe8, host(Host::Record));
        self.number(REGS[1], size);
        self.number(REGS[0], mask);
        self.save(saved);
    }

    fn external(&mut self, opcode: u8, target: usize) {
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

    fn tail_call(&mut self, inst: Inst, args: &[Val], stride: Option<u8>) -> bool {
        let (target, changed) = match inst {
            Inst::Call(fun, _) => (fun.index(), self.changes(fun.index())),
            Inst::Host(routine, _) => (host(routine), WORDS),
            _ => unreachable!(),
        };
        self.external(0xe9, target);
        self.drop_frame();
        self.homes.written |= changed;
        self.arguments(args, target < HOST, stride);
        true
    }

    fn drop_frame(&mut self) {
        if self.frame {
            self.put([0xc9]);
        }
    }

    fn ret(&mut self) {
        self.put([0xc3]);
    }

    fn arguments(&mut self, args: &[Val], native: bool, stride: Option<u8>) {
        if let Some(size) = stride {
            self.number(STRIDE, size.into());
        }
        self.pass(args, native);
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

    fn direct(&mut self, value: Val, target: usize, args: &[Val]) {
        self.call(value, target, args, self.changes(target), None);
    }

    fn host(&mut self, op: Host, v: Val, args: &[Val], stride: Option<u8>) {
        if v != Val::NONE {
            return self.call(v, host(op), args, WORDS, stride);
        }
        let from = self.homes.read(args[0], 0);
        self.external(0xe8, host(op));
        self.copy(Loc::Reg(RAX), from);
    }

    fn global(&mut self, value: Val, slot: u16) {
        let offset = if slot == 0 {
            0
        } else {
            -8 * (HEAP_WORDS + i32::from(slot))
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
