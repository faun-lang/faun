//! Private calling convention: first seven arguments in registers, results in rax, r14 and xmm0, argc at `[r15]`.
//! Each value gets its own register or frame slot. The caller saves the live
//! registers that the callee can change.
//! One walk over each function, from its end to its start, assigns registers and writes code.

mod arith;
mod counts;
mod exact;
#[path = "../../homes.rs"]
mod homes;
mod vector;
mod x86;

use crate::elf::{HEADERS, headers};
use crate::runtime::{Callee, Own as Exact};
use faun_tiny::ssa::{
    Bin, Constants, Host, REGISTER_ARGUMENTS as ARGS, Tagged, Val, fits, narrow, wide,
};
use homes::{BITS, DOUBLES, Homes, Loc, WORDS, argument};
use x86::{Image, ROOM};
use x86::{
    LEA, LOAD, LOAD_BYTE, LOAD_DOUBLE, LOAD_SHORT, R14, R15, RAX, RBP, RCX, Rm, STORE, STORE_BYTE,
    STORE_DOUBLE,
};

// Helpers take up to five arguments in the same registers.
const REGS: [u8; 11] = [6, 2, 1, 8, 9, 7, 10, 11, 3, 12, 13];
const HEAP: u8 = R15;
pub(super) type Mask = u32;
type Memory = Rm;
/// What the emitter writes and measures positions in.
pub(crate) type Unit = u8;
pub(super) const SPARE: u32 = 8;
const PAIRED_DIVIDE: bool = true;
/// Whether arithmetic compares its result with zero.
const SETS_FLAGS: bool = true;
/// Whether the scratch register can pass a value on to the next instruction.
const PASSES_ON: bool = true;
const VECTORS: bool = true;
/// Where a shift reads how far to go.
const AMOUNT: u8 = RCX;
const FRAMED: bool = false;
const EQUAL: u8 = 4;
const BELOW: u8 = 2;
const BELOW_EQUAL: u8 = 6;
const LESS_EQUAL: u8 = 14;
pub(super) const RESULT: u8 = RAX;
/// What a copy between two places in memory can use.
const SCRATCH: u8 = R14;
const RESULTS: [Loc; 4] = [
    Loc::Reg(RESULT),
    Loc::Reg(R14),
    Loc::Double(0),
    Loc::Double(1),
];
const LESS: u8 = 12; // the condition code of a signed comparison
pub(super) const PRIMITIVE: u32 = 0x346; // rsi, rdx, rcx, r8 and r9
const RETURN_ADDRESS: Mask = 0;
#[path = "../../choose.rs"]
mod choose;
#[path = "../../flow.rs"]
mod flow;
#[path = "instructions.rs"]
mod instructions;
#[path = "../../link.rs"]
mod link;
#[path = "../../memory.rs"]
mod memory;
#[path = "../../primitives.rs"]
mod primitives;
#[path = "../../select.rs"]
mod select;
#[path = "../../update.rs"]
mod update;
use choose::Choice;
use flow::{Loop, Miss, Test};
use link::Start;
use memory::Dead;
pub use primitives::Helper;
pub(crate) use primitives::table;
use select::{Insts, Slow};

/// Positions in the output are distances from its end.
#[derive(Default)]
pub(crate) struct Code {
    helpers: &'static [Helper],
    out: Image,
    constants: Vec<usize>,
    /// Entry position, registers changed and incoming registers of each function.
    functions: Vec<(u32, Mask, Option<[u8; ARGS]>)>,
    calls: Vec<u32>,
    labels: Vec<usize>,
    /// The registers that each block reads before it writes them.
    needs: Vec<Mask>,
    homes: Homes,
    moves: Vec<(Loc, Loc)>,
    /// Where jumps back to an open loop put each parameter.
    arrivals: Vec<Loc>,
    /// Where tail calls to this function put its arguments, if there are any.
    steps: Vec<Loc>,
    loops: Vec<Loop>,
    data: Vec<u8>,
    literals: Vec<u32>,
    frame: bool,
    slow: Vec<Slow>,
    misses: Vec<Miss>,
    dead: Vec<Dead>,
    /// What the block above the arms left out last chooses between.
    choice: Option<Choice>,
    /// The operands that the next instruction to write has to give back.
    pub(crate) takes: u8,
    /// Whether the current block has vectors.
    pub(crate) vectors: bool,
    /// Whether the instruction after a division gives its other result.
    paired: bool,
    /// The room that tail calls to this function leave for its first test, and that test.
    room: usize,
    test: Option<Test>,
    /// The function that the code comes from.
    caller: usize,
    start: Start,
    tagged: Tagged,
}

impl Code {
    /// Allow room for the runtime and a few bytes of code per source byte.
    pub(crate) fn new(helpers: &'static [Helper], source: usize) -> Self {
        Self {
            helpers,
            out: Image::new(512 + 3 * source),
            ..Self::default()
        }
    }

    fn append(&mut self, code: &[Unit]) {
        self.out.slice(code);
    }
    fn written(&mut self) -> &[Unit] {
        self.out.written()
    }
    fn pending(&self, at: usize) -> Callee {
        Callee(wide(self.out.read(at)))
    }
    fn link(&mut self) -> &[u8] {
        self.complete();
        let entry = self.position();
        fits(entry);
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

    const fn saved(&mut self, changed: u32) -> u32 {
        self.homes.written |= changed;
        self.homes.live & changed
    }

    fn call(&mut self, callee: impl Into<Callee>) {
        self.go(callee.into(), true);
    }

    fn go(&mut self, Callee(target): Callee, call: bool) {
        let opcode = if call { 0xe8 } else { 0xe9 };
        let next = self.out.position();
        // Store an unresolved target directly in the displacement until patching.
        let (delta, known) = match self.functions.get(target) {
            Some(&(start, ..)) if start != 0 => (next.wrapping_sub(wide(start)), true),
            _ => (target, false),
        };
        let [a, b, c, d, ..] = delta.to_le_bytes();
        self.put([opcode, a, b, c, d]);
        if !known {
            self.calls.push(narrow(next + 4));
        }
    }

    // Read memory into a value's home.
    fn load(&mut self, to: Loc, from: Rm, size: u8) {
        self.load_number(to, from, size, false);
    }

    /// Load a number of this size, which can have a sign.
    fn load_number(&mut self, to: Loc, from: Rm, size: u8, signed: bool) {
        if let Loc::Double(x) = to {
            return self.sse(0xf2, LOAD_DOUBLE, x, from);
        }
        let r = Self::source(to, RESULT);
        self.copy(to, Loc::Reg(r));
        let (rex, opcode) = match size {
            1 => (0x40, LOAD_BYTE),
            2 => (0x40, LOAD_SHORT),
            4 => (0x40, LOAD),
            _ => (0x48, LOAD),
        };
        match (size, signed) {
            (1 | 2, true) => self.op(opcode + 8, r, from), // movsx
            (4, true) => self.op(0x63, r, from),           // movsxd
            _ => self.encode(rex, opcode, r, from),
        }
    }

    // Where an item is, once `locate` has run, and its size. Items follow the
    // length word, which has index -1.
    fn item(&self, list: Val, index: Val, field: u8) -> (Rm, u8) {
        let (stride, (first, size)) = (self.stride(list), self.part(list, field));
        let list = self.input(list, RAX);
        match self.homes.loc(index) {
            Loc::Num(-1) if field == 0 => (Rm::Mem(list, 0), 8),
            Loc::Num(n @ -8..1024) => (Rm::Mem(list, first + i32::from(stride) * n), size),
            _ => (Rm::Index(list, self.input(index, R14), stride, first), size),
        }
    }

    /// The address of an item, whose words are like the fields of a record.
    fn locate(&mut self, list: Val, index: Val) {
        if !matches!(self.homes.loc(index), Loc::Num(-8..1024)) {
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

    fn write_item(&mut self, item: Loc, to: Rm, size: u8) {
        match item {
            Loc::Double(x) => self.sse(0xf2, STORE_DOUBLE, x, to),
            Loc::Reg(r) => self.put_item(r, to, size),
            Loc::Num(n) if size == 8 => {
                self.put(n.to_le_bytes());
                self.op(0xc7, 0, to);
            }
            Loc::Num(n) if size == 1 => {
                self.put([n.to_le_bytes()[0]]);
                self.encode(0x40, 0xc6, 0, to);
            }
            _ if matches!(to, Rm::Mem(..)) => {
                self.put_item(R14, to, size);
                self.bring(item, R14);
            }
            _ => {
                self.put_item(RAX, Rm::Mem(R14, 0), size);
                self.bring(item, RAX);
                self.op(LEA, R14, to);
            }
        }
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

    fn jump_if_zero(&mut self, test: Val, target: usize) {
        self.jump(Some(4), target);
        self.homes.read(test, 0);
        let r = self.input(test, RAX);
        self.op(0x85, r, Rm::Reg(r));
        self.fetch(test, RAX);
    }

    /// `r = a` if the condition holds and `b` otherwise. Keeps the flags until then.
    fn pick(&mut self, cc: u8, r: u8, a: Loc, b: Loc) {
        let constant = |loc| matches!(loc, Loc::Num(_) | Loc::Wide(_));
        // Start with a constant, which a conditional move can't copy.
        let (cc, first, other) = if a == Loc::Reg(r) || constant(a) && b != Loc::Reg(r) {
            (cc ^ 1, a, b)
        } else {
            (cc, b, a)
        };
        let from = if constant(other) {
            Loc::Reg(if r == RAX { R14 } else { RAX })
        } else {
            other
        };
        self.op(0x0f40 | u16::from(cc), r, self.rm(from));
        for (to, value) in [(Loc::Reg(r), first), (from, other)] {
            if let (Loc::Reg(to), Loc::Num(0)) = (to, value) {
                self.put([0; 4]); // An xor would change the flags.
                self.stack(0xb8, to);
            } else {
                self.copy(to, value);
            }
        }
    }

    fn item_address(&mut self, list: u8, index: Loc, size: i32, to: u8) {
        let from = Self::source(index, to);
        if size == 8 {
            self.op(LEA, to, Rm::Index(list, from, 8, 0));
        } else {
            self.op(LEA, to, Rm::Index(list, to, 8, 0));
            self.op(LEA, to, Rm::Index(from, from, 1, 0));
        }
        self.bring(index, to);
    }

    fn host(&mut self, op: Host, v: Val, args: &[Val], constants: Constants) {
        match (op, args) {
            (Host::RotateRight, &[x, n]) => {
                self.homes.after = self.homes.live;
                self.homes.read(x, self.output(v));
                self.homes.read(n, RCX);
                self.shift_or_rotate(1, x, n, v);
            }
            (Host::IntegerPart, &[x, fallback, flag])
                if let Loc::Num(natural) = self.homes.loc(flag) =>
            {
                self.integer_part(v, x, fallback, natural);
            }
            (Host::Frame, _) => self.give(v, RBP),
            (Host::Enter, &[top]) => self.enter_stack(v, top),
            (Host::Leave, &[frame, value]) => self.leave_to(frame, value),
            _ => self.call_with(v, op.into(), args, constants),
        }
    }

    const fn memory_at(base: u8, offset: i32) -> Rm {
        Rm::Mem(base, offset)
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
