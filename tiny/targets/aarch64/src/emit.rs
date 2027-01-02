//! The first seven arguments use x1 through x7, with results in x0, x17 and d0.
//! Doubles start at d2. The caller saves the registers in use that the
//! callee can change, and the link register too in a function without a frame.
//!
//! Each value gets its own register or frame slot. One walk over each function,
//! from its end to its start, assigns registers and writes code.
use crate::System;
use crate::encode::{
    ADD, EQUAL, FLOOR, FRAME, HEAP, LESS, LINK, LOAD, LOAD_BYTE, LOAD_DOUBLE, LOAD_HALF,
    LOAD_SHORT, NO_BORROW, OR, POP_PAIR, PUSH_PAIR, ROOM, ROTATE, SP, STORE, STORE_BYTE,
    STORE_DOUBLE, STORE_HALF, STORE_SHORT, WIDE, X0, X17, ZERO, shifted_left,
};
use crate::homes::{BITS, DOUBLES, Homes, Loc, WORDS, argument};
use crate::runtime::{Callee, Own as Exact};
pub(super) use faun_tiny::ssa::REGISTER_ARGUMENTS as ARGS;
use faun_tiny::ssa::{Constants, Host, Tagged, Val, fits, narrow, wide};

/// Arguments use the first of these. Helpers keep the last ones, which
/// values get first.
pub(super) const REGS: [u8; 24] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27,
];
pub(super) type Mask = u64;
pub(super) type Memory = (u8, i32);
/// What the emitter writes and measures positions in.
pub(crate) type Unit = u32;
pub(super) const SPARE: u32 = 12;
const PAIRED_DIVIDE: bool = false;
/// Whether arithmetic compares its result with zero.
const SETS_FLAGS: bool = false;
/// With this many registers, few values need the scratch register.
const PASSES_ON: bool = false;
const VECTORS: bool = false;
/// A shift reads how far to go from any register.
const AMOUNT: u8 = 0;
/// Without a frame, each call has to save the link register.
const FRAMED: bool = true;
const BELOW: u8 = NO_BORROW ^ 1;
const BELOW_EQUAL: u8 = 9;
const LESS_EQUAL: u8 = 13;
pub(super) const RESULT: u8 = X0;
/// What a copy between two places in memory can use.
const SCRATCH: u8 = X17;
const RESULTS: [Loc; 4] = [
    Loc::Reg(RESULT),
    Loc::Reg(X17),
    Loc::Double(0),
    Loc::Double(1),
];

pub(super) const PRIMITIVE: u64 = 0x13e; // x1 through x5 and the syscall number x8
const RETURN_ADDRESS: Mask = 1 << LINK;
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
pub(crate) use flow::Test;
use flow::{Loop, Miss};
use link::Start;
use memory::Dead;
pub(super) use memory::{COUNT, KIND, RECORD_WORDS, SIZE};
pub use primitives::Helper;
pub(super) use primitives::table;
use select::Slow;
pub(super) use select::{Insts, integer_routine};

/// Positions in the output are distances from its end, in instructions.
#[derive(Default)]
pub(super) struct Code {
    system: System,
    helpers: &'static [Helper],
    /// Instructions, from the last to the first.
    pub(super) out: Vec<u32>,
    constants: Vec<usize>,
    /// Entry position, registers changed and incoming registers of each function.
    pub(super) functions: Vec<(u32, Mask, Option<[u8; ARGS]>)>,
    /// The calls and jumps to a function that hadn't arrived.
    pub(super) calls: Vec<u32>,
    labels: Vec<usize>,
    /// The registers that each block reads before it writes them.
    needs: Vec<Mask>,
    pub(super) homes: Homes,
    pub(super) moves: Vec<(Loc, Loc)>,
    /// Where jumps back to an open loop put each parameter.
    arrivals: Vec<Loc>,
    /// Where tail calls to this function put its arguments, if there are any.
    steps: Vec<Loc>,
    loops: Vec<Loop>,
    pub(super) data: Vec<u8>,
    /// The instructions with an address in `data`, and the offset.
    pub(super) literals: Vec<(u32, u32)>,
    pub(super) frame: bool,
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
    image: Vec<u8>,
}

impl Code {
    /// Allow room for a few bytes of code per source byte.
    pub(super) fn new(system: System, helpers: &'static [Helper], source: usize) -> Self {
        Self {
            system,
            helpers,
            out: Vec::with_capacity(1024 + source),
            ..Self::default()
        }
    }

    fn append(&mut self, code: &[Unit]) {
        self.out.extend(code);
    }
    fn written(&self) -> &[Unit] {
        &self.out
    }
    fn pending(&self, at: usize) -> Callee {
        Callee(wide(self.out[at - 1] & 0x3ff_ffff))
    }
    fn link(&mut self) -> &[u8] {
        self.complete();
        let headers = self.system.headers();
        let end = headers + 4 * self.out.len();
        let data = end.next_multiple_of(8);
        for (at, offset) in std::mem::take(&mut self.literals) {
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
        self.image.resize(data, 0);
        self.image.extend(&self.data);
        self.system.finish(&mut self.image);
        &self.image
    }

    /// The registers to save around a call that changes these.
    pub(super) const fn saved(&mut self, changed: u64) -> u64 {
        self.homes.written |= changed;
        let link = if self.frame { 0 } else { 1 << LINK };
        self.homes.live & changed | link
    }

    // Read memory into a value's home.
    fn load(&mut self, to: Loc, from: (u8, i32), size: u8) {
        self.load_number(to, from, size, false);
    }

    /// Load a number of this size, which can have a sign.
    fn load_number(&mut self, to: Loc, (from, offset): (u8, i32), size: u8, signed: bool) {
        if let Loc::Double(x) = to {
            return self.memory(LOAD_DOUBLE, x, from, offset);
        }
        let r = Self::source(to, RESULT);
        self.copy(to, Loc::Reg(r));
        let op = match size {
            1 => LOAD_BYTE,
            2 => LOAD_SHORT,
            4 => LOAD_HALF,
            _ => LOAD,
        };
        let op = if signed && size < 8 { op ^ 3 << 22 } else { op };
        self.memory(op, r, from, offset);
    }

    /// Write a value to memory, through a scratch register if it needs one.
    fn write_item(&mut self, item: Loc, (base, offset): (u8, i32), size: u8) {
        let op = match size {
            1 => STORE_BYTE,
            2 => STORE_SHORT,
            4 => STORE_HALF,
            _ => STORE,
        };
        match item {
            Loc::Double(x) => self.memory(STORE_DOUBLE, x, base, offset),
            Loc::Num(0) => self.memory(op, ZERO, base, offset),
            loc => {
                let scratch = if base == X17 { X0 } else { X17 };
                self.memory(op, Self::source(loc, scratch), base, offset);
                self.bring(loc, scratch);
            }
        }
    }

    /// The base and offset of an item, once `locate` has run, and its size.
    /// Items follow the length word, which has index -1.
    pub(super) fn item(&self, list: Val, index: Val, field: u8) -> ((u8, i32), u8) {
        let (stride, (first, size)) = (self.stride(list), self.part(list, field));
        match self.homes.loc(index) {
            Loc::Num(-1) if field == 0 => ((self.input(list, X0), 0), 8),
            Loc::Num(n @ -8..1024) => ((self.input(list, X0), first + i32::from(stride) * n), size),
            _ => ((X17, first), size),
        }
    }

    /// The address of an item, whose words are like the fields of a record.
    pub(super) fn locate(&mut self, list: Val, index: Val) {
        if !matches!(self.homes.loc(index), Loc::Num(-8..1024)) {
            let (base, index_register) = (self.input(list, X0), self.input(index, X17));
            let scale = self.stride(list).trailing_zeros();
            self.op(shifted_left(ADD, scale), X17, base, index_register);
            self.fetch(index, X17);
        }
        self.fetch(list, X0);
    }

    fn prologue(&mut self) {
        if self.homes.frame != 0 {
            self.move_stack(-((self.homes.frame + 15) & !15));
        }
        self.copy_stack(FRAME, SP);
        self.pair(PUSH_PAIR, FRAME, LINK, -16);
    }

    fn drop_frame(&mut self) {
        if self.frame {
            self.pair(POP_PAIR, FRAME, LINK, 16);
            self.copy_stack(SP, FRAME);
        }
    }

    fn jump_if_zero(&mut self, test: Val, target: usize) {
        self.homes.read(test, 0);
        let at = self.back_zero(self.input(test, X0), true);
        self.patch(at, target);
        self.fetch(test, X0);
    }

    /// `r = a` if the condition holds and `b` otherwise. Keeps the flags.
    fn pick(&mut self, cc: u8, r: u8, a: Loc, b: Loc) {
        self.select(cc, r, Self::source(a, X0), Self::source(b, X17));
        self.bring(b, X17);
        self.bring(a, X0);
    }

    fn item_address(&mut self, list: u8, index: Loc, size: i32, to: u8) {
        self.op(
            shifted_left(ADD, size.trailing_zeros()),
            to,
            list,
            Self::source(index, to),
        );
        self.bring(index, to);
    }

    fn host(&mut self, routine: Host, value: Val, args: &[Val], constants: Constants) {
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
            (Host::Frame, _) => self.give(value, FRAME),
            (Host::Enter, &[top]) => self.enter_stack(value, top),
            (Host::Leave, &[frame, result]) => self.leave_to(frame, result),
            _ => self.call_with(value, routine.into(), args, constants),
        }
    }

    const fn memory_at(base: u8, offset: i32) -> (u8, i32) {
        (base, offset)
    }

    fn tag_pointer(&mut self, reg: u8) {
        self.mask_bits(OR, reg, 1 << 62);
    }

    fn pop_args(&mut self, count: usize) -> i32 {
        let size = 8 * i32::try_from(count.next_multiple_of(2)).unwrap();
        self.move_stack(size);
        size
    }

    fn push_args(&mut self, stack: &[Val], size: i32) {
        for (i, &x) in (0..).zip(stack) {
            self.homes.read(x, 0);
            self.write_item(self.homes.loc(x), (SP, 8 * i), 8);
        }
        self.move_stack(-size);
    }
}
