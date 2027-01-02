//! Encode the helpers when Cargo builds the compiler. The first ones call WASI.
use crate::encode::{
    ADD, AND, BR, BR_IF, Body, CALL, DROP, ELSE, EQUAL_32, EXTEND_SIGNED, GLOBAL_GET, GLOBAL_SET,
    I64, IF, IS_ZERO, IS_ZERO_32, LEADING_ZEROS, LOAD, NOT_EQUAL_32, RETURN, SECOND, SHL, SHR,
    SHR_SIGNED, STACK, STORE_WORD_32, SUB, TO_BITS, TO_DOUBLE, TRAILING_ZEROS, UNREACHABLE, VECTOR,
    WRAP, load, operation, store, unsigned,
};
use crate::flow::Flow;
use crate::runtime::{Callee, HEAP_SLOT, Op, Routine, Step};
use faun_tiny::ssa::Bin;
use std::fmt::Write;

/// The code of a helper, and where it calls others.
#[derive(Clone, Copy, Debug)]
pub struct Helper {
    /// How many words it takes.
    pub arity: u8,
    /// How many locals it has after those.
    pub locals: u32,
    pub code: &'static [u8],
    /// The places of the numbers that calls lack, and the helper or the import.
    pub calls: &'static [(u32, u16)],
}

/// What an import takes, with `i` for 32 bits and `l` for 64.
pub(crate) struct Import {
    pub(crate) name: &'static str,
    pub(crate) types: &'static str,
}

const fn import(name: &'static str, types: &'static str) -> Import {
    Import { name, types }
}

/// The helper of each of these has its number here plus one. The names are those of
/// `PRIMITIVES` in `lower.rs`, where two don't have an import of their own.
pub(crate) const IMPORTS: [Import; 20] = [
    import("", ""),
    import("fd_write", "iiii"),
    import("", ""),
    import("fd_read", "iiii"),
    import("proc_exit", "i"),
    import("args_sizes_get", "ii"),
    import("args_get", "ii"),
    import("fd_pread", "iiili"),
    import("fd_pwrite", "iiili"),
    import("fd_filestat_get", "ii"),
    import("fd_sync", "i"),
    import("fd_close", "i"),
    import("path_open", "iiiiillii"),
    import("path_rename", "iiiiii"),
    import("path_unlink_file", "iii"),
    import("random_get", "ii"),
    import("clock_time_get", "ili"),
    import("poll_oneoff", "iiii"),
    import("environ_sizes_get", "ii"),
    import("environ_get", "ii"),
];
const GROW: usize = 1;
const WRITE: usize = 2;
const WRITE_PIECES: usize = 3;
pub(crate) const EXIT: usize = 5;
const OPEN: usize = 13;

/// Imports follow the helpers in `Helper::calls`.
pub(crate) const FIRST_IMPORT: u16 = 256;

/// Unused words of the heap state, for the structures that a call takes.
const SCRATCH: u32 = 1984;
/// Where a call writes how much it has done.
const ANSWER: u32 = SCRATCH + 32;

/// The first directory that the runner passes.
const FOLDER: i32 = 3;
const FOLLOW_LINKS: i32 = 1;

/// How many words the helper of an import takes.
pub(crate) fn arity(id: usize) -> u8 {
    let types = IMPORTS[id - 1].types.len();
    let count = match id {
        WRITE_PIECES => 2,
        GROW => 1,
        OPEN => 4,
        // The place of a piece and its size stand for its address, one, and the answer.
        _ if moves(id) => types - 1,
        _ => types,
    };
    u8::try_from(count).unwrap()
}

/// Whether a call moves bytes to or from a file.
fn moves(id: usize) -> bool {
    matches!(
        IMPORTS[id - 1].name,
        "fd_write" | "fd_read" | "fd_pread" | "fd_pwrite"
    )
}

/// The table of `Helper`s in Rust. The first has the system calls with a number that
/// the program chooses, so its code depends on the program.
pub(crate) fn table(routines: &[Routine]) -> String {
    let mut table = String::from("&[\n");
    let chosen = (2, Encoder::default());
    let calls = (1..=IMPORTS.len()).map(|id| (arity(id), Encoder::import(id)));
    let own = routines.iter().map(|f| {
        let inputs = f.code.iter().filter(|s| s.0 == Op::Input).count();
        (u8::try_from(inputs).unwrap(), Encoder::routine(f))
    });
    for (arity, encoder) in std::iter::once(chosen).chain(calls).chain(own) {
        let calls = encoder.body.calls.iter().map(|&(at, callee)| {
            let id = callee.routine().unwrap();
            (at, u16::try_from(id).unwrap())
        });
        let (calls, locals) = (calls.collect::<Vec<_>>(), encoder.most);
        let code = &encoder.body.out;
        writeln!(
            table,
            "Helper {{ arity: {arity}, locals: {locals}, code: &{code:?}, calls: &{calls:?} }},"
        )
        .unwrap();
    }
    table.push(']');
    table
}

/// Writes one helper.
#[derive(Default)]
struct Encoder {
    body: Body,
    flow: Flow,
    /// The local of each slot, plus one.
    places: Vec<u32>,
    arity: u32,
    locals: u32,
    /// The most locals at once.
    most: u32,
    /// The local with the address of the memory on the stack, if there is some.
    frame: u32,
    constants: &'static [i64],
}

impl Encoder {
    /// Call an import. Every word is an argument of the helper.
    fn import(id: usize) -> Self {
        let mut code = Self {
            arity: arity(id).into(),
            ..Self::default()
        };
        let types = IMPORTS[id - 1].types;
        match id {
            GROW => code.grow(),
            EXIT => {
                code.argument(0, 'i');
                code.call_import(id);
                code.body.op(UNREACHABLE);
            }
            WRITE_PIECES => code.write_pieces(),
            OPEN => code.open(),
            _ if moves(id) => {
                for i in [0, 1] {
                    code.body.number_32(0);
                    code.argument(1 + i, 'i');
                    code.body.access(STORE_WORD_32, 4, SCRATCH + 4 * i);
                }
                code.transfer(id, 1, types.contains('l'));
            }
            _ => {
                code.body.number(0);
                for (i, ty) in (0..).zip(types.chars()) {
                    code.argument(i, ty);
                }
                code.call_import(id);
                code.body.extend();
                code.body.op(SUB);
            }
        }
        code
    }

    /// Write two pieces, whose addresses and sizes are words.
    fn write_pieces(&mut self) {
        for i in 0..4 {
            self.body.number_32(0);
            self.argument(1, 'l');
            self.body.load(LOAD, 8, 8 * i);
            self.body.op(WRAP);
            let at = SCRATCH + 4 * i.cast_unsigned();
            self.body.access(STORE_WORD_32, 4, at);
        }
        self.transfer(WRITE, 2, false);
    }

    fn argument(&mut self, i: u32, ty: char) {
        self.body.get(i);
        if ty == 'i' {
            self.body.op(WRAP);
        }
    }

    fn call_import(&mut self, id: usize) {
        let callee = Callee::helper(usize::from(FIRST_IMPORT) + id);
        self.body.call(CALL, callee);
    }

    /// Move bytes of the pieces that the scratch words describe.
    fn transfer(&mut self, id: usize, pieces: i32, has_place: bool) {
        self.argument(0, 'i');
        self.body.number_32(SCRATCH.cast_signed());
        self.body.number_32(pieces);
        if has_place {
            self.argument(3, 'l');
        }
        self.answer(id);
    }

    /// Finish a call with the place for its answer. Return that or zero less the error.
    fn answer(&mut self, id: usize) {
        self.body.number_32(ANSWER.cast_signed());
        self.call_import(id);
        self.body.extend();
        self.body.set(0);
        self.body.get(0);
        self.body.ops(&[IS_ZERO, IF, I64]);
        self.body.number_32(0);
        self.body.access(load(4, false), 4, ANSWER);
        self.body.op(ELSE);
        self.body.number(0);
        self.body.get(0);
        self.body.ops(&[SUB, crate::encode::END]);
    }

    fn open(&mut self) {
        self.body.number_32(FOLDER);
        self.body.number_32(FOLLOW_LINKS);
        self.argument(0, 'i');
        self.argument(1, 'i');
        self.argument(2, 'l');
        self.body.number(255);
        self.body.ops(&[AND, WRAP]);
        self.argument(3, 'l');
        self.argument(3, 'l');
        self.argument(2, 'l');
        self.body.number(8);
        self.body.ops(&[SHR, WRAP]);
        self.answer(OPEN);
    }

    /// Add pages of 64 KiB. The result is their address, or negative.
    fn grow(&mut self) {
        self.body.get(0);
        self.body.number(0xffff);
        self.body.op(ADD);
        self.body.number(16);
        self.body.ops(&[SHR, WRAP, 0x40, 0, EXTEND_SIGNED]);
        self.body.number(16);
        self.body.op(SHL);
    }

    fn routine(f: &Routine) -> Self {
        let inputs = f.code.iter().filter(|s| s.0 == Op::Input).count();
        let arity = u32::try_from(inputs).unwrap();
        let mut code = Self {
            arity,
            constants: f.constants,
            places: vec![0; 256],
            ..Self::default()
        };
        code.flow.begin(f.code.len());
        for (i, step) in f.code.iter().enumerate().filter(|s| jumps(*s.1)) {
            code.flow.jump(i, usize::try_from(step.4).unwrap());
        }
        code.flow.arrange();
        if f.stack != 0 {
            code.frame = code.arity + code.locals;
            code.locals += 1;
            code.most += 1;
            code.body.ops(&[GLOBAL_GET, STACK]);
            code.body.number(f.stack.into());
            code.body.op(SUB);
            code.body.set(code.frame);
            code.body.get(code.frame);
            code.body.ops(&[GLOBAL_SET, STACK]);
        }
        for i in 0..f.code.len() {
            code.flow.arrive(i, &mut code.body.out);
            code.step(f, i);
        }
        let open = code.flow.finish(&mut code.body.out);
        if open || !matches!(f.code.last(), Some(Step(Op::Return | Op::Exit, ..))) {
            code.body.op(UNREACHABLE);
        }
        code
    }

    /// The local of a slot. Names come first and start with the inputs.
    fn local(&mut self, slot: u8) -> u32 {
        let slot = usize::from(slot);
        if self.places[slot] == 0 {
            self.locals += 1;
            self.places[slot] = self.arity + self.locals;
            self.most = self.most.max(self.locals);
        }
        self.places[slot] - 1
    }

    fn constant(&self, slot: u8) -> Option<i64> {
        let i = slot.checked_sub(HEAP_SLOT)?;
        Some(
            i.checked_sub(1)
                .map_or(0, |i| self.constants[usize::from(i)]),
        )
    }

    fn push(&mut self, f: &Routine, i: usize, slot: u8) {
        if let Some(n) = self.constant(slot) {
            self.body.number(n);
        } else if slot >= 64 && reads(f, i, slot) == 1 {
            let local = self.local(slot);
            let last = self.arity + self.locals;
            if self.body.take(local) && self.places[usize::from(slot)] == last {
                self.places[usize::from(slot)] = 0;
                self.locals -= 1;
            }
        } else {
            let local = self.local(slot);
            self.body.get(local);
        }
    }

    /// Push two inputs. If their order doesn't matter, start with what was just computed.
    fn pair(&mut self, f: &Routine, i: usize, commutes: bool) {
        let Step(_, _, mut a, mut b, _) = f.code[i];
        if commutes && self.constant(b).is_none() {
            let local = self.local(b);
            if self.body.has_just_set(local) {
                (a, b) = (b, a);
            }
        }
        self.push(f, i, a);
        self.push(f, i, b);
    }

    fn address(&mut self, f: &Routine, i: usize, slot: u8) -> u32 {
        let offset = f.code[i].4;
        if slot == HEAP_SLOT {
            self.body.number_32(0);
            return offset.cast_unsigned();
        }
        self.push(f, i, slot);
        self.body.address(offset)
    }

    fn step(&mut self, f: &Routine, i: usize) {
        let Step(op, to, a, b, _) = f.code[i];
        match op {
            _ if jumps(f.code[i]) => return self.jump(f, i),
            Op::Input => {
                self.places[usize::from(to)] = f.code[i].4.cast_unsigned() + 1;
                return;
            }
            Op::Arg => return self.push(f, i, a),
            Op::Return => return self.leave(f, i),
            Op::Exit => {
                self.push(f, i, a);
                self.body.call(CALL, Callee::helper(EXIT));
                self.body.op(UNREACHABLE);
                return;
            }
            Op::Store(size) => {
                let offset = self.address(f, i, a);
                self.push(f, i, b);
                self.body.access(store(size), size, offset);
                return;
            }
            Op::Copy => return self.copy(f, i),
            _ => self.compute(f, i),
        }
        if to == 0 {
            self.body.op(DROP);
        } else {
            let local = self.local(to);
            self.body.set(local);
        }
    }

    /// Copy 16 bytes.
    fn copy(&mut self, f: &Routine, i: usize) {
        let Step(_, _, to, from, offset) = f.code[i];
        for slot in [to, from] {
            self.push(f, i, slot);
            self.body.op(WRAP);
        }
        for op in [0, 11] {
            self.body.ops(&[VECTOR, op, 0]);
            unsigned(&mut self.body.out, offset.cast_unsigned());
        }
    }

    fn leave(&mut self, f: &Routine, i: usize) {
        let Step(_, _, a, b, _) = f.code[i];
        if b != 0 {
            self.push(f, i, b);
            self.body.ops(&[GLOBAL_SET, SECOND]);
        }
        self.push(f, i, a);
        if f.stack != 0 {
            self.body.get(self.frame);
            self.body.number(f.stack.into());
            self.body.ops(&[ADD, GLOBAL_SET, STACK]);
        }
        self.body.op(RETURN);
    }

    fn compute(&mut self, f: &Routine, i: usize) {
        let Step(op, _, a, other, n) = f.code[i];
        match op {
            Op::Move => self.push(f, i, a),
            Op::Call => {
                let callee = Callee::helper(usize::try_from(n).unwrap());
                self.body.call(CALL, callee);
            }
            Op::Second => self.body.ops(&[GLOBAL_GET, SECOND]),
            Op::Stack => {
                self.body.get(self.frame);
                self.body.number((f.stack - n).into());
                self.body.op(ADD);
            }
            Op::Load(size) => {
                let offset = self.address(f, i, a);
                self.body.access(load(size, false), size, offset);
            }
            Op::Item => {
                self.push(f, i, a);
                self.push(f, i, other);
                self.body.number(3);
                self.body.ops(&[SHL, ADD]);
                self.body.load(LOAD, 8, n);
            }
            Op::Log => {
                self.body.number(63);
                self.push(f, i, a);
                self.body.ops(&[LEADING_ZEROS, SUB]);
            }
            Op::Ctz => {
                self.push(f, i, a);
                self.body.op(TRAILING_ZEROS);
            }
            Op::Float => {
                self.push(f, i, a);
                self.body.ops(&[TO_DOUBLE, TO_BITS]);
            }
            Op::Same => self.same(f, i),
            _ => self.question(f, i, true),
        }
    }

    /// Push a bit for each of 16 bytes in memory, whether it is the one that repeats in a
    /// word.
    fn same(&mut self, f: &Routine, i: usize) {
        let Step(_, _, at, bytes, _) = f.code[i];
        self.push(f, i, at);
        self.body.ops(&[WRAP, VECTOR, 0, 0, 0]);
        self.push(f, i, bytes);
        self.body.ops(&[VECTOR, 18, VECTOR, 35, VECTOR, 100]);
        self.body.extend();
    }

    /// Push the result of an operation on two words. A comparison gives an answer, for
    /// the opposite question unless `holds`, which becomes a word if it does.
    fn question(&mut self, f: &Routine, i: usize, holds: bool) {
        let Step(op, _, _, b, _) = f.code[i];
        let (bin, unsigned) = match op {
            Op::Signed => (Bin::Lt, false),
            Op::Above => (Bin::Gt, false),
            Op::Sar => {
                self.pair(f, i, false);
                return self.body.op(SHR_SIGNED);
            }
            Op::Binary(bin) => (bin, true),
            _ => unreachable!("{op:?}"),
        };
        let bin = bin.on_edge(holds);
        if bin == Bin::Eq && self.constant(b) == Some(0) {
            self.push(f, i, f.code[i].2);
            self.body.op(IS_ZERO);
        } else {
            let commutes = matches!(
                bin,
                Bin::Add | Bin::Mul | Bin::And | Bin::Or | Bin::Xor | Bin::Eq | Bin::Ne
            );
            self.pair(f, i, commutes);
            self.body.op(operation(bin, unsigned));
        }
        if bin.compares() && holds {
            self.body.extend();
        }
    }

    /// Jump unless a test holds.
    fn jump(&mut self, f: &Routine, i: usize) {
        let Step(op, _, a, _, to) = f.code[i];
        let depth = self.flow.depth(i, usize::try_from(to).unwrap());
        match op {
            Op::Jump => return self.body.with(BR, depth),
            Op::Zero => {
                self.push(f, i, a);
                self.body.op(IS_ZERO);
            }
            Op::Bits(any) => {
                self.pair(f, i, true);
                self.body.ops(&[AND, IS_ZERO]);
                if !any {
                    self.body.op(IS_ZERO_32);
                }
            }
            Op::Ones(all) => {
                self.push(f, i, a);
                self.body.op(WRAP);
                self.body.number_32(-1);
                self.body.op(if all { NOT_EQUAL_32 } else { EQUAL_32 });
            }
            _ => self.question(f, i, false),
        }
        self.body.with(BR_IF, depth);
    }
}

/// Whether a step can go to another one than the next.
const fn jumps(Step(op, to, ..): Step) -> bool {
    to == 0
        && match op {
            Op::Jump | Op::Zero | Op::Bits(_) | Op::Ones(_) | Op::Signed | Op::Above => true,
            Op::Binary(bin) => bin.compares(),
            _ => false,
        }
}

/// How many times the steps from `i` on read a temporary before it changes.
fn reads(f: &Routine, i: usize, slot: u8) -> usize {
    let start = f.code[..i].iter().rposition(|s| s.1 == slot);
    let rest = &f.code[start.expect("a temporary has a value") + 1..];
    let end = rest.iter().position(|s| s.1 == slot);
    let reads = |s: &Step| usize::from(s.2 == slot) + usize::from(s.3 == slot);
    // The step that changes it can also read it.
    rest[..end.map_or(rest.len(), |n| n + 1)]
        .iter()
        .map(reads)
        .sum()
}
