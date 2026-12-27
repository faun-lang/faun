//! Emit x86-64 code for a function whose values have locations. rax, r14 and
//! r15 are scratch, and so are xmm0 and xmm1. Unlikely paths, such as a sum
//! that no longer fits in a word, go after the function.
use crate::alloc::{Alloc, Loc, argument, large};
use crate::runtime as rt;
use crate::ssa::{
    Bin, Class, Cond, Elem, End, Inst, Kind, ListOp, NONE, NatOp, Op, Part, Run, Ssa, Test, id, ix,
};
use crate::x86::{Asm, LEA, LOAD, R14, R15, RAX, RDX, RSP, Rm, STORE};

pub(crate) const CODE: u32 = 0x1000_0000;
/// The bits of the only NaN that programs see.
const NAN: i64 = 0x7ff8 << 48;

/// Compiles one function at a time. It reads nothing but the function, so each
/// worker can have its own.
#[derive(Default)]
pub(crate) struct Emitter {
    asm: Asm,
    pub(crate) alloc: Alloc,
    pub(crate) starts: Vec<(u32, u32)>,
    pub(crate) calls: Vec<(u32, u32)>,
    links: Vec<(usize, u32)>,
    labels: Vec<usize>,
    alias: Vec<u32>,
    moves: Vec<(Loc, Loc)>,
    colds: Vec<Cold>,
    restart: usize,
}

/// A path that is seldom taken.
#[derive(Clone, Copy)]
struct Cold {
    from: [usize; 3],
    back: usize,
    op: Path,
}

#[derive(Clone, Copy)]
enum Path {
    /// Call a routine with these two values and leave its result in rax.
    Value(u32, Loc, Loc),
    /// Call a routine on memory and copy the results to a value and the next.
    List(u32, Op),
    Keep(Loc),
    Drop(Loc),
    /// The count of the object in rax reached zero.
    Destroy,
}

enum Source {
    Rm(Rm),
    Num(i32),
}

fn number(n: u32) -> i32 {
    n.cast_signed()
}

const fn routine(op: NatOp) -> u32 {
    match op {
        NatOp::Add => rt::NAT_ADD,
        NatOp::Monus => rt::NAT_SUB,
        NatOp::Mul => rt::NAT_MUL,
        NatOp::Div => rt::NAT_DIV,
        NatOp::Mod => rt::NAT_REM,
        NatOp::And => rt::NAT_AND,
        NatOp::Or => rt::NAT_OR,
        NatOp::Xor => rt::NAT_XOR,
        NatOp::Pow => rt::NAT_POW,
    }
}

impl Emitter {
    pub(crate) fn code(&mut self) -> &mut Vec<u8> {
        &mut self.asm.out
    }

    pub(crate) fn function(&mut self, index: u32, f: &Ssa) {
        self.alloc.run(f);
        self.starts.push((index, id(self.asm.out.len())));
        self.thread(f);
        self.labels.clear();
        self.labels.resize(f.blocks.len(), 0);
        if self.alloc.frame != 0 {
            self.asm.group(5, Rm::Reg(RSP), self.alloc.frame);
        }
        for i in 0..ix(f.arity) {
            self.moves.push((self.alloc.locs[i], argument(i)));
        }
        self.shuffle();
        self.restart = self.asm.out.len();
        for i in 0..f.blocks.len() {
            if self.alias[i] == id(i) {
                self.labels[i] = self.asm.out.len();
                for at in f.range(i) {
                    self.instruction(f, f.code[at]);
                }
                self.end(f, i);
            }
        }
        self.finish_colds(f);
        for (at, label) in self.links.drain(..) {
            patch(&mut self.asm.out, at, self.labels[ix(label)]);
        }
    }

    // A jump to a block without code goes to its target.
    fn thread(&mut self, f: &Ssa) {
        self.alias.clear();
        self.alias.extend(0..id(f.blocks.len()));
        for i in (1..f.blocks.len()).rev() {
            let End::Jump(to, run) = f.blocks[i].end else {
                continue;
            };
            let locs = &self.alloc.locs;
            let empty = f.code[f.range(i)]
                .iter()
                .all(|op| matches!(op.1, Inst::Num(_)));
            let still = f.blocks[ix(to)].params().zip(f.args(run));
            if empty
                && still
                    .into_iter()
                    .all(|(p, &v)| locs[ix(p)] == locs[ix(v)] || locs[ix(p)] == Loc::None)
            {
                self.alias[i] = self.alias[ix(to)];
            }
        }
    }

    /// The next block with code. Control falls through to it.
    fn next(&self, block: usize) -> u32 {
        let after = self.alias.iter().zip(0..).skip(block + 1);
        after
            .into_iter()
            .find(|(a, i)| *a == i)
            .map_or(NONE, |(_, i)| i)
    }

    fn jump(&mut self, from: usize, to: u32) {
        let to = self.alias[ix(to)];
        if self.next(from) != to {
            self.link(&[0xe9], to);
        }
    }

    fn link(&mut self, opcode: &[u8], label: u32) {
        self.asm.out.extend(opcode);
        self.links.push((self.asm.out.len(), label));
        self.asm.out.extend([0; 4]);
    }

    fn loc(&self, v: u32) -> Loc {
        self.alloc.locs[ix(v)]
    }

    fn end(&mut self, f: &Ssa, block: usize) {
        match f.blocks[block].end {
            End::Open => unreachable!("every block ends"),
            End::Stop => self.asm.out.extend([0x0f, 0x0b]), // ud2
            End::Return(run) => {
                self.pass(f, run);
                self.leave();
                self.asm.out.push(0xc3);
            }
            End::Tail(target, run) => {
                self.pass(f, run);
                self.leave();
                self.call(0xe9, target);
            }
            End::Again(run) => {
                for (i, &v) in f.args(run).iter().enumerate() {
                    self.moves.push((self.alloc.locs[i], self.loc(v)));
                }
                self.shuffle();
                let at = self.asm.out.len() + 1;
                self.asm.out.extend([0xe9, 0, 0, 0, 0]);
                patch(&mut self.asm.out, at, self.restart);
            }
            End::Jump(to, run) => {
                for (p, &v) in f.blocks[ix(to)].params().zip(f.args(run)) {
                    self.moves.push((self.loc(p), self.loc(v)));
                }
                self.shuffle();
                self.jump(block, to);
            }
            End::Branch(cond, yes, no) => self.branch(cond, block, yes, no),
        }
    }

    fn branch(&mut self, cond: Cond, block: usize, yes: u32, no: u32) {
        let (yes, no) = (self.alias[ix(yes)], self.alias[ix(no)]);
        if yes == no {
            return self.jump(block, yes);
        }
        let test = self.compare(cond);
        let next = self.next(block);
        let (test, to, other) = if yes == next {
            (test.negate(), no, yes)
        } else {
            (test, yes, no)
        };
        self.link(&[0x0f, 0x80 | test as u8], to);
        if other != next {
            self.link(&[0xe9], other);
        }
    }

    fn leave(&mut self) {
        if self.alloc.frame != 0 {
            self.asm.group(0, Rm::Reg(RSP), self.alloc.frame);
        }
    }

    // Move values to where a caller or a callee expects them.
    fn pass(&mut self, f: &Ssa, run: Run) {
        for (i, &v) in f.args(run).iter().enumerate() {
            self.moves.push((argument(i), self.loc(v)));
        }
        self.shuffle();
    }

    fn call(&mut self, opcode: u8, target: u32) {
        self.calls.push((id(self.asm.out.len() + 1), target));
        self.asm.out.extend([opcode, 0, 0, 0, 0]);
    }

    /// Call a routine of the runtime.
    fn helper(&mut self, address: u32) {
        let at = CODE.wrapping_add(id(self.asm.out.len() + 5));
        self.asm.out.push(0xe8);
        self.asm.out.extend(address.wrapping_sub(at).to_le_bytes());
    }

    fn give(&mut self, v: u32, r: u8) {
        self.transfer(self.loc(v), Loc::Reg(r));
    }

    /// Copy one value. This can use r15 and changes the flags.
    fn transfer(&mut self, to: Loc, from: Loc) {
        if to == from {
            return;
        }
        let asm = &mut self.asm;
        match (to, from) {
            (Loc::None, _) => {}
            (Loc::Reg(r), Loc::Const(n)) => asm.number(r, n.cast_signed()),
            (Loc::Slot(_) | Loc::Spill(_), Loc::Const(n))
                if i32::try_from(n.cast_signed()).is_ok() =>
            {
                asm.store_const(to.rm(), i32::try_from(n.cast_signed()).unwrap());
            }
            (Loc::Reg(r), Loc::Reg(_) | Loc::Slot(_) | Loc::Spill(_)) => {
                asm.op(LOAD, r, from.rm());
            }
            (Loc::Slot(_) | Loc::Spill(_), Loc::Reg(r)) => asm.op(STORE, r, to.rm()),
            (Loc::Reg(_), Loc::Xmm(x)) => asm.movq(0x7e, x, to.rm()),
            (Loc::Xmm(x), Loc::Reg(_)) => asm.movq(0x6e, x, from.rm()),
            (Loc::Xmm(x), Loc::Xmm(y)) => asm.sse_copy(x, y),
            (Loc::Xmm(x), Loc::Slot(_) | Loc::Spill(_)) => asm.sse(0xf2, 0x10, x, from.rm()),
            (Loc::Slot(_) | Loc::Spill(_), Loc::Xmm(x)) => asm.sse(0xf2, 0x11, x, to.rm()),
            (Loc::Xmm(x), Loc::Const(0)) => asm.sse_zero(x),
            _ => {
                self.transfer(Loc::Reg(R15), from);
                self.transfer(to, Loc::Reg(R15));
            }
        }
    }

    /// Carry out the queued moves as if they all happened at once.
    fn shuffle(&mut self) {
        let mut moves = std::mem::take(&mut self.moves);
        moves.retain(|&(to, from)| to != from && to != Loc::None);
        while !moves.is_empty() {
            let ready = (0..moves.len()).find(|&i| moves.iter().all(|m| m.1 != moves[i].0));
            if let Some(i) = ready {
                let (to, from) = moves.swap_remove(i);
                self.transfer(to, from);
                continue;
            }
            // Every destination is still needed, so the moves form cycles.
            let held = moves[0].1;
            self.transfer(Loc::Reg(R14), held);
            for m in &mut moves {
                if m.1 == held {
                    m.1 = Loc::Reg(R14);
                }
            }
        }
        self.moves = moves;
    }

    // A general register holding the value.
    fn input(&mut self, v: u32, scratch: u8) -> u8 {
        if let Loc::Reg(r) = self.loc(v) {
            return r;
        }
        self.transfer(Loc::Reg(scratch), self.loc(v));
        scratch
    }

    fn fetch(&mut self, r: u8, v: u32) {
        self.transfer(Loc::Reg(r), self.loc(v));
    }

    fn source(&mut self, v: u32, scratch: u8) -> Source {
        match self.loc(v) {
            loc @ (Loc::Reg(_) | Loc::Slot(_)) => Source::Rm(loc.rm()),
            Loc::Const(n) if i32::try_from(n.cast_signed()).is_ok() => {
                Source::Num(i32::try_from(n.cast_signed()).unwrap())
            }
            _ => Source::Rm(Rm::Reg(self.input(v, scratch))),
        }
    }

    /// Apply an instruction with a group number and an opcode to a register.
    fn apply(&mut self, group: u8, r: u8, v: u32, scratch: u8) {
        match self.source(v, scratch) {
            Source::Num(n) => self.asm.group(group, Rm::Reg(r), n),
            Source::Rm(rm) => self.asm.op(group << 3 | 3, r, rm),
        }
    }

    fn instruction(&mut self, f: &Ssa, (v, inst): Op) {
        match inst {
            Inst::Num(_) => {}
            Inst::Bin(op, a, b) => self.binary(op, a, b, v),
            Inst::Set(cond) => {
                let test = self.compare(cond);
                self.asm.out.extend([0x0f, 0x90 | test as u8, 0xc0]); // setcc al
                self.asm.load(1, RAX, Rm::Reg(RAX));
                self.give(v, RAX);
            }
            Inst::Load(cell, offset) => {
                let base = self.input(cell, RAX);
                self.load(v, 8, Rm::Mem(base, number(offset)));
            }
            Inst::Tag(cell) => {
                let base = self.input(cell, RAX);
                self.load(v, 2, Rm::Mem(base, 4));
            }
            Inst::Item(list, view, index, part) => self.item(v, list, view, index, part),
            Inst::Cell(run, tag) => self.cell(f, v, run, tag),
            Inst::List(op, run, elem) => {
                self.list(f, v, op, run, Elem(f.words[ix(elem)]), inst);
            }
            Inst::Nat(op, a, b) => self.natural(f, op, a, b, v),
            Inst::ToNat(a) => self.unlikely_sign(rt::NAT_OF, a, v),
            Inst::Low(a) => self.unlikely_sign(rt::NAT_LOW, a, v),
            Inst::Call(target, run, count) => {
                self.pass(f, run);
                self.call(0xe8, target);
                for (i, v) in (v..v + count).enumerate() {
                    self.moves.push((self.loc(v), argument(i)));
                }
                self.shuffle();
            }
            Inst::Host(routine, run, count) => {
                self.outgoing(f, f.args(run), 0);
                self.helper(routine.address);
                self.incoming(v, count);
            }
            Inst::Retain(v) => self.retain(f.kinds[ix(v)], self.loc(v)),
            Inst::Release(v) => self.release(f.kinds[ix(v)], self.loc(v)),
        }
    }

    // Store words for a routine at the bottom of the frame.
    fn outgoing(&mut self, _: &Ssa, args: &[u32], from: i32) {
        for (&v, i) in args.iter().zip(from..) {
            self.transfer(Loc::Slot(8 * i), self.loc(v));
        }
    }

    fn incoming(&mut self, v: u32, count: u32) {
        for (v, i) in (v..v + count).zip(0..) {
            if let Loc::Slot(_) = self.loc(v) {
                self.transfer(Loc::Reg(RAX), Loc::Slot(8 * i));
                self.give(v, RAX);
            } else {
                self.transfer(self.loc(v), Loc::Slot(8 * i));
            }
        }
    }

    fn load(&mut self, v: u32, width: u8, from: Rm) {
        match self.loc(v) {
            Loc::Xmm(x) if width == 8 => self.asm.sse(0xf2, 0x10, x, from),
            Loc::Reg(r) => self.asm.load(width, r, from),
            _ => {
                self.asm.load(width, RAX, from);
                self.give(v, RAX);
            }
        }
    }

    // The address of the element that rax counts to, as a base and an index.
    fn element(&mut self, buffer: u8, stride: u32, word: i32) -> Rm {
        let offset = 32 + 8 * word;
        match stride {
            1 | 2 | 4 | 8 => {
                let scale = stride.trailing_zeros().to_le_bytes()[0];
                Rm::Index(buffer, RAX, scale, offset)
            }
            _ => {
                self.asm.imul_const(RAX, Rm::Reg(RAX), number(stride));
                Rm::Index(buffer, RAX, 0, offset)
            }
        }
    }

    fn item(&mut self, v: u32, list: u32, view: u32, index: u32, part: Part) {
        self.fetch(RAX, view);
        self.asm.shift(5, RAX, 32);
        if index != NONE {
            self.apply(0, RAX, index, R14);
        }
        let buffer = self.input(list, R14);
        let from = self.element(buffer, part.stride.into(), part.word.into());
        self.load(v, part.width, from);
    }

    fn cell(&mut self, f: &Ssa, v: u32, run: Run, tag: u32) {
        let args = f.args(run);
        let size = (16 + 8 * run.len).next_multiple_of(16);
        self.asm.number(R14, i64::from(size / 2));
        self.helper(rt::CELL);
        let kinds = args.iter().rev().fold(0u64, |desc, &v| {
            desc << 2
                | match f.kinds[ix(v)] {
                    Kind::Raw => 0,
                    Kind::Ptr => 1,
                    Kind::Nat => 2,
                }
        });
        let header = 1 | u64::from(tag) << 32 | u64::from(run.len) << 48;
        self.asm.number(R14, header.cast_signed());
        self.asm.op(STORE, R14, Rm::Mem(RAX, 0));
        if let Ok(n) = i32::try_from(kinds) {
            self.asm.store_const(Rm::Mem(RAX, 8), n);
        } else {
            self.asm.number(R14, kinds.cast_signed());
            self.asm.op(STORE, R14, Rm::Mem(RAX, 8));
        }
        for (&x, i) in args.iter().zip(0..) {
            self.put(8, x, Rm::Mem(RAX, 16 + 8 * i));
        }
        self.give(v, RAX);
    }

    /// Store a value. This can use r14.
    fn put(&mut self, width: u8, v: u32, to: Rm) {
        match self.loc(v) {
            Loc::Xmm(x) if width == 8 => return self.asm.sse(0xf2, 0x11, x, to),
            Loc::Const(n) if width == 8 && i32::try_from(n.cast_signed()).is_ok() => {
                return self
                    .asm
                    .store_const(to, i32::try_from(n.cast_signed()).unwrap());
            }
            _ => {}
        }
        let r = if width == 1 {
            self.fetch(R14, v);
            R14
        } else {
            self.input(v, R14)
        };
        self.asm.store(width, r, to);
    }

    fn jcc(&mut self, cc: u8) -> usize {
        self.asm.out.extend([0x0f, 0x80 | cc]);
        self.asm.out.extend([0; 4]);
        self.asm.out.len() - 4
    }

    fn cold(&mut self, from: [usize; 3], op: Path) {
        let back = self.asm.out.len();
        self.colds.push(Cold { from, back, op });
    }

    fn list(&mut self, f: &Ssa, v: u32, op: ListOp, run: Run, elem: Elem, inst: Inst) {
        let args = f.args(run);
        let (list, view) = (args[0], args[1]);
        let (from, words) = match op {
            ListOp::Push => (self.front(list, view), &args[2..]),
            ListOp::Append => (self.back(list, view), &args[2..]),
            ListOp::Replace => (self.at(list, view, args[2]), &args[3..]),
        };
        let buffer = self.input(list, R14);
        let to = self.element(buffer, elem.stride(), 0);
        let desc = elem.0 as u32;
        self.asm.op(LEA, RAX, to);
        let width = elem.width().to_le_bytes()[0];
        for (&x, i) in words.iter().zip(0..) {
            let kind = desc >> (2 * i) & 3;
            let to = Rm::Mem(RAX, 8 * i);
            if op == ListOp::Replace && kind != 0 {
                self.asm.op(LOAD, R15, to);
                self.put(width, x, to);
                self.asm.stack(0x50, RAX);
                let kind = if kind == 1 { Kind::Ptr } else { Kind::Nat };
                self.release_here(kind);
                self.asm.stack(0x58, RAX);
            } else {
                self.put(width, x, to);
            }
        }
        self.transfer(self.loc(v), self.loc(list));
        if self.loc(v + 1) != Loc::None {
            self.fetch(RAX, view);
            match op {
                ListOp::Push => {
                    self.asm.number(R14, 1 - (1 << 32));
                    self.asm.op(0x03, RAX, Rm::Reg(R14));
                }
                ListOp::Append => self.asm.group(0, Rm::Reg(RAX), 1),
                ListOp::Replace => {}
            }
            self.give(v + 1, RAX);
        }
        self.cold(from, Path::List(v, (v, inst)));
    }

    // Leave the place in front of the list in rax, if it is free.
    fn front(&mut self, list: u32, view: u32) -> [usize; 3] {
        self.fetch(RAX, view);
        self.asm.shift(5, RAX, 32);
        let empty = self.jcc(4);
        let buffer = self.input(list, R14);
        self.asm.op32(0x3b, RAX, Rm::Mem(buffer, 20));
        let shared = self.jcc(5);
        self.asm.step32(1, Rm::Reg(RAX));
        self.asm.store(4, RAX, Rm::Mem(buffer, 20));
        [empty, shared, 0]
    }

    // The same for the place after the list.
    fn back(&mut self, list: u32, view: u32) -> [usize; 3] {
        self.fetch(RAX, view);
        self.asm.copy(R15, RAX);
        self.asm.shift(5, RAX, 32);
        self.asm.op32(0x03, RAX, Rm::Reg(R15));
        let buffer = self.input(list, R14);
        self.asm.op32(0x3b, RAX, Rm::Mem(buffer, 24));
        let shared = self.jcc(5);
        self.asm.op32(0x3b, RAX, Rm::Mem(buffer, 16));
        let full = self.jcc(4);
        self.asm.step32(0, Rm::Mem(buffer, 24));
        [shared, full, 0]
    }

    // An element of a list with one owner.
    fn at(&mut self, list: u32, view: u32, index: u32) -> [usize; 3] {
        self.fetch(R14, view);
        self.asm.op32(LOAD, RAX, Rm::Reg(R14));
        match self.source(index, R15) {
            Source::Num(n) => self.asm.group(7, Rm::Reg(RAX), n),
            Source::Rm(rm) => self.asm.op(0x3b, RAX, rm),
        }
        let outside = self.jcc(6); // the length is at most the index
        let buffer = self.input(list, R15);
        self.asm.group32(7, Rm::Mem(buffer, 0), 1);
        let shared = self.jcc(5);
        self.fetch(RAX, index);
        self.asm.shift(5, R14, 32);
        self.asm.op(0x03, RAX, Rm::Reg(R14));
        [outside, shared, 0]
    }

    // An instruction that only matters for a word with its top bit set.
    fn unlikely_sign(&mut self, address: u32, a: u32, v: u32) {
        self.fetch(RAX, a);
        self.asm.op(0x85, RAX, Rm::Reg(RAX));
        let from = self.jcc(8);
        self.cold([from, 0, 0], Path::Value(address, Loc::Reg(RAX), Loc::None));
        self.give(v, RAX);
    }

    fn natural(&mut self, f: &Ssa, op: NatOp, a: u32, b: u32, v: u32) {
        let address = routine(op);
        let path = Path::Value(address, self.loc(a), self.loc(b));
        if op == NatOp::Pow {
            self.fetch(RAX, a);
            self.fetch(R14, b);
            self.helper(address);
            return self.give(v, RAX);
        }
        self.fetch(RAX, a);
        // A tagged pointer and a small constant have a sum with the sign bit.
        let little = |v| f.constant(v).is_some_and(|n| n < 1 << 32);
        let mut from = [0; 3];
        if op != NatOp::Add || !little(a) && !little(b) {
            from[0] = self.signs(f, a, b);
        }
        match op {
            NatOp::Add => {
                self.apply(0, RAX, b, R14);
                from[1] = self.jcc(8);
            }
            NatOp::Monus => self.monus(b),
            NatOp::Mul => {
                match self.source(b, R14) {
                    Source::Num(n) => self.asm.imul_const(RAX, Rm::Reg(RAX), n),
                    Source::Rm(rm) => self.asm.imul(RAX, rm),
                }
                from[1] = self.jcc(0);
            }
            NatOp::And => self.apply(4, RAX, b, R14),
            NatOp::Or => self.apply(1, RAX, b, R14),
            NatOp::Xor => self.apply(6, RAX, b, R14),
            NatOp::Div | NatOp::Mod => {
                self.divide(b);
                if op == NatOp::Mod {
                    self.asm.copy(RAX, R14);
                }
            }
            NatOp::Pow => unreachable!("handled above"),
        }
        self.cold(from, path);
        self.give(v, RAX);
    }

    // Go to the slow path if an operand is large. rax holds the first one.
    fn signs(&mut self, f: &Ssa, a: u32, b: u32) -> usize {
        match (large(f, a), large(f, b)) {
            (false, false) => return 0,
            (true, false) => self.asm.op(0x85, RAX, Rm::Reg(RAX)),
            (false, true) => {
                let r = self.input(b, R14);
                self.asm.op(0x85, r, Rm::Reg(r));
            }
            (true, true) => {
                self.asm.copy(R15, RAX);
                self.apply(1, R15, b, R14);
            }
        }
        self.jcc(8)
    }

    fn monus(&mut self, b: u32) {
        self.asm.clear(R15);
        self.apply(5, RAX, b, R14);
        self.asm.cmov(2, RAX, Rm::Reg(R15));
    }

    // Divide rax, and leave the quotient in rax and the remainder in r14.
    fn divide(&mut self, b: u32) {
        self.fetch(R14, b);
        self.asm.copy(R15, RDX);
        let asm = &mut self.asm;
        asm.op(0x85, R14, Rm::Reg(R14));
        let zero = short(asm, 0x74);
        // Half the width is much faster on older processors.
        asm.copy(RDX, RAX);
        asm.op(0x0b, RDX, Rm::Reg(R14));
        asm.shift(5, RDX, 32);
        let wide = short(asm, 0x75);
        asm.op32(0xf7, 6, Rm::Reg(R14));
        let narrow = short(asm, 0xeb);
        land(asm, wide);
        asm.clear(RDX);
        asm.wide(6, Rm::Reg(R14));
        land(asm, narrow);
        asm.copy(R14, RDX);
        asm.copy(RDX, R15);
        let done = short(asm, 0xeb);
        land(asm, zero);
        asm.copy(R14, RAX);
        asm.clear(RAX);
        land(asm, done);
    }

    fn binary(&mut self, op: Bin, a: u32, b: u32, v: u32) {
        match op {
            Bin::FAdd | Bin::FSub | Bin::FMul | Bin::FDiv | Bin::Sqrt => {
                return self.float(op, a, b, v);
            }
            Bin::Float => {
                let r = self.input(a, RAX);
                let to = self.double_output(v);
                self.asm.sse_zero(to);
                self.asm.cvt(to, Rm::Reg(r));
                return self.transfer(self.loc(v), Loc::Xmm(to));
            }
            Bin::Canon => {
                let x = self.double(a, 0);
                self.asm.movq(0x7e, x, Rm::Reg(RAX));
                self.asm.sse(0x66, 0x2e, x, Rm::Reg(x));
                let ordered = short(&mut self.asm, 0x7b);
                self.asm.number(RAX, NAN);
                land(&mut self.asm, ordered);
                return self.give(v, RAX);
            }
            Bin::Add | Bin::Sub if self.add_to_register(op, a, b, v) => return,
            _ => {}
        }
        let commutes = matches!(op, Bin::Add | Bin::Mul | Bin::And | Bin::Or | Bin::Xor);
        let (a, b) = if commutes && self.loc(b) == self.loc(v) {
            (b, a)
        } else {
            (a, b)
        };
        // Compute in the result's register if the second operand is elsewhere.
        let simple = commutes || op == Bin::Sub;
        let r = match self.loc(v) {
            Loc::Reg(r) if simple && self.loc(b) != Loc::Reg(r) => r,
            _ => RAX,
        };
        self.fetch(r, a);
        match op {
            Bin::Add => self.apply(0, r, b, R14),
            Bin::Sub => self.apply(5, r, b, R14),
            Bin::And => self.apply(4, r, b, R14),
            Bin::Or => self.apply(1, r, b, R14),
            Bin::Xor => self.apply(6, r, b, R14),
            Bin::Mul => match self.source(b, R14) {
                Source::Num(n) => self.asm.imul_const(r, Rm::Reg(r), n),
                Source::Rm(rm) => self.asm.imul(r, rm),
            },
            Bin::Monus => self.monus(b),
            Bin::High => self.high(b),
            Bin::Div => self.divide(b),
            Bin::Rem => {
                self.divide(b);
                self.asm.copy(RAX, R14);
            }
            Bin::Shl | Bin::Shr => self.shift(op, b),
            Bin::Drop | Bin::Take => self.part(op, b),
            Bin::Popcnt => self.asm.popcnt(RAX, Rm::Reg(RAX)),
            _ => unreachable!("handled above"),
        }
        self.give(v, r);
    }

    // `lea` adds without destroying an operand.
    fn add_to_register(&mut self, op: Bin, a: u32, b: u32, v: u32) -> bool {
        let (Loc::Reg(out), Loc::Reg(x)) = (self.loc(v), self.loc(a)) else {
            return false;
        };
        if out == x {
            return false;
        }
        match (op, self.loc(b)) {
            (Bin::Add, Loc::Reg(y)) if y != out => {
                self.asm.op(LEA, out, Rm::Index(x, y, 0, 0));
            }
            (_, Loc::Const(n)) if i32::try_from(n).is_ok() => {
                let n = i32::try_from(n).unwrap();
                let n = if op == Bin::Add { n } else { -n };
                self.asm.op(LEA, out, Rm::Mem(x, n));
            }
            _ => return false,
        }
        true
    }

    fn high(&mut self, b: u32) {
        self.fetch(R14, b);
        self.asm.copy(R15, RDX);
        self.asm.wide(4, Rm::Reg(R14));
        self.asm.copy(RAX, RDX);
        self.asm.copy(RDX, R15);
    }

    fn shift(&mut self, op: Bin, b: u32) {
        let (group, prefix) = if op == Bin::Shl { (4, 1) } else { (5, 3) };
        if let Loc::Const(n) = self.loc(b) {
            match u8::try_from(n) {
                Ok(0) => {}
                Ok(n) if n < 64 => self.asm.shift(group, RAX, n),
                _ => self.asm.clear(RAX),
            }
            return;
        }
        let count = self.input(b, R14);
        self.asm.shift_by(prefix, RAX, RAX, count);
        self.asm.clear(R15);
        self.asm.group(7, Rm::Reg(count), 64);
        self.asm.cmov(3, RAX, Rm::Reg(R15));
    }

    // A shorter view, from the view in rax and a number of elements.
    fn part(&mut self, op: Bin, b: u32) {
        self.asm.op32(LOAD, R14, Rm::Reg(RAX));
        self.fetch(R15, b);
        self.asm.op(0x3b, R15, Rm::Reg(R14));
        self.asm.cmov(7, R15, Rm::Reg(R14));
        if op == Bin::Drop {
            // One element less moves the start by one.
            self.asm.op(0x2b, RAX, Rm::Reg(R15));
            self.asm.shift(4, R15, 32);
        } else {
            self.asm.op(0x2b, RAX, Rm::Reg(R14));
        }
        self.asm.op(0x03, RAX, Rm::Reg(R15));
    }

    // An XMM register holding the value.
    fn double(&mut self, v: u32, scratch: u8) -> u8 {
        if let Loc::Xmm(x) = self.loc(v) {
            return x;
        }
        self.transfer(Loc::Xmm(scratch), self.loc(v));
        scratch
    }

    fn double_output(&self, v: u32) -> u8 {
        if let Loc::Xmm(x) = self.loc(v) { x } else { 0 }
    }

    fn float(&mut self, op: Bin, a: u32, b: u32, v: u32) {
        let home = self.loc(v);
        let (a, b) = if matches!(op, Bin::FAdd | Bin::FMul) && self.loc(b) == home {
            (b, a)
        } else {
            (a, b)
        };
        let y = self.double(b, 1);
        let mut out = self.double_output(v);
        if op == Bin::Sqrt {
            self.asm.sse(0xf2, 0x51, out, Rm::Reg(y));
            return self.transfer(home, Loc::Xmm(out));
        }
        if out == y && self.loc(a) != Loc::Xmm(y) {
            out = 0;
        }
        self.transfer(Loc::Xmm(out), self.loc(a));
        let opcode = match op {
            Bin::FAdd => 0x58,
            Bin::FMul => 0x59,
            Bin::FSub => 0x5c,
            _ => 0x5e,
        };
        self.asm.sse(0xf2, opcode, out, Rm::Reg(y));
        self.transfer(home, Loc::Xmm(out));
    }

    /// Set the flags, and return the condition that holds.
    fn compare(&mut self, cond: Cond) -> Test {
        let Cond { test, class, a, b } = cond;
        if class == Class::Nat {
            self.fetch(RAX, a);
            let r = self.input(b, R14);
            self.asm.op(0x85, RAX, Rm::Reg(r));
            let from = self.jcc(8);
            self.asm.op(0x3b, RAX, Rm::Reg(r));
            let path = Path::Value(rt::NAT_ORDER, Loc::Reg(RAX), self.loc(b));
            self.cold([from, 0, 0], path);
            return test;
        }
        let (a, b, test) = if matches!(self.loc(a), Loc::Const(_)) {
            (b, a, test.swap())
        } else {
            (a, b, test)
        };
        let half = class == Class::Half;
        let right = self.source(b, R14);
        let left = match (self.loc(a), &right) {
            (Loc::Slot(n), Source::Num(_)) => Rm::Mem(RSP, n),
            _ => Rm::Reg(self.input(a, RAX)),
        };
        match (left, right) {
            (Rm::Reg(r), Source::Num(0)) if half => self.asm.op32(0x85, r, Rm::Reg(r)),
            (Rm::Reg(r), Source::Num(0)) => self.asm.op(0x85, r, Rm::Reg(r)),
            (left, Source::Num(n)) if half => self.asm.group32(7, left, n),
            (left, Source::Num(n)) => self.asm.group(7, left, n),
            (Rm::Reg(r), Source::Rm(rm)) if half => self.asm.op32(0x3b, r, rm),
            (Rm::Reg(r), Source::Rm(rm)) => self.asm.op(0x3b, r, rm),
            _ => unreachable!("one operand is in a register"),
        }
        test
    }

    fn retain(&mut self, kind: Kind, loc: Loc) {
        self.transfer(Loc::Reg(RAX), loc);
        if kind == Kind::Ptr {
            return self.asm.step32(0, Rm::Mem(RAX, 0));
        }
        self.asm.op(0x85, RAX, Rm::Reg(RAX));
        let from = self.jcc(8);
        self.cold([from, 0, 0], Path::Keep(loc));
    }

    fn release(&mut self, kind: Kind, loc: Loc) {
        self.transfer(Loc::Reg(RAX), loc);
        if kind == Kind::Ptr {
            self.asm.step32(1, Rm::Mem(RAX, 0));
            let from = self.jcc(4);
            return self.cold([from, 0, 0], Path::Destroy);
        }
        self.asm.op(0x85, RAX, Rm::Reg(RAX));
        let from = self.jcc(8);
        self.cold([from, 0, 0], Path::Drop(loc));
    }

    // Release the word in r15 without a cold path. This changes rax and r14.
    fn release_here(&mut self, kind: Kind) {
        let asm = &mut self.asm;
        asm.copy(RAX, R15);
        let small = (kind == Kind::Nat).then(|| {
            asm.op(0x85, RAX, Rm::Reg(RAX));
            let small = short(asm, 0x79);
            asm.untag(RAX);
            small
        });
        asm.step32(1, Rm::Mem(RAX, 0));
        let shared = short(asm, 0x75);
        self.helper(rt::DESTROY);
        land(&mut self.asm, shared);
        if let Some(small) = small {
            land(&mut self.asm, small);
        }
    }

    fn finish_colds(&mut self, f: &Ssa) {
        for i in 0..self.colds.len() {
            let Cold { from, back, op } = self.colds[i];
            let from: Vec<_> = from.into_iter().filter(|&at| at != 0).collect();
            if from.is_empty() {
                continue;
            }
            let here = self.asm.out.len();
            for at in from {
                patch(&mut self.asm.out, at, here);
            }
            let mut other = None;
            match op {
                Path::Value(address, a, b) => {
                    self.transfer(Loc::Reg(RAX), a);
                    if b != Loc::None {
                        self.transfer(Loc::Reg(R14), b);
                    }
                    self.helper(address);
                }
                Path::List(v, op) => self.slow_list(f, v, op),
                Path::Destroy => self.helper(rt::DESTROY),
                Path::Keep(loc) => {
                    self.transfer(Loc::Reg(RAX), loc);
                    self.asm.untag(RAX);
                    self.asm.step32(0, Rm::Mem(RAX, 0));
                }
                Path::Drop(loc) => {
                    self.transfer(Loc::Reg(RAX), loc);
                    self.asm.untag(RAX);
                    self.asm.step32(1, Rm::Mem(RAX, 0));
                    other = Some(self.jcc(5));
                    self.helper(rt::DESTROY);
                }
            }
            if let Some(at) = other {
                patch(&mut self.asm.out, at, back);
            }
            let at = self.asm.out.len() + 1;
            self.asm.out.extend([0xe9, 0, 0, 0, 0]);
            patch(&mut self.asm.out, at, back);
        }
        self.colds.clear();
    }

    fn slow_list(&mut self, f: &Ssa, v: u32, (_, inst): Op) {
        let Inst::List(op, run, elem) = inst else {
            unreachable!()
        };
        let args = f.args(run);
        self.outgoing(f, &args[..2], 0);
        self.transfer(Loc::Slot(16), Loc::Const(f.words[ix(elem)]));
        self.outgoing(f, &args[2..], 3);
        self.helper(match op {
            ListOp::Push => rt::PUSH,
            ListOp::Append => rt::APPEND,
            ListOp::Replace => rt::REPLACE,
        });
        self.incoming(v, 2);
    }
}

fn patch(out: &mut [u8], at: usize, target: usize) {
    let delta = target.wrapping_sub(at + 4);
    out[at..at + 4].copy_from_slice(&delta.to_le_bytes()[..4]);
}

/// A jump over fewer than 128 bytes.
fn short(asm: &mut Asm, opcode: u8) -> usize {
    asm.out.extend([opcode, 0]);
    asm.out.len()
}

fn land(asm: &mut Asm, from: usize) {
    let distance = asm.out.len() - from;
    asm.out[from - 1] = u8::try_from(distance).unwrap();
}

impl Emitter {
    /// Resolve calls between functions.
    pub(crate) fn resolve(&mut self, count: usize) {
        let mut starts = vec![0; count];
        for &(index, at) in &self.starts {
            starts[ix(index)] = ix(at);
        }
        for &(at, target) in &self.calls {
            patch(&mut self.asm.out, ix(at), starts[ix(target)]);
        }
    }
}
