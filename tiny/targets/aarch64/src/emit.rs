//! The private calling convention: the first seven arguments from x1, where C
//! has them after the heap, and results in x0, x17 and d0. Doubles have the
//! same numbers from d2. The caller saves every register that is in use, and
//! the link register too in a function without a frame.
//!
//! Each value gets its own register or frame slot. One walk over each function,
//! from its end to its start, assigns registers and writes code.
use crate::System;
use crate::encode::{
    ADD, EQUAL, FLOOR, FRAME, HEAP, HIGHER, LESS, LESS_OR_EQUAL, LINK, LOAD, LOAD_BYTE,
    LOAD_DOUBLE, LOAD_HALF, LOAD_PAIR, LOAD_SHORT, NOT_EQUAL, POP_PAIR, PUSH_PAIR, ROTATE, SP,
    STORE, STORE_BYTE, STORE_DOUBLE, STORE_HALF, STORE_SHORT, SUBS, WIDE, X0, X16, X17, ZERO,
    shifted_left,
};
use crate::exact::Slow;
use crate::homes::{DOUBLES, Homes, Loc, WORDS, argument};
use crate::runtime::{ARGC, Callee, GLOBALS, LIVE, Own, VIEWS};
use faun_tiny::Emitter;
use faun_tiny::ssa::{
    Bin, BlockId, End, FunId, Host, Inst, Owned, Repr, Ssa, Val, fits, literal, narrow, wide,
};

/// Arguments use the first of these. C routines keep the last ones, which
/// values get first.
pub(super) const REGS: [u8; 24] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27,
];
pub(super) const ARGS: usize = 7;
const RESULTS: [Loc; 3] = [Loc::Reg(X0), Loc::Reg(X17), Loc::Double(0)];

/// The registers that a C routine can change.
pub(super) const C: u64 = WORDS & 0xffff | 0xffff_00ff << 32;
/// The ones that a routine marked `QUICK` can change.
const QUICK: u64 = C & !0xfe00;

/// The routine then collects before it allocates a cell.
const STRESS: bool = option_env!("TINY_STRESS").is_some();

const fn changes(routine: Host) -> u64 {
    match routine {
        Host::Alloc | Host::Retain | Host::Release | Host::Recycle | Host::Record | Host::Cell => {
            QUICK
        }
        _ => C,
    }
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

/// Positions in the output are distances from its end, in instructions.
pub(super) struct Code {
    system: System,
    /// Instructions, from the last to the first.
    pub(super) out: Vec<u32>,
    constants: Vec<usize>,
    pub(super) starts: Vec<u32>,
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
    views: bool,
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
            calls: vec![],
            labels: vec![],
            homes: Homes::default(),
            moves: vec![],
            arrivals: vec![],
            loops: vec![],
            data: vec![],
            pages: vec![],
            frame: false,
            views: false,
            slow: vec![],
            image: vec![],
        }
    }

    fn startup(&mut self) {
        self.call(Own::Exit);
        self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        // A live node at exit is a compiler bug.
        self.trap();
        let end = self.position() - 1;
        let test = self.back_zero(X0, true);
        self.patch(test, end);
        self.memory(LOAD, X0, HEAP, LIVE);
        self.copy(Loc::Reg(1), Loc::Reg(X0));
        self.call(Callee(0));
        if self.views {
            self.memory(STORE, HEAP, HEAP, VIEWS); // Any value but 0
        }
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
    pub(super) const fn saved(&self, changed: u64) -> u64 {
        let link = if self.frame { 0 } else { 1 << LINK };
        self.homes.held() & changed | link
    }

    /// Write the fields of a new record or node in x0.
    fn fill(&mut self, fields: &[Val], v: Val) {
        for &x in fields {
            self.homes.read(x, 0);
        }
        self.give(v, X0);
        for (i, &x) in fields.iter().enumerate().rev() {
            self.put_item(x, (X0, field(i)), X17, 8);
        }
    }

    fn record(&mut self, fields: &[Val], mask: i64, v: Val) {
        self.fill(fields, v);
        let saved = self.saved(QUICK);
        self.restore(saved);
        self.call(Host::Record);
        self.number(2, 24 + 8 * i64::try_from(fields.len()).unwrap());
        self.number(1, mask);
        self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        self.save(saved);
    }

    fn alloc(&mut self, fields: &[Val], mask: u8, v: Val) {
        self.fill(fields, v);
        let saved = self.saved(QUICK);
        self.restore(saved);
        self.call(Host::Alloc);
        self.number(1, i64::from(mask) << 32 | 1); // one reference
        self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        self.save(saved);
    }

    /// Take the next free cell. The routine finds more of them.
    fn cell(&mut self, value: Val, size: i32) {
        let out = self.output(value);
        self.give(value, out);
        let end = self.position();
        // A pointer to a cell is 8 less than its address.
        self.apply(ADD, out, X0, Loc::Num(-8));
        self.memory(STORE, X16, HEAP, 2 * size);
        let test = self.back(Some(HIGHER));
        self.op(SUBS, ZERO, X16, X17);
        self.apply(ADD, X16, X0, Loc::Num(size));
        self.pair_at(LOAD_PAIR, X0, X17, HEAP, 2 * size);
        self.slow.push(Slow {
            callee: Host::Cell.into(),
            operands: [Loc::Num(size), Loc::None],
            to: Loc::Reg(out),
            end: narrow(end),
            tests: [narrow(test), 0],
            saved: self.saved(QUICK),
        });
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

    fn body(&mut self, f: &Ssa) {
        self.homes.begin(f);
        self.labels.resize(f.blocks.len(), 0);
        for (index, block) in f.blocks.iter().enumerate().rev() {
            if index > 0 && self.skips(f, index) {
                self.labels[index] = self.position();
                continue;
            }
            self.block(f, index);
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
            self.labels[index] = self.position();
        }
        debug_assert!(self.frame || self.homes.frame == 0);
        for (i, p) in f.blocks[0].params().enumerate() {
            self.queue(self.homes.loc(p), argument(i, self.homes.double(p)));
        }
        self.shuffle();
        if self.frame {
            if self.homes.frame != 0 {
                self.move_stack(-((self.homes.frame + 15) & !15));
            }
            self.copy_stack(FRAME, SP);
            self.pair(PUSH_PAIR, FRAME, LINK, -16);
        }
    }

    /// Whether jumps skip a block, because it only forwards its values.
    fn skips(&self, f: &Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        f.forwards(block)
            && match block.end {
                // Only a branch can go to a block without parameters. The code
                // that follows then has to be what the block jumps to.
                End::Jump(to, _) => {
                    to.index() > index
                        && (!block.params.is_empty() || self.falls_through(destination(f, to)))
                }
                _ => true,
            }
    }

    // Emit the terminator first. A branch can consume a comparison, and
    // a return can consume a call. Emit the instructions that remain.
    fn block(&mut self, f: &Ssa, index: usize) {
        let block = &f.blocks[index];
        let code = &f.code[block.range()];
        let code = match block.end {
            End::Return(args) => self.leave(f, code, f.args(args)),
            End::Branch(test, yes, no) => self.branch(index, code, test, yes, destination(f, no)),
            End::Jump(to, args) => {
                let to = destination(f, to);
                let target = &f.blocks[to.index()];
                if matches!(target.end, End::Return(_)) && f.forwards(target) {
                    self.leave(f, code, f.args(args))
                } else {
                    self.edge(f, index, to, f.args(args));
                    code
                }
            }
        };
        for i in (0..code.len()).rev() {
            self.instruction(f, code, i);
        }
    }

    // Return, or replace a call by a jump. Give back the code that comes before.
    fn leave<'a>(&mut self, f: &'a Ssa, code: Insts<'a>, results: &[Val]) -> Insts<'a> {
        if let Some((before, target, args, stride)) = tail(f, code, results) {
            self.go(target, false);
            self.drop_frame();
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
        self.homes.read(test, 0);
        let at = self.back_zero(self.input(test, X0), true);
        self.patch(at, self.labels[no.index()]);
        self.fetch(test, X0);
        code
    }

    /// Whether the code written last, which runs next, belongs to a block.
    fn falls_through(&self, to: BlockId) -> bool {
        self.labels[to.index()] == self.position()
    }

    fn edge(&mut self, f: &Ssa, index: usize, to: BlockId, values: &[Val]) {
        let target = &f.blocks[to.index()];
        if to.index() < index {
            return self.repeat(f, index, to.index(), values);
        }
        if !self.falls_through(to) {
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
        let used = self.loop_inputs(f, header, index, first);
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

    fn loop_inputs(&mut self, f: &Ssa, header: usize, index: usize, first: Val) -> u32 {
        let params = f.blocks[header].params.len();
        // Values from outside need the same register in the whole loop.
        // Parameters that nothing reads need none.
        let mut used = 0_u32;
        let homes = &mut self.homes;
        f.inputs(header, index, |v| {
            match v.index().checked_sub(first.index()) {
                None => homes.outside(v),
                Some(p) if p < params => used |= 1 << p.min(31),
                Some(_) => {}
            }
        });
        used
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
        self.patch(back, self.position());
    }

    fn instruction(&mut self, f: &Ssa, code: Insts<'_>, index: usize) {
        let (value, inst) = code[index];
        let home = (value != Val::NONE).then(|| self.homes.loc(value));
        let home = home.unwrap_or(Loc::None);
        self.homes.release(home);
        match inst {
            Inst::Retain(x) => self.reference(x, Host::Retain),
            Inst::Release(x) => self.reference(x, Host::Release),
            Inst::Recycle(x) => self.reference(x, Host::Recycle),
            Inst::Share(x, parent, own, outer) => self.share((x, own), (parent, outer)),
            Inst::Store(list, at, item) => self.store(list, at, item),
            Inst::Call(target, args) => {
                let all = WORDS | DOUBLES;
                self.call_with(value, Callee(target.index()), f.args(args), all, None);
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
            Inst::Alloc(fields, mask) => self.alloc(f.args(fields), mask, value),
            Inst::Numeral(first, end) | Inst::Literal(first, end) => {
                let words = &f.literals[wide(first)..wide(end)];
                self.literal(value, inst, words);
            }
            Inst::Read(list, at) => self.read(list, at, value),
        }
    }

    fn host(&mut self, routine: Host, value: Val, args: &[Val], stride: Option<u8>) {
        match (routine, args) {
            (Host::Cell, &[size])
                if !STRESS && let Loc::Num(size @ 0..=248) = self.homes.loc(size) =>
            {
                self.cell(value, size);
            }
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
            _ => self.call_with(value, routine.into(), args, changes(routine), stride),
        }
    }

    fn reference(&mut self, input: Val, op: Host) {
        let from = self.homes.read(input, 0);
        let saved = self.saved(QUICK);
        self.restore(saved);
        self.call(op);
        self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
        self.copy(Loc::Reg(1), from);
        self.save(saved);
    }

    /// Set a value's bit, unless it's an error or it's already set. A
    /// literal's bit is always set.
    fn share(&mut self, (x, own): (Val, Owned), (parent, outer): (Val, Owned)) {
        let end = self.position();
        self.homes.read(x, 0);
        let r = self.input(x, X0);
        self.memory(STORE_BYTE, X17, r, own.offset());
        self.set_bits(X17, 4);
        self.jump_if_bit(end);
        self.memory(LOAD_BYTE, X17, r, own.offset());
        self.jump(Some(LESS_OR_EQUAL), end);
        self.apply(SUBS, ZERO, r, Loc::Num(0));
        self.fetch(x, X0);
        if parent != Val::NONE {
            self.homes.read(parent, 0);
            let at = self.back(Some(EQUAL));
            self.patch(at, end);
            self.test_bits(X17, 4);
            self.memory(LOAD_BYTE, X17, self.input(parent, X17), outer.offset());
            self.fetch(parent, X17);
        }
    }

    /// Jump if the shared bit of a byte in x17 is set.
    fn jump_if_bit(&mut self, end: usize) {
        self.jump(Some(NOT_EQUAL), end);
        self.test_bits(X17, 4);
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
        self.give(v, X0);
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
        }
        self.starts[id] = narrow(self.position());
        self.slow_paths();
    }

    fn allow_list_views(&mut self) {
        self.views = true;
    }

    fn finish(&mut self) -> &[u8] {
        self.link();
        &self.image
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
        Inst::Host(Host::Cell | Host::Floor | Host::RotateRight, _) => return None,
        Inst::Host(routine, args) => (routine.into(), args),
        _ => return None,
    };
    (v == results[0] && args.len() <= f.arity().max(ARGS))
        .then(|| (&code[..i], target, f.args(args), f.stride((v, inst))))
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
