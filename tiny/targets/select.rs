//! Select instructions for one SSA function. Each target encodes them
//! backwards, starting with the uses of a result.
use super::memory::TAG;
use super::{
    ARGS, BELOW, BELOW_EQUAL, BITS, Code, DOUBLES, EQUAL, Exact, HEAP, LESS, LESS_EQUAL, Loc, Miss,
    REGS, RESULT, RESULTS, WORDS, argument,
};
use super::{Mask, SPARE, Start, flow::needed};
use crate::runtime::{ARGC, Callee, GLOBALS};
use faun_tiny::Emitter;
use faun_tiny::ssa::{
    Bin, Constants, FunId, Host, Inst, Repr, Ssa, Tagged, Val, literal, narrow, wide,
};

/// A function with more values than this often keeps some in a frame.
const LARGE: usize = 64;

/// A call after the function, reached when the inline operation fails.
pub(super) struct Slow {
    callee: Callee,
    /// For a renewed record, the kind to write after allocating fresh storage.
    pub(super) kind: i32,
    operands: [Loc; 3],
    /// With no destination, the call sets the flags.
    to: Loc,
    /// The argument after the operands, and at least the third.
    more: i32,
    end: u32,
    pub(super) tests: [u32; 4],
    /// The registers whose values the code at `end` still reads.
    live: Mask,
}

/// Whether a value is a sum or a difference, as an index that wraps around usually is.
fn is_sum(f: &Ssa, v: Val) -> bool {
    let sum = |inst| matches!(inst, Inst::Binary(Bin::Add | Bin::Sub, ..));
    f.code.iter().any(|&(x, inst)| x == v && sum(inst))
}

impl Emitter for Code {
    fn function(&mut self, id: FunId, f: &Ssa) {
        let id = id.index();
        self.caller = id;
        self.reserve_function(id);
        if f.constant {
            self.constants.push(id);
        }
        // Assume that every value gets a register until one doesn't.
        self.frame = f.arity() > ARGS || f.framed || f.repr.len() > LARGE;
        let start = self.mark();
        let incoming = self.functions[id].2;
        if !self.body(f, self.frame && !super::FRAMED) {
            self.rewind(start);
            // A recursive call may have picked registers in the discarded body.
            self.functions[id].2 = incoming;
            self.frame = true;
            self.body(f, false);
        }
        self.functions[id].0 = narrow(self.position());
        self.functions[id].1 = self.homes.written;
        self.last_drops();
        self.slow_paths();
    }

    fn tagged(&mut self, types: &Tagged) {
        self.tagged = *types;
    }

    fn vectors(&self) -> bool {
        super::VECTORS
    }

    fn finish(&mut self) -> &[u8] {
        self.link()
    }
}

/// Instructions and the values they define.
pub(crate) type Insts<'a> = &'a [(Val, Inst)];

pub(super) fn field(index: usize) -> i32 {
    8 * i32::try_from(index).unwrap()
}

/// Where the results that don't fit registers are in the heap state.
const MORE: i32 = GLOBALS - 128;

impl Code {
    pub(super) fn instruction(&mut self, f: &Ssa, block: usize, code: Insts<'_>, index: usize) {
        let (value, inst) = code[index];
        let home = self.destination(value);
        match inst {
            Inst::StoreBytes(list, at, word) => self.store((list, at, 0), word, Some(8)),
            Inst::Store(list, at, item, i) => self.store((list, at, i), item, None),
            Inst::Replace(list, at, item, i) => {
                self.store((list, at, i), item, None);
                self.drop_slot(list, at, i);
            }
            Inst::Call(target, args) => {
                self.call_with(value, Callee(target.index()), f.args(args), [None; 2]);
            }
            Inst::Effect(..)
            | Inst::ReleaseRest(..)
            | Inst::Renew(..)
            | Inst::TakeField(..)
            | Inst::TakeItem(..)
            | Inst::Vacate(..) => self.references(&code[..index], value, inst),
            Inst::Host(Host::Demand, _) if home == Loc::None => (),
            Inst::Host(op, args) => {
                self.host_call(op, value, f.args(args), f.constants(code[index]));
            }
            _ if home == Loc::None || matches!(inst, Inst::Num(_)) => (),
            Inst::Binary(op, a, b) => self.arithmetic(f, block, op, [a, b], value, &code[..index]),
            Inst::Result(i) => self.result(home, wide(i)),
            Inst::Global(slot) => self.global(value, slot),
            Inst::Num(_) | Inst::Words(..) => unreachable!(),
            Inst::Argc => self.global(value, 0),
            Inst::Field(base, i) => self.load_field(value, base, self.place(base, value, i)),
            Inst::Move(x) => self.pass(x, home),
            Inst::Length(base) => self.load_field(value, base, (0, 8)),
            Inst::Space(words) => self.space(value, usize::from(words) - self.tags(value)),
            Inst::Record(_) | Inst::Refill(..) => self.record(f, inst, value, &code[..index]),
            Inst::Numeral(first, end) | Inst::Literal(first, end) => {
                let words = &f.literals[wide(first)..wide(end)];
                self.literal(value, inst, words);
            }
            Inst::Read(list, at, i) => self.read((list, at, i), value),
            Inst::MoveItem(list, at) => self.read((list, at, 0), value),
        }
    }

    fn result(&mut self, to: Loc, i: usize) {
        match RESULTS.get(i) {
            Some(&from) => self.copy(to, from),
            None => self.load(to, Self::memory_at(HEAP, MORE + field(i)), 8),
        }
    }

    fn pass(&mut self, x: Val, to: Loc) {
        let from = self.homes.read(x, to.register().unwrap_or(0));
        self.copy(to, from);
    }

    fn destination(&mut self, value: Val) -> Loc {
        if value == Val::NONE {
            return Loc::None;
        }
        self.homes.at = value;
        let home = self.homes.loc(value);
        self.homes.release(home);
        home
    }

    /// Count or move references.
    fn references(&mut self, before: Insts<'_>, value: Val, inst: Inst) {
        match inst {
            Inst::Effect(op, x) if self.homes.ty(x).number() => self.count_number(before, op, x),
            Inst::Effect(op, x) if !self.count(op, x) => self.host(op, value, &[x], [None; 2]),
            Inst::ReleaseRest(x, taken, numbers) => {
                let [taken, numbers] = [taken, numbers].map(|bits| bits >> self.tags(x));
                if !self.release_rest(x, taken, numbers) {
                    self.host(Host::ReleaseRest, value, &[x], [Some(taken), None]);
                }
            }
            Inst::Renew(x, taken, numbers, kept, words) => {
                let tags = self.tags(x);
                let words = words - u8::from(tags != 0);
                self.renew(x, [taken, numbers, kept].map(|bits| bits >> tags), words);
            }
            Inst::TakeField(x, i) => {
                let i = i - u8::from(self.tags(x) != 0);
                if !self.take_field(x, i, value) {
                    self.host(Host::TakeField, value, &[x], [Some(i.into()), None]);
                }
            }
            Inst::TakeItem(x, at, i) if !self.take_item(x, (at, i), value) => {
                self.host(Host::TakeItem, value, &[x, at], [Some(i.into()), None]);
            }
            Inst::Vacate(x, at, i) => {
                self.host(Host::Vacate, value, &[x, at], [Some(i.into()), None]);
            }
            _ => (),
        }
    }

    /// Find homes for the operands of arithmetic. `plain` arithmetic can't fail.
    fn operands(&mut self, op: Bin, [a, b]: [Val; 2], result: Val, plain: bool, before: Insts<'_>) {
        if self.homes.locates(result) {
            self.homes.locate([a, b]);
        }
        self.homes.after = self.homes.live;
        let frame = self.homes.frame;
        let home = self.homes.loc(result);
        let mut near = home.register().unwrap_or(0);
        // The slow path of exact arithmetic reads both operands after the
        // result is there.
        let apart = !plain && self.homes.ty(result).exact() && op != Bin::To && !op.compares();
        if apart {
            self.homes.occupy(home);
            near = 0;
        }
        self.homes.read(a, near);
        let other = match op {
            Bin::Shl | Bin::Shr => super::AMOUNT,
            Bin::Add | Bin::Mul | Bin::And | Bin::Or | Bin::Xor => near,
            _ => 0,
        };
        self.homes.read(b, other);
        if apart {
            self.homes.release(home);
            // An operand that the result replaces still needs that home.
            self.homes.read(a, near);
            self.homes.read(b, other);
        }
        // Nothing else reads an operand that has just got a slot.
        if super::PASSES_ON && self.homes.frame != frame {
            self.pass_on(Inst::Binary(op, a, b), result, before, frame);
        }
    }

    /// Leave an operand without a register in the scratch register if the instruction
    /// right before computes it.
    fn pass_on(&mut self, inst: Inst, result: Val, before: Insts<'_>, frame: i32) {
        let Inst::Binary(op, a, b) = inst else { return };
        let last = before.iter().rev().find(|c| !matches!(c.1, Inst::Num(_)));
        let Some(&(v, made)) = last.filter(|c| c.0 == a || c.0 == b) else {
            return;
        };
        // Subtraction and division need the result apart from the right operand.
        let home = self.homes.loc(result).register();
        let apart = home.is_some_and(|r| (WORDS | DOUBLES) >> r & 1 != 0);
        if (v == a || apart || !matches!(op, Bin::Sub | Bin::Div))
            && self.simple(result, inst)
            && self.simple(v, made)
        {
            self.homes.unspill(v, frame);
        }
    }

    /// Whether an instruction leaves the scratch register alone until it has read
    /// its operands, and can give its result there.
    fn simple(&self, v: Val, inst: Inst) -> bool {
        let homes = &self.homes;
        match inst {
            Inst::Read(..) | Inst::Field(..) => !homes.vector(v),
            Inst::Host(Host::RotateRight, _) => true,
            Inst::Binary(op, _, b) if homes.double(v) => {
                matches!(op, Bin::Add | Bin::Sub | Bin::Mul | Bin::Div) && !homes.vector(b)
            }
            Inst::Binary(Bin::Shl | Bin::Shr, _, n) => {
                !homes.ty(v).number() && matches!(homes.loc(n), Loc::Num(_))
            }
            Inst::Binary(op, a, b) => {
                matches!(
                    op,
                    Bin::Add | Bin::Sub | Bin::Mul | Bin::And | Bin::Or | Bin::Xor
                ) && [a, b, v].iter().all(|&v| !homes.ty(v).number())
            }
            _ => false,
        }
    }

    /// Whether `result` could go below zero, where a natural stops.
    fn saturates(&self, f: &Ssa, block: usize, result: Val, from: Val, take: Val) -> bool {
        let [least, most] = [from, take].map(|v| self.homes.ranges[v.index()]);
        self.homes.ty(result) == Repr::NAT && least.min < most.max && !f.covers(block, from, take)
    }

    fn arithmetic(
        &mut self,
        ssa: &Ssa,
        block: usize,
        op: Bin,
        [a, b]: [Val; 2],
        result: Val,
        before: Insts<'_>,
    ) {
        let home = self.homes.loc(result);
        // Numbers that can't be large are like machine words, except that
        // subtracting naturals can have to stop at zero.
        let plain = [a, b, result].iter().all(|&v| self.homes.small(v))
            && !matches!(op, Bin::Shl | Bin::Shr)
            && (op != Bin::Sub || !self.saturates(ssa, block, result, a, b));
        self.operands(op, [a, b], result, plain, before);
        match op {
            _ if op.compares() => self.comparison(op, a, b, result),
            Bin::To if self.homes.ty(a).exact() && self.homes.ty(result).exact() => {
                self.copy(home, self.homes.loc(a));
            }
            Bin::To if !self.homes.double(result) => self.convert(a, result),
            _ if self.homes.vector(result) || self.homes.vector(b) => self.wide(op, a, b, result),
            _ if self.homes.double(result) && op != Bin::Xor => self.float(op, a, b, result),
            Bin::Div | Bin::Rem => {
                // A machine that produces both results needs only one divide.
                let other = if op == Bin::Div { Bin::Rem } else { Bin::Div };
                let ready = super::PAIRED_DIVIDE
                    && matches!(before.last(), Some(&(value, Inst::Binary(prev, x, y)))
                        if (prev, x, y) == (other, a, b) && self.homes.loc(value) != Loc::None);
                let routine = self.division(op, ready);
                self.divide(op, [a, b], result, routine, is_sum(ssa, a));
            }
            // An unchecked index still needs a test for overflow.
            Bin::Mul
                if self.homes.ty(result) != Repr::NUMERAL
                    && (self.homes.ty(a).exact() || self.homes.ty(b).exact())
                    && self.homes.bits(a) + self.homes.bits(b) > BITS =>
            {
                self.exact(op, a, b, result);
            }
            _ if self.homes.ty(result).exact() && !plain => self.exact(op, a, b, result),
            Bin::Shl | Bin::Shr => self.shift(op, a, b, result),
            Bin::Min | Bin::Max => {
                let out = self.output(result);
                self.give(result, out);
                self.extreme(op, a, b, out);
            }
            _ => {
                let [x, y] = [a, b].map(|v| self.homes.loc(v));
                self.binary_word(op, x, y, home, self.homes.ty(result));
            }
        }
    }

    /// The routine for the slow path of a division, unless the instruction before
    /// is `ready` to give this result too.
    const fn division(&mut self, op: Bin, ready: bool) -> Option<Exact> {
        let paired = std::mem::replace(&mut self.paired, ready);
        match op {
            _ if ready => None,
            _ if paired => Some(Exact::DivRem),
            Bin::Div => Some(Exact::Div),
            _ => Some(Exact::Rem),
        }
    }

    fn literal(&mut self, value: Val, inst: Inst, words: &[i64]) {
        let reg = self.output(value);
        self.give(value, reg);
        if self.homes.ty(value).is_record() {
            // A constructor without fields and the zeros after it, or one that nothing reads.
            let (tag, fields) = words.split_at(self.tags(value));
            let header = tag
                .first()
                .map_or(-1, |tag| tag << 48 | i64::from(u32::MAX));
            self.data.extend(header.to_le_bytes());
            self.address(reg, self.data.len());
            self.data
                .extend(fields.iter().flat_map(|word| word.to_le_bytes()));
            return;
        }
        if matches!(inst, Inst::Literal(..)) {
            let size = self.stride(value);
            let at = literal(&mut self.data, words, size);
            return self.address(reg, at);
        }
        if self.homes.ty(value).exact() {
            self.tag_pointer(reg);
        } else {
            return self.number(reg, words[0]);
        }
        self.data.extend((-1i64).to_le_bytes());
        self.address(reg, self.data.len());
        self.data.extend(words.len().to_le_bytes());
        for word in words {
            self.data.extend(word.to_le_bytes());
        }
    }

    pub(super) fn stride(&self, list: Val) -> u8 {
        // A record takes several words, which have indexes of their own.
        self.homes.ty(list).unit()
    }

    /// The offset of a word of the first item from the list, and its size.
    pub(super) fn part(&self, list: Val, i: u8) -> (i32, u8) {
        if i > 0 && self.homes.ty(list).stride() == 1 {
            return (8, i); // A wider number.
        }
        (
            8 + i32::from(self.stride(list)) * i32::from(i),
            self.stride(list),
        )
    }

    fn read(&mut self, (list, index, i): (Val, Val, u8), result: Val) {
        self.homes.read(list, 0);
        self.homes.read(index, 0);
        self.homes.locate([list, index]);
        let (from, size) = self.item(list, index, i);
        if self.homes.vector(result) {
            self.load_vector(result, from);
        } else {
            let signed = self.homes.ty(result).unborrowed() == Repr::INT;
            self.load_number(self.homes.loc(result), from, size, signed);
        }
        self.locate(list, index);
    }

    pub(super) fn store(&mut self, (list, index, i): (Val, Val, u8), item: Val, width: Option<u8>) {
        for input in [list, index, item] {
            self.homes.read(input, 0);
        }
        // The list has to know that it has a large number.
        if self.homes.loc(index) != Loc::Num(-1) && !self.homes.small(item) {
            let end = self.position();
            let test = self.check(item);
            let words = i32::from(self.homes.ty(list).stride() / 8);
            let kind = 3 | words << 4 | 256 << i;
            let list = [self.homes.loc(list), Loc::None, Loc::None];
            self.leave_with(Exact::MarkItems, list, Loc::None, end, &[test], kind);
        }
        let (to, size) = self.item(list, index, i);
        if self.homes.vector(item) {
            self.store_vector(item, to);
        } else {
            self.write_item(self.homes.loc(item), to, width.unwrap_or(size));
        }
        self.locate(list, index);
    }

    fn global(&mut self, value: Val, slot: u16) {
        if slot == 0 {
            self.start = self.start.max(Start::Argc);
        }
        let offset = if slot == 0 {
            ARGC
        } else {
            GLOBALS + 8 * (i32::from(slot) - 1)
        };
        self.load(self.homes.loc(value), Self::memory_at(HEAP, offset), 8);
    }

    /// How many of the fields of a record are in its header: its tag or none.
    fn tags(&self, record: Val) -> usize {
        usize::from(self.tagged.has(self.homes.ty(record)))
    }

    /// The offset of a field and its size.
    pub(super) fn place(&self, record: Val, value: Val, i: u32) -> (i32, u8) {
        let i = wide(i).checked_sub(self.tags(record));
        i.map_or((TAG, 1), |i| (field(i), self.width(value)))
    }

    fn load_field(&mut self, value: Val, base: Val, (offset, size): (i32, u8)) {
        self.homes.read(base, 0);
        self.homes.locate([base]);
        let from = Self::memory_at(self.input(base, RESULT), offset);
        self.load(self.homes.loc(value), from, size);
        self.fetch(base, RESULT);
    }

    /// How many bytes a field takes.
    pub(super) fn width(&self, field: Val) -> u8 {
        if self.homes.ty(field) == Repr::HALF {
            4
        } else {
            8
        }
    }

    /// Make a record, in new memory or in that of an old one, which can have some of
    /// the fields already.
    fn record(&mut self, f: &Ssa, inst: Inst, v: Val, before: Insts<'_>) {
        let (old, fields, kept) = match inst {
            Inst::Record(fields) => (None, f.args(fields), 0),
            Inst::Refill(args, kept) => (Some(f.args(args)[0]), &f.args(args)[1..], kept),
            _ => unreachable!(),
        };
        let (tag, fields) = fields.split_at(self.tags(v));
        let kept = kept >> tag.len();
        // A large number needs its bit in the mask.
        let new = |homes: &crate::emit::Homes, i: usize| {
            kept >> i.min(15) & 1 == 0 || !homes.small(fields[i])
        };
        for (i, &x) in fields.iter().enumerate() {
            if new(&self.homes, i) {
                self.homes.read(x, 0);
            }
        }
        for &x in tag {
            self.homes.read(x, 0);
        }
        let wanted = self.homes.loc(v).register().unwrap_or(0);
        let old = old.map(|x| self.homes.read(x, wanted));
        let to = old.and_then(Loc::register).unwrap_or(RESULT);
        self.give(v, to);
        self.mark_large(to, fields);
        let mut mask = 0;
        for (i, &x) in fields.iter().enumerate().rev() {
            mask =
                (mask << 1) | usize::from(self.homes.ty(x).pointer() && self.homes.ty(x).counted());
            if new(&self.homes, i) {
                self.write_item(self.homes.loc(x), Self::memory_at(to, field(i)), 8);
            }
        }
        let tag = tag.first().map_or(0, |&x| self.known_tag(to, x));
        if let Some(old) = old {
            if !self.same_header(before, f, inst, mask, fields, tag) {
                self.describe(to, mask, fields.len(), tag);
            }
            self.bring(old, RESULT);
        } else {
            self.allocate(mask, fields.len(), tag);
        }
    }

    /// When a record keeps its plain fields and gives up all its children,
    /// one comparison can check its whole header. Only the slow path writes it.
    fn same_header(
        &mut self,
        before: Insts<'_>,
        f: &Ssa,
        inst: Inst,
        mask: usize,
        fields: &[Val],
        tag: usize,
    ) -> bool {
        let Inst::Refill(args, kept) = inst else {
            return false;
        };
        let old = f.args(args)[0];
        let last = before.iter().rev().find(|c| {
            !matches!(
                c.1,
                Inst::Num(_) | Inst::Field(..) | Inst::Binary(..) | Inst::Effect(Host::Drop, _)
            )
        });
        let Some(&(_, Inst::Renew(x, taken, ..))) = last else {
            return false;
        };
        let tags = self.tags(x);
        let all = (1 << fields.len()) - 1;
        if x != old
            || tag == 0
            || mask != usize::from(taken >> tags)
            || mask | usize::from(kept >> tags) != all
            || !fields.iter().all(|&v| self.homes.small(v))
        {
            return false;
        }
        self.homes.renew_kind = Some(Self::kind(mask, fields.len(), tag));
        true
    }

    /// Note which fields of a new record have a large number.
    fn mark_large(&mut self, record: u8, fields: &[Val]) {
        for (i, &x) in (0..).zip(fields) {
            if !self.homes.small(x) {
                let end = self.position();
                let test = self.check(x);
                let operands = [Loc::Reg(record), Loc::None, Loc::None];
                self.leave_with(Exact::MarkField, operands, operands[0], end, &[test], i);
            }
        }
    }

    /// The tag to put in a new header. Write one that isn't constant after that.
    fn known_tag(&mut self, record: u8, tag: Val) -> usize {
        if let Loc::Num(n) = self.homes.loc(tag) {
            return usize::try_from(n).unwrap();
        }
        self.write_item(self.homes.loc(tag), Self::memory_at(record, TAG), 1);
        0
    }

    pub(super) fn start_program(&mut self) {
        self.call(Callee(0));
        // A constant is emitted after the constants it reads.
        for id in std::mem::take(&mut self.constants).into_iter().rev() {
            self.call_result(Host::Freeze);
            self.call(Callee(id));
        }
    }

    fn call_result(&mut self, routine: impl Into<Callee>) {
        self.call(routine);
        self.copy(Loc::Reg(REGS[0]), RESULTS[0]);
    }

    /// Pass the arguments of a tail call to this function, in the block `index`. The
    /// first call that this meets chooses where, if possible the homes of the parameters.
    fn again(&mut self, f: &Ssa, index: usize, args: &[Val]) {
        let until = needed(f, 0, index);
        let params = || (0..args.len()).map(Val::new).zip(args.iter().copied());
        for ((p, v), &until) in params().zip(&until) {
            if p != v {
                self.homes.settle(p, v, until);
            }
        }
        if self.steps.is_empty() {
            self.steps.resize(args.len(), Loc::None);
            // Only the last of them can use any register.
            for (p, v) in params() {
                if p == v || self.homes.loc(p) != Loc::None {
                    self.steps[p.index()] = self.homes.step(p, v, &[]);
                }
            }
            for (p, v) in params() {
                if self.steps[p.index()] == Loc::None {
                    self.steps[p.index()] = self.homes.step(p, v, &self.steps);
                }
            }
        }
        for (i, &v) in args.iter().enumerate() {
            let to = self.steps[i];
            let from = self.homes.read(v, to.register().unwrap_or(0));
            self.homes.written |= to.register().map_or(0, |r| 1 << r);
            self.queue(to, from);
        }
        self.shuffle();
    }

    fn tail_call(
        &mut self,
        f: &Ssa,
        index: usize,
        (inst, args): (Inst, &[Val]),
        constants: Constants,
    ) -> bool {
        let target = match inst {
            Inst::Call(fun, _) => Callee(fun.index()),
            Inst::Host(
                Host::Floor
                | Host::RotateRight
                | Host::Frame
                | Host::Enter
                | Host::Leave
                | Host::Append
                | Host::Private
                | Host::SetWord,
                _,
            ) => return false,
            Inst::Host(routine, _) => routine.into(),
            _ => unreachable!(),
        };
        // Jumping back to the start of a function needs no more stack.
        if target.0 < self.caller {
            self.start = Start::Watched;
        }
        if target.0 == self.caller {
            if self.room != 0 {
                self.leave_room();
            }
            let back = self.back(None);
            self.labels.push(back);
            self.again(f, index, args);
            return true;
        }
        self.go(target, false);
        self.drop_frame();
        self.around(target, args, constants);
        self.arguments(args, target, constants);
        true
    }

    pub(crate) fn call_with(&mut self, v: Val, callee: Callee, args: &[Val], constants: Constants) {
        let saved = self.around(callee, args, constants);
        if v != Val::NONE {
            self.give(v, RESULT);
        }
        self.restore(saved);
        let (registers, stack) = args.split_at(args.len().min(ARGS));
        let size = self.pop_args(stack.len());
        // Every cycle of calls has one to the same or a lower number.
        if callee.0 <= self.caller {
            self.start = Start::Watched;
        }
        self.go(callee, true);
        self.arguments(registers, callee, constants);
        self.push_args(stack, size);
        self.save(saved);
    }

    /// Call a routine for integers, which also gives back the operands to take.
    pub(crate) fn call_exact(&mut self, v: Val, routine: Exact, a: Val, b: Val) {
        let takes = std::mem::take(&mut self.takes);
        self.call_with(v, routine.into(), &[a, b], [Some(takes.into()), None]);
    }

    fn reserve_function(&mut self, id: usize) {
        if self.functions.len() <= id {
            self.functions.resize(id + 1, (0, WORDS | DOUBLES, None));
        }
    }

    /// Zero stands for the usual register at that argument position.
    pub(super) fn parameter(&self, callee: Callee, i: usize, double: bool) -> Loc {
        if let Some((_, _, Some(rs))) = self.functions.get(callee.0)
            && i < ARGS
            && rs[i] != 0
        {
            return Loc::from_register(rs[i]);
        }
        argument(i, callee.routine().is_none() && double)
    }

    /// The registers to save around a call. Moving an argument into place changes
    /// a register too, unless the argument already lives there.
    fn around(&mut self, callee: Callee, args: &[Val], constants: Constants) -> Mask {
        let own = callee.0 == self.caller;
        let mut changed = if own { 0 } else { self.changes(callee) };
        for (i, &x) in args.iter().enumerate().take(ARGS) {
            let to = self.parameter(callee, i, self.homes.double(x));
            if self.homes.loc(x) != to {
                changed |= to.register().map_or(0, |r| 1 << r);
            }
        }
        for i in 0..constants.iter().flatten().count() {
            changed |= 1 << REGS[args.len() + i];
        }
        let saved = self.saved(changed);
        // What it changes itself is only known at its start.
        if own { self.homes.live | saved } else { saved }
    }

    fn arguments(&mut self, args: &[Val], callee: Callee, constants: Constants) {
        for (i, n) in constants.into_iter().flatten().enumerate() {
            if callee == Host::SplitPrefix.into() {
                self.homes.frame += i32::from(n);
                self.stack_address(REGS[args.len()], self.homes.frame);
            } else {
                self.copy(argument(args.len() + i, false), Loc::Num(n.into()));
            }
        }
        let first = callee.0 == self.caller && self.functions[self.caller].2.is_none();
        let mut registers = [0; ARGS];
        for (i, &x) in args.iter().enumerate() {
            let to = self.parameter(callee, i, self.homes.double(x));
            let from = self.homes.read(x, to.register().unwrap_or(0));
            // An unchanged parameter of a recursive call can stay where it is
            // if no other argument needs that register.
            if first
                && i < ARGS
                && x.index() == i
                && let Loc::Reg(r) = from
                && !REGS[..args.len().min(ARGS)].contains(&r)
            {
                registers[i] = r;
            } else {
                self.queue(to, from);
            }
        }
        if callee.routine().is_none() {
            self.reserve_function(callee.0);
            self.functions[callee.0].2.get_or_insert(registers);
        }
        self.shuffle();
    }

    // Return, or replace a call by a jump. Give back the code that comes before.
    pub(super) fn leave<'a>(
        &mut self,
        f: &'a Ssa,
        index: usize,
        code: Insts<'a>,
        results: &[Val],
    ) -> Insts<'a> {
        if let Some(i) = faun_tiny::ssa::returned_call(code, results)
            && let Inst::Call(_, args) | Inst::Host(_, args) = code[i].1
            && args.len() <= f.arity().max(ARGS)
        {
            self.homes.reach(f.blocks[index].range().start + i);
            // Pass the preceding call's result straight to the argument moves.
            // Stack arguments can use the result register as scratch.
            if args.len() <= ARGS
                && matches!(code[i].1, Inst::Call(..))
                && let Some(&(v, Inst::Call(..))) = code[..i].last()
                && f.args(args).contains(&v)
            {
                self.homes.set(v, RESULTS[0]);
            }
            if self.tail_call(f, index, (code[i].1, f.args(args)), f.constants(code[i])) {
                return &code[..i];
            }
        }
        self.ret();
        self.drop_frame();
        // The last instruction can leave its result in the result register.
        if let Some(&(v, inst)) = code.last()
            && v == results[0]
            && !matches!(inst, Inst::Num(_) | Inst::Host(Host::SetWord, _))
        {
            self.homes.set(v, RESULTS[0]);
        }
        for (&v, to) in results.iter().zip(RESULTS) {
            let from = self.homes.read(v, 0);
            self.queue(to, from);
        }
        let more = results.get(RESULTS.len()..).unwrap_or_default();
        for &v in more {
            self.homes.read(v, 0);
        }
        self.shuffle();
        for (i, &v) in (RESULTS.len()..).zip(more) {
            self.write_item(self.homes.loc(v), Self::memory_at(HEAP, MORE + field(i)), 8);
        }
        code
    }
}

impl Code {
    /// The general register that has a value once `bring` has run.
    pub(crate) const fn source(loc: Loc, scratch: u8) -> u8 {
        match loc {
            Loc::Reg(r) => r,
            _ => scratch,
        }
    }

    /// Load a value into the scratch register given to `source`, if it's needed.
    pub(crate) fn bring(&mut self, loc: Loc, scratch: u8) {
        if !matches!(loc, Loc::Reg(_)) {
            self.copy(Loc::Reg(scratch), loc);
        }
    }

    /// The same for the home of a value.
    pub(crate) fn input(&self, v: Val, scratch: u8) -> u8 {
        Self::source(self.homes.loc(v), scratch)
    }

    pub(crate) fn fetch(&mut self, v: Val, scratch: u8) {
        self.bring(self.homes.loc(v), scratch);
    }

    /// The register that should receive a value.
    pub(crate) fn output(&self, v: Val) -> u8 {
        self.input(v, RESULT)
    }

    pub(crate) fn give(&mut self, v: Val, r: u8) {
        self.copy(self.homes.loc(v), Loc::Reg(r));
    }

    /// A comparison takes a small constant on the right, even if the source
    /// has it on the left, as in `2 < xs.size()`.
    pub(super) fn condition(&self, op: Bin, a: Val, b: Val) -> Option<(u8, Val, Val)> {
        let unsigned = self.unsigned(a, b);
        let (op, a, b) = if !self.homes.double(a) && matches!(self.homes.loc(a), Loc::Num(_)) {
            let swapped = match op {
                Bin::Lt => Bin::Gt,
                Bin::Gt => Bin::Lt,
                Bin::Le => Bin::Ge,
                Bin::Ge => Bin::Le,
                _ => op,
            };
            (swapped, b, a)
        } else {
            (op, a, b)
        };
        Some((Self::word_condition(op, unsigned)?, a, b))
    }

    // Naturals are never negative as words, and an index can use the top bit.
    fn unsigned(&self, a: Val, b: Val) -> bool {
        let (x, y) = (self.homes.ty(a), self.homes.ty(b));
        x == Repr::DOUBLE || (x.wraps() || y.wraps()) && x != Repr::INT && y != Repr::INT
    }

    /// The condition for `a` to be the smaller or larger operand.
    pub(crate) fn better(&self, op: Bin, a: Val, b: Val) -> u8 {
        Self::word_condition(op, self.unsigned(a, b)).unwrap()
    }

    pub(super) const fn word_condition(op: Bin, unsigned: bool) -> Option<u8> {
        Some(match op {
            Bin::Eq => EQUAL,
            Bin::Ne => EQUAL ^ 1,
            Bin::Lt if unsigned => BELOW,
            Bin::Ge if unsigned => BELOW ^ 1,
            Bin::Le if unsigned => BELOW_EQUAL,
            Bin::Gt if unsigned => BELOW_EQUAL ^ 1,
            Bin::Lt => LESS,
            Bin::Ge => LESS ^ 1,
            Bin::Le => LESS_EQUAL,
            Bin::Gt => LESS_EQUAL ^ 1,
            _ => return None,
        })
    }

    pub(super) fn compare(&mut self, a: Val, b: Val) {
        if self.homes.double(a) {
            self.compare_doubles(a, b);
        } else if self.homes.small(a) || self.homes.small(b) {
            self.compare_words(self.homes.loc(a), self.homes.loc(b));
        } else {
            self.compare_exact(a, b);
        }
    }

    pub(super) fn comparison(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let out = self.output(v);
        self.give(v, out);
        // A one-bit number already answers these comparisons, as in n % 2 == 1.
        if matches!(
            (op, self.homes.loc(b)),
            (Bin::Eq, Loc::Num(1)) | (Bin::Ne, Loc::Num(0))
        ) && !self.homes.double(a)
            && self.homes.within(a, 1)
        {
            self.copy(Loc::Reg(out), self.homes.loc(a));
        } else if op == Bin::Order {
            let code = |op| Self::word_condition(op, self.unsigned(a, b)).unwrap();
            self.order(code(Bin::Gt), code(Bin::Ge), out);
            self.compare(a, b);
        } else {
            let (cc, a, b) = self.condition(op, a, b).unwrap();
            self.set(cc, out);
            self.compare(a, b);
        }
    }

    pub(crate) fn leave_fast<const N: usize>(
        &mut self,
        routine: impl Into<Callee>,
        [a, b]: [Loc; 2],
        to: Loc,
        end: usize,
        tests: [usize; N],
    ) {
        let operands = [a, b, Loc::None];
        let takes = std::mem::take(&mut self.takes);
        self.leave_with(routine, operands, to, end, &tests, takes.into());
    }

    /// `more` is the argument of the routine after the operands.
    pub(crate) fn leave_with(
        &mut self,
        routine: impl Into<Callee>,
        operands: [Loc; 3],
        to: Loc,
        end: usize,
        tests: &[usize],
        more: i32,
    ) {
        if tests.iter().all(|&test| test == 0) {
            debug_assert_eq!(more, 0, "nothing gives back an operand");
            return;
        }
        let mut all = [0; 4];
        for (to, &test) in all.iter_mut().zip(tests) {
            *to = narrow(test);
        }
        self.slow.push(Slow {
            kind: 0,
            callee: routine.into(),
            operands,
            to,
            more,
            end: narrow(end),
            tests: all,
            live: self.homes.live,
        });
    }

    fn slow_call(&mut self, path: &Slow) {
        let compares = [Exact::Compare.into(), Host::CompareF64.into()];
        if compares.contains(&path.callee) {
            self.compare_words(Loc::Reg(RESULT), Loc::Num(1));
        }
        let last = if path.operands[2] == Loc::None { 2 } else { 3 };
        let result = path.to.register().map_or(0, |r| 1 << r);
        let changed = self.changes(path.callee) | REGS[..=last].iter().fold(0, |m, r| m | 1 << r);
        let saved = self.kept(path.live) & changed & !result | self.saved(0);
        self.copy(path.to, Loc::Reg(RESULT));
        self.restore(saved);
        if path.kind != 0 {
            self.write_item(
                Loc::Num(path.kind),
                Self::memory_at(RESULT, super::memory::KIND),
                4,
            );
        }
        self.call(path.callee);
        for (to, from) in REGS.into_iter().zip(path.operands) {
            if from != Loc::None {
                self.queue(Loc::Reg(to), from);
            }
        }
        self.queue(Loc::Reg(REGS[last]), Loc::Num(path.more));
        self.shuffle();
        self.save(saved);
    }

    /// The registers that code after the function has to keep. Callers needn't know
    /// about a path that is rarely taken, so it also keeps what the function itself
    /// doesn't change.
    pub(super) const fn kept(&self, live: Mask) -> Mask {
        live | !self.homes.written
    }

    /// Count a reference to a number, if it's large.
    fn count_number(&mut self, before: Insts<'_>, routine: Host, x: Val) {
        if self.homes.small(x) {
            return;
        }
        if routine == Host::Drop && self.gives_back(before, x) {
            return;
        }
        let routine = match routine {
            Host::Hold => Exact::HoldNumber,
            Host::Drop => Exact::DropNumber,
            _ => Exact::PinNumber,
        };
        // A loop above can need the registers more.
        self.homes.keep(x, [SPARE / 2; 2]);
        let end = self.position();
        let test = self.check(x);
        let operands = [self.homes.loc(x), Loc::None, Loc::None];
        self.leave_with(routine, operands, Loc::None, end, &[test], 0);
    }

    /// Let the arithmetic before a release of `x` do it. The small case then has
    /// nothing to do.
    fn gives_back(&mut self, before: Insts<'_>, x: Val) -> bool {
        let free = |c: &&(Val, Inst)| !matches!(c.1, Inst::Effect(Host::Drop, _) | Inst::Num(_));
        let Some(&(v, Inst::Binary(op, a, b))) = before.iter().rev().find(free) else {
            return false;
        };
        if self.homes.loc(v) == Loc::None {
            return false;
        }
        let exact = if op == Bin::To {
            !self.homes.ty(v).number()
        } else {
            self.homes.ty(v).exact()
        };
        let takes = u8::from(x == a) | u8::from(x == b && x != a) << 1;
        // The bits of a number that can be an error need no arithmetic.
        if !exact || takes == 0 || !self.homes.ty(x).exact() {
            return false;
        }
        self.takes |= takes;
        true
    }

    /// Jump away if a number is large, unless its bounds rule that out.
    pub(crate) fn check_large(&mut self, v: Val) -> usize {
        if self.homes.small(v) {
            0
        } else {
            self.check(v)
        }
    }

    /// Test the operands to give back that the arithmetic itself doesn't.
    pub(crate) fn check_taken(&mut self, op: Bin, a: Val, b: Val, result: Val) -> [usize; 2] {
        // Zero hides the size of the other factor.
        let zero = |v: Val| {
            let r = self.homes.range(v);
            r.min <= 0 && r.max >= 0
        };
        let hidden = match op {
            Bin::Mul => [zero(b), zero(a)],
            // A small number less a large one is zero.
            Bin::Sub if self.homes.ty(result) == Repr::NAT => [false, self.homes.small(a)],
            _ => [false; 2],
        };
        let mut tests = [0; 2];
        for (i, v) in [a, b].into_iter().enumerate() {
            if self.takes >> i & 1 != 0 && hidden[i] {
                tests[i] = self.check(v);
            }
        }
        tests
    }

    pub(super) fn slow_paths(&mut self) {
        let mut slow = std::mem::take(&mut self.slow);
        for path in &slow {
            self.jump(None, wide(path.end));
            self.slow_call(path);
            if path.callee == Host::CompareF64.into() {
                // Usually both are the same number.
                self.jump(Some(EQUAL), wide(path.end));
                self.compare_words(Loc::Reg(RESULT), Loc::Reg(super::SCRATCH));
                self.copy(Loc::Reg(super::SCRATCH), path.operands[1]);
                self.copy(Loc::Reg(RESULT), path.operands[0]);
            }
            let start = self.position();
            for test in path.tests {
                if test != 0 {
                    self.patch(wide(test), start);
                }
            }
        }
        slow.clear();
        self.slow = slow;
        for i in 0..self.misses.len() {
            let Miss {
                test,
                end,
                to,
                from,
            } = self.misses[i];
            self.jump(None, end);
            self.queue(to, from);
            self.shuffle();
            self.patch(test, self.position());
        }
        self.misses.clear();
    }
}

pub(crate) fn integer_routine(op: Bin, ty: Repr) -> Exact {
    match op {
        Bin::Add => Exact::Add,
        Bin::Sub if ty == Repr::NAT => Exact::NatSub,
        Bin::Sub => Exact::Sub,
        Bin::Mul if !ty.exact() => Exact::MulIndex,
        Bin::Mul => Exact::Mul,
        Bin::And => Exact::And,
        Bin::Or => Exact::Or,
        Bin::Xor => Exact::Xor,
        Bin::Shl => Exact::Shl,
        Bin::Shr => Exact::Shr,
        Bin::Min => Exact::Min,
        Bin::Max => Exact::Max,
        _ => unreachable!("expected integer arithmetic"),
    }
}
