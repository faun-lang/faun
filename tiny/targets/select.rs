//! Select instructions for one SSA function. Each target encodes them
//! backwards, starting with the uses of a result.
use super::{ARGS, Code, Loc, REGS, RESULTS, argument};
use faun_tiny::Emitter;
use faun_tiny::ssa::{Bin, End, FunId, Inst, Repr, Ssa, Val, literal, narrow, wide};

impl Emitter for Code {
    fn function(&mut self, id: FunId, f: &Ssa) {
        let id = id.index();
        if self.starts.len() <= id {
            self.starts.resize(id + 1, 0);
            self.changed.resize(id + 1, super::WORDS | super::DOUBLES);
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
        self.link()
    }
}

/// Instructions and the values they define.
pub(super) type Insts<'a> = &'a [(Val, Inst)];

fn field(index: usize) -> i32 {
    8 + 8 * i32::try_from(index).unwrap()
}

impl Code {
    pub(super) fn instruction(&mut self, f: &Ssa, code: Insts<'_>, index: usize) {
        let (value, inst) = code[index];
        let home = (value != Val::NONE).then(|| self.homes.loc(value));
        let home = home.unwrap_or(Loc::None);
        self.homes.release(home);
        match inst {
            Inst::Store(list, at, item) => self.store(list, at, item),
            Inst::Call(target, args) => self.direct(value, target, f.args(args)),
            Inst::Host(routine, args) => {
                self.host(routine, value, f.args(args), f.stride(code[index]));
            }
            Inst::Num(_) => (),
            _ if home == Loc::None => (),
            Inst::Binary(op, a, b) => self.arithmetic(op, a, b, value, &code[..index]),
            Inst::Second => self.copy(home, RESULTS[1]),
            Inst::Third => self.copy(home, RESULTS[2]),
            Inst::Global(slot) => self.global(value, slot),
            Inst::Argc => self.global(value, 0),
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

    fn arithmetic(&mut self, op: Bin, a: Val, b: Val, result: Val, before: Insts<'_>) {
        let home = self.homes.loc(result);
        self.homes.read(a, home.register().unwrap_or(0));
        self.homes.read(b, 0);
        match op {
            _ if op.compares() => self.comparison(op, a, b, result),
            Bin::To if !self.homes.double(result) => self.convert(a, result),
            _ if self.homes.double(result) && op != Bin::Xor => self.float(op, a, b, result),
            Bin::Div | Bin::Rem => {
                // A machine that produces both results needs only one divide.
                let other = if op == Bin::Div { Bin::Rem } else { Bin::Div };
                let ready = super::PAIRED_DIVIDE
                    && matches!(before.last(), Some(&(value, Inst::Binary(prev, x, y)))
                        if (prev, x, y) == (other, a, b) && self.homes.loc(value) != Loc::None);
                self.divide(op, a, b, result, ready);
            }
            _ if self.homes.ty(result).exact() => self.exact(op, a, b, result),
            // A product that only adds to an index.
            Bin::Mul if self.homes.ty(a).exact() || self.homes.ty(b).exact() => {
                self.exact(op, a, b, result);
            }
            Bin::Shl | Bin::Shr => self.shift(op, a, b, result),
            _ => self.binary(op, a, b, result),
        }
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
            self.tag_pointer(reg);
        } else {
            return self.number(reg, words[0]);
        }
        self.address(reg, self.data.len());
        self.data.extend(words.len().to_le_bytes());
        for word in words {
            self.data.extend(word.to_le_bytes());
        }
    }

    pub(super) fn stride(&self, list: Val) -> u8 {
        self.homes.ty(list).stride()
    }

    fn read(&mut self, list: Val, index: Val, result: Val) {
        self.homes.read(list, 0);
        self.homes.read(index, 0);
        let (from, size) = self.item(list, index);
        self.load(result, from, size);
        self.locate(list, index);
    }

    fn load_field(&mut self, value: Val, base: Val, offset: i32) {
        self.homes.read(base, 0);
        let from = self.memory_at(base, offset);
        let size = if self.homes.ty(value) == Repr::HALF {
            4
        } else {
            8
        };
        self.load(value, from, size);
        self.fetch(base, RESULTS[0].register().unwrap());
    }

    fn record(&mut self, fields: &[Val], mask: i64, v: Val) {
        for &x in fields {
            self.homes.read(x, 0);
        }
        self.give(v, RESULTS[0].register().unwrap());
        for (i, &x) in fields.iter().enumerate().rev() {
            self.write_field(x, field(i));
        }
        self.allocate(mask, 24 + 8 * i64::try_from(fields.len()).unwrap());
    }

    pub(super) fn pass(&mut self, args: &[Val], native: bool) {
        for (i, &x) in args.iter().enumerate() {
            let to = argument(i, native && self.homes.double(x));
            let from = self.homes.read(x, to.register().unwrap_or(0));
            self.queue(to, from);
        }
        self.shuffle();
    }

    // Return, or replace a call by a jump. Give back the code that comes before.
    pub(super) fn leave<'a>(&mut self, f: &'a Ssa, code: Insts<'a>, results: &[Val]) -> Insts<'a> {
        if let Some((before, call, args)) = tail(f, code, results)
            && self.tail_call(call.1, args, f.stride(call))
        {
            return before;
        }
        self.ret();
        self.drop_frame();
        // The last instruction can leave its result in the result register.
        if let Some(&(v, inst)) = code.last()
            && v == results[0]
            && !matches!(inst, Inst::Num(_))
        {
            self.homes.set(v, RESULTS[0]);
        }
        for (&v, to) in results.iter().zip(RESULTS) {
            let from = self.homes.read(v, 0);
            self.queue(to, from);
        }
        self.shuffle();
        code
    }
}

// Find a call whose results the function returns unchanged.
fn tail<'a>(
    f: &'a Ssa,
    code: Insts<'a>,
    results: &[Val],
) -> Option<(Insts<'a>, (Val, Inst), &'a [Val])> {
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
    let (Inst::Call(_, args) | Inst::Host(_, args)) = inst else {
        return None;
    };
    (v == results[0] && args.len() <= f.arity().max(ARGS))
        .then(|| (&code[..i], (v, inst), f.args(args)))
}
