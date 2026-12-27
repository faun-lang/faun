//! Emit a function whose values have locations. rax and r14 are scratch.
use super::alloc::{Life, Loc, incoming, position};
use super::x86::{LEA, LOAD, R14, R15, RAX, RBP, Rm, STORE};
use super::{ARGS, Code, REGS, host};
use crate::Bin;
use crate::ssa::{End, Inst, NONE, Ssa, Word, id as word, ix};

/// One copy of a function body. A short recursive function without a frame
/// can hold a few copies of itself.
#[derive(Clone, Copy)]
pub(super) struct Body<'a> {
    f: &'a Ssa,
    id: usize,
    depth: usize,
    labels: usize, // label of block 0, then one for each block and the end
    restart: usize,
}

type Move = (Loc, Loc); // destination, source

/// The other operand of an integer instruction.
#[derive(Clone, Copy)]
enum Source {
    Rm(Rm),
    Num(i32),
}

impl Code {
    pub(super) fn body(&mut self, f: &Ssa, id: usize, depth: usize) {
        let labels = self.labels.len();
        let finish = labels + f.blocks.len();
        self.labels.resize(finish + 2, 0);
        let body = Body {
            f,
            id,
            depth,
            labels,
            restart: finish + 1,
        };
        self.frame = self.lives.frame != 0 || ix(f.arity) > ARGS;
        if self.frame {
            self.stack(0x50, RBP);
            self.op(LOAD, RBP, Rm::Reg(4));
            if self.lives.frame != 0 {
                self.group(5, Rm::Reg(4), self.lives.frame);
            }
        }
        for i in 0..ix(f.arity) {
            let from = REGS[..ARGS]
                .get(i)
                .map_or_else(|| Loc::Slot(incoming(i)), |&r| Loc::Reg(r));
            self.moves.push((self.lives.locs[i], from));
        }
        self.shuffle();
        for p in 0..f.arity {
            self.own(p);
        }
        self.labels[body.restart] = self.out.len();
        for i in 0..f.blocks.len() {
            if self.alias[i] == word(i) {
                self.labels[labels + i] = self.out.len();
                self.block(body, i);
            }
        }
        self.labels[finish] = self.out.len();
    }

    /// The next block with code. Control falls through to it.
    fn next(&self, block: usize) -> u32 {
        let after = self.alias[block + 1..]
            .iter()
            .zip(word(block + 1)..)
            .find(|(a, i)| *a == i);
        after.map_or(NONE, |(_, i)| i)
    }

    fn jump(&mut self, body: Body<'_>, from: usize, to: u32) {
        let to = self.alias[ix(to)];
        if self.next(from) != to {
            self.link(&[0xe9], body.labels + ix(to));
        }
    }

    pub(super) fn link(&mut self, opcode: &[u8], label: usize) {
        self.out.extend(opcode);
        self.links.push((self.out.len(), label));
        self.out.extend([0; 4]);
    }

    // `cc` is the condition for `yes`.
    fn choose(&mut self, body: Body<'_>, from: usize, cc: u8, yes: u32, no: u32) {
        let (yes, no) = (self.alias[ix(yes)], self.alias[ix(no)]);
        let next = self.next(from);
        if yes == no {
            return self.jump(body, from, yes);
        }
        let (cc, to, other) = if no == next {
            (cc, yes, no)
        } else {
            (cc ^ 1, no, yes)
        };
        self.link(&[0x0f, 0x80 | cc], body.labels + ix(to));
        if other != next {
            self.link(&[0xe9], body.labels + ix(other));
        }
    }

    fn loc(&self, v: u32) -> Loc {
        self.lives.locs[ix(v)]
    }

    fn life(&self, v: u32) -> Life {
        self.lives.values[ix(v)]
    }

    fn block(&mut self, body: Body<'_>, index: usize) {
        let f = body.f;
        let code = f.code(index);
        let start = f.range(index).start;
        for p in f.blocks[index].params() {
            self.own(p);
        }
        for (i, &(v, inst)) in code.iter().enumerate() {
            // A comparison without a location belongs to the branch.
            if inst.pure() && matches!(self.loc(v), Loc::Const(_) | Loc::None) {
                continue;
            }
            if let Inst::Call(target, run) = inst {
                let position = position(start + i, index);
                if self.call(body, index, i, position, ix(target), f.operands(run)) {
                    return;
                }
            } else {
                self.instruction(f, code, i, v, inst);
            }
            if v != NONE {
                self.own(v);
            }
        }
        self.end(body, index);
    }

    // A later call saves the registers whose owners outlive it.
    fn own(&mut self, v: u32) {
        let end = self.life(v).end;
        match self.loc(v) {
            Loc::Reg(r) => self.busy[usize::from(r)] = end,
            Loc::Xmm(r) => self.busy[16 + usize::from(r)] = end,
            _ => {}
        }
    }

    // A tail call ends the block.
    fn call(
        &mut self,
        body: Body<'_>,
        index: usize,
        i: usize,
        position: u32,
        target: usize,
        args: &[u32],
    ) -> bool {
        let f = body.f;
        let code = f.code(index);
        let v = code[i].0;
        let end = f.blocks[index].end;
        let result = self.returns[index] && end.operand() == v && {
            match end {
                End::ReturnPair(_, b) | End::Pair(_, _, b) => {
                    b == v + 1 && i + 2 == code.len() && matches!(code[i + 1].1, Inst::Second)
                }
                _ => code[i + 1..].iter().all(|c| matches!(c.1, Inst::Num(_))),
            }
        };
        if result && args.len() <= ix(f.arity).max(ARGS) && (body.depth == 0 || target == body.id) {
            self.tail(body, target, args);
            return true;
        }
        let mut clobbers = host::clobbers(target);
        for (&arg, &r) in args.iter().zip(&REGS[..ARGS]) {
            if self.loc(arg) != Loc::Reg(r) {
                clobbers |= 1 << r;
            }
        }
        let mut saved = [0; REGS.len()];
        let mut count = 0;
        for r in REGS {
            if self.busy[usize::from(r)] > position && clobbers >> r & 1 != 0 {
                saved[count] = r;
                count += 1;
                self.stack(0x50, r);
            }
        }
        for &arg in args.iter().skip(ARGS).rev() {
            self.push_value(arg);
        }
        for (&arg, &r) in args.iter().zip(&REGS[..ARGS]) {
            self.moves.push((Loc::Reg(r), self.loc(arg)));
        }
        self.shuffle();
        if target == body.id && !self.frame && body.depth < self.copies {
            let busy = self.busy;
            self.busy = [0; 32];
            self.body(f, body.id, body.depth + 1);
            self.busy = busy;
        } else {
            self.external(0xe8, target);
        }
        if args.len() > ARGS {
            self.group(0, Rm::Reg(4), 8 * number(args.len() - ARGS));
        }
        for &r in saved[..count].iter().rev() {
            self.stack(0x58, r);
        }
        self.give(v, RAX);
        false
    }

    fn tail(&mut self, body: Body<'_>, target: usize, args: &[u32]) {
        let own = target == body.id;
        for (i, &arg) in args.iter().enumerate() {
            let to = if own {
                self.lives.locs[i]
            } else {
                REGS[..ARGS]
                    .get(i)
                    .map_or_else(|| Loc::Slot(incoming(i)), |&r| Loc::Reg(r))
            };
            self.moves.push((to, self.loc(arg)));
        }
        self.shuffle();
        if own {
            self.link(&[0xe9], body.restart);
        } else {
            if self.frame {
                self.out.push(0xc9); // leave
            }
            self.external(0xe9, target);
        }
    }

    fn push_value(&mut self, v: u32) {
        match self.loc(v) {
            Loc::Reg(r) => self.stack(0x50, r),
            loc @ Loc::Slot(_) => self.push_mem(loc.rm()),
            loc => {
                self.transfer(Loc::Reg(RAX), loc);
                self.stack(0x50, RAX);
            }
        }
    }

    /// Store a result that an instruction left in register `r`.
    pub(super) fn give(&mut self, v: u32, r: u8) {
        self.transfer(self.loc(v), Loc::Reg(r));
    }

    /// Copy one value. This can use rax and changes the flags.
    pub(super) fn transfer(&mut self, to: Loc, from: Loc) {
        if to == from {
            return;
        }
        match (to, from) {
            (Loc::None, _) => {}
            (Loc::Reg(r), Loc::Const(n)) => self.number(r, n.get()),
            (Loc::Xmm(x), Loc::Const(n)) if n.get() == 0 => self.sse_zero(x),
            (Loc::Xmm(x), Loc::Const(n)) => {
                self.constant(0xf2, 0x10, x, n);
            }
            (Loc::Slot(_), Loc::Const(n)) if i32::try_from(n.get()).is_ok() => {
                self.store_const(to.rm(), i32::try_from(n.get()).unwrap());
            }
            (Loc::Reg(r), Loc::Reg(_) | Loc::Slot(_)) => self.op(LOAD, r, from.rm()),
            (Loc::Slot(_), Loc::Reg(r)) => self.op(STORE, r, to.rm()),
            (Loc::Reg(_), Loc::Xmm(x)) => self.movq(0x7e, x, to.rm()),
            (Loc::Xmm(x), Loc::Reg(_)) => self.movq(0x6e, x, from.rm()),
            (Loc::Xmm(x), Loc::Xmm(y)) => self.sse_copy(x, y),
            (Loc::Xmm(x), Loc::Slot(_)) => self.sse(0xf2, 0x10, x, from.rm()),
            (Loc::Slot(_), Loc::Xmm(x)) => self.sse(0xf2, 0x11, x, to.rm()),
            (Loc::Slot(_), _) => {
                self.transfer(Loc::Reg(RAX), from);
                self.transfer(to, Loc::Reg(RAX));
            }
            _ => unreachable!("a value cannot move from or to a constant"),
        }
    }

    // An operation on an XMM register and a constant in the image.
    fn constant(&mut self, prefix: u8, op: u8, x: u8, n: Word) {
        self.literal_address(&[prefix, 0x40 | x >> 3 << 2, 0x0f, op], x);
        self.data.push((self.out.len() - 4, word(self.words.len())));
        self.words.push(n.get());
    }

    /// Carry out the queued moves as if they all happened at once.
    pub(super) fn shuffle(&mut self) {
        let mut moves = std::mem::take(&mut self.moves);
        moves.retain(|&(to, from)| to != from && to != Loc::None);
        while !moves.is_empty() {
            if let Some(i) = ready(&moves) {
                let (to, from) = moves.swap_remove(i);
                self.transfer(to, from);
            } else {
                self.unlock(&mut moves);
            }
        }
        self.moves = moves;
    }

    // Every pending destination is still needed, so the moves form cycles.
    fn unlock(&mut self, moves: &mut [Move]) {
        let held = moves[0].1;
        self.transfer(Loc::Reg(R14), held);
        for m in moves {
            if m.1 == held {
                m.1 = Loc::Reg(R14);
            }
        }
    }

    // A general register holding the value.
    fn input(&mut self, v: u32, scratch: u8) -> u8 {
        match self.loc(v) {
            Loc::Reg(r) => r,
            loc => {
                self.transfer(Loc::Reg(scratch), loc);
                scratch
            }
        }
    }

    fn source(&mut self, v: u32, scratch: u8) -> Source {
        match self.loc(v) {
            loc @ (Loc::Reg(_) | Loc::Slot(_)) => Source::Rm(loc.rm()),
            Loc::Const(n) if i32::try_from(n.get()).is_ok() => {
                Source::Num(i32::try_from(n.get()).unwrap())
            }
            _ => Source::Rm(Rm::Reg(self.input(v, scratch))),
        }
    }

    /// The register that should receive the value.
    fn output(&self, v: u32) -> u8 {
        match self.loc(v) {
            Loc::Reg(r) => r,
            _ => RAX,
        }
    }

    fn instruction(&mut self, f: &Ssa, code: &[(u32, Inst)], i: usize, v: u32, inst: Inst) {
        match inst {
            Inst::Retain(x) => self.reference(1, x),
            Inst::Release(x) => self.reference(2, x),
            Inst::Recycle(x) => self.reference(3, x),
            Inst::Alloc(run, mask) => self.cell(v, f.operands(run), mask),
            Inst::Store(list, index, item) => self.store(list, index, item),
            Inst::Literal(run) => {
                let r = self.output(v);
                self.literal_address(&[0x48 | r >> 3 << 2, LEA], r);
                self.data.push((self.out.len() - 4, word(self.words.len())));
                self.words.push(run.len().into());
                self.words.extend(f.words(run));
                self.give(v, r);
            }
            Inst::Field(base, field) => {
                let base = self.input(base, RAX);
                self.load(v, Rm::Mem(base, 8 + 8 * number(ix(field))));
            }
            Inst::Length(list) => {
                let base = self.input(list, RAX);
                self.load(v, Rm::Mem(base, 0));
            }
            Inst::Read(list, index) => {
                let address = self.element(list, index);
                self.load(v, address);
            }
            Inst::Argc => self.load(v, Rm::Mem(R15, 0)),
            Inst::Second => self.give(v, R14),
            Inst::Binary(op, a, b) if op.floating() => self.float(op, a, b, v),
            Inst::Binary(op @ (Bin::Div | Bin::Rem | Bin::UDiv | Bin::URem), a, b) => {
                let prior = code[..i]
                    .iter()
                    .rfind(|c| !matches!(c.1, Inst::Num(_)))
                    .copied();
                self.divide(op, a, b, v, prior);
            }
            Inst::Binary(op, a, b) => self.binary(op, a, b, v),
            Inst::Num(_) | Inst::Call(..) => unreachable!("handled by the block"),
        }
    }

    fn reference(&mut self, op: usize, v: u32) {
        self.transfer(Loc::Reg(RAX), self.loc(v));
        self.helper(op);
    }

    // The helper returns a cell in rax and leaves the header to the caller.
    fn cell(&mut self, v: u32, fields: &[u32], mask: u8) {
        self.helper(0);
        self.store_const(Rm::Mem(RAX, 0), 1);
        self.out.extend([0xc6, 0x40, 4, mask]);
        for (i, &x) in fields.iter().enumerate() {
            let to = Rm::Mem(RAX, 8 + 8 * number(i));
            match self.source(x, R14) {
                Source::Num(n) => self.store_const(to, n),
                Source::Rm(Rm::Reg(r)) => self.op(STORE, r, to),
                Source::Rm(from) => {
                    self.op(LOAD, R14, from);
                    self.op(STORE, R14, to);
                }
            }
        }
        self.give(v, RAX);
    }

    fn load(&mut self, v: u32, from: Rm) {
        if let Loc::Xmm(x) = self.loc(v) {
            return self.sse(0xf2, 0x10, x, from);
        }
        let r = self.output(v);
        self.op(LOAD, r, from);
        self.give(v, r);
    }

    // An item's address. Items follow the length word.
    fn element(&mut self, list: u32, index: u32) -> Rm {
        let list = self.input(list, RAX);
        if let Loc::Const(n) = self.loc(index)
            && let Ok(n) = i32::try_from(n.get())
            && let Some(offset) = n.checked_mul(8).and_then(|n| n.checked_add(8))
        {
            return Rm::Mem(list, offset);
        }
        Rm::Index(list, self.input(index, R14), 3, 8)
    }

    fn store(&mut self, list: u32, index: u32, item: u32) {
        let mut to = self.element(list, index);
        match self.loc(item) {
            Loc::Reg(r) => return self.op(STORE, r, to),
            Loc::Xmm(x) => return self.sse(0xf2, 0x11, x, to),
            Loc::Const(n) if i32::try_from(n.get()).is_ok() => {
                return self.store_const(to, i32::try_from(n.get()).unwrap());
            }
            _ => {}
        }
        if let Rm::Index(..) = to {
            self.op(LEA, R14, to);
            to = Rm::Mem(R14, 0);
        } else if let Rm::Mem(RAX, _) = to {
            let r = self.input(item, R14);
            return self.op(STORE, r, to);
        }
        let r = self.input(item, RAX);
        self.op(STORE, r, to);
    }

    /// Compare two integers and return the x86 condition for `op`.
    fn compare(&mut self, op: Bin, a: u32, b: u32) -> u8 {
        let (mut op, mut a, mut b) = (op, a, b);
        if matches!(self.loc(a), Loc::Const(_)) && !matches!(self.loc(b), Loc::Const(_)) {
            (a, b) = (b, a);
            op = op.mirror();
        }
        let right = self.source(b, R14);
        match (self.loc(a), right) {
            (Loc::Reg(r), Source::Num(0)) => self.op(0x85, r, Rm::Reg(r)),
            (loc @ (Loc::Reg(_) | Loc::Slot(_)), Source::Num(n)) => self.group(7, loc.rm(), n),
            (_, Source::Num(n)) => {
                let r = self.input(a, RAX);
                self.group(7, Rm::Reg(r), n);
            }
            (_, Source::Rm(rm)) => {
                let r = self.input(a, RAX);
                self.op(0x3b, r, rm);
            }
        }
        op.condition()
    }

    fn set(&mut self, v: u32, cc: u8) {
        self.out.extend([0x0f, 0x90 | cc, 0xc0]); // setcc al
        let r = self.output(v);
        if r >= 8 {
            self.out.push(0x44);
        }
        self.out.extend([0x0f, 0xb6, 0xc0 | (r & 7) << 3]); // movzx
        self.give(v, r);
    }

    pub(super) fn binary(&mut self, op: Bin, a: u32, b: u32, v: u32) {
        if op.compares() {
            let cc = self.compare(op, a, b);
            return self.set(v, cc);
        }
        if matches!(op, Bin::Shl | Bin::Shr) {
            return self.shift_by(op, a, b, v);
        }
        let commutes = op != Bin::Sub;
        let (mut a, mut b) = (a, b);
        let out = self.output(v);
        let home = Loc::Reg(out);
        if commutes && (matches!(self.loc(a), Loc::Const(_)) || self.loc(b) == home) {
            (a, b) = (b, a);
        }
        let right = self.source(b, R14);
        if let Loc::Reg(left) = self.loc(a)
            && self.three(op, out, left, right)
        {
            return self.give(v, out);
        }
        let r = if self.loc(b) == home && self.loc(a) != home {
            RAX
        } else {
            out
        };
        self.transfer(Loc::Reg(r), self.loc(a));
        let (opcode, extension) = match op {
            Bin::Add => (0x03, 0),
            Bin::Or => (0x0b, 1),
            Bin::And => (0x23, 4),
            Bin::Sub => (0x2b, 5),
            Bin::Xor => (0x33, 6),
            _ => (0, 0),
        };
        match right {
            Source::Rm(rm) if op == Bin::Mul => self.imul(r, rm),
            Source::Num(n) if op == Bin::Mul => self.imul_const(r, Rm::Reg(r), n),
            Source::Rm(rm) => self.op(opcode, r, rm),
            Source::Num(n) => self.group(extension, Rm::Reg(r), n),
        }
        self.give(v, r);
    }

    // Some operations can write a third register.
    fn three(&mut self, op: Bin, out: u8, a: u8, b: Source) -> bool {
        match (op, b) {
            (Bin::Add, Source::Num(n)) if out != a => self.op(LEA, out, Rm::Mem(a, n)),
            (Bin::Sub, Source::Num(n)) if out != a && n != i32::MIN => {
                self.op(LEA, out, Rm::Mem(a, -n));
            }
            (Bin::Add, Source::Rm(Rm::Reg(b))) if out != a && out != b => {
                self.op(LEA, out, Rm::Index(a, b, 0, 0));
            }
            (Bin::Mul, Source::Num(n @ (3 | 5 | 9))) => {
                let scale = (n - 1).trailing_zeros().to_le_bytes()[0];
                self.op(LEA, out, Rm::Index(a, a, scale, 0));
            }
            (Bin::Mul, Source::Num(n)) if n > 0 && n & (n - 1) == 0 => {
                self.copy(out, a);
                self.shift(4, out, n.trailing_zeros().to_le_bytes()[0]);
            }
            (Bin::Mul, Source::Num(n)) => self.imul_const(out, Rm::Reg(a), n),
            _ => return false,
        }
        true
    }

    // x86 shifts use the low six bits. Larger amounts give zero.
    fn shift_by(&mut self, op: Bin, a: u32, b: u32, v: u32) {
        let extension = if op == Bin::Shl { 4 } else { 5 };
        if let Loc::Const(n) = self.loc(b) {
            let out = self.output(v);
            match u8::try_from(n.get()) {
                Ok(n) if n < 64 => {
                    self.transfer(Loc::Reg(out), self.loc(a));
                    self.shift(extension, out, n);
                }
                _ => self.number(out, 0),
            }
            return self.give(v, out);
        }
        self.transfer(Loc::Reg(R14), self.loc(b));
        self.transfer(Loc::Reg(RAX), self.loc(a));
        self.out.extend([
            0x51,
            0x4c,
            0x89,
            0xf1,
            0x48,
            0xd3,
            0xc0 | extension << 3,
            0x48,
            0x83,
            0xf9,
            64,
            0x72,
            2,
            0x31,
            0xc0,
            0x59,
        ]);
        self.give(v, RAX);
    }

    fn divide(&mut self, op: Bin, a: u32, b: u32, v: u32, prior: Option<(u32, Inst)>) {
        let quotient = matches!(op, Bin::Div | Bin::UDiv);
        let signed = matches!(op, Bin::Div | Bin::Rem);
        if let Loc::Const(n) = self.loc(b)
            && let Ok(n) = i32::try_from(n.get())
            && n > 0
            && n & (n - 1) == 0
        {
            // Rounding down and a remainder of at least zero match both signs.
            let out = self.output(v);
            self.transfer(Loc::Reg(out), self.loc(a));
            if quotient {
                let bits = n.trailing_zeros().to_le_bytes()[0];
                self.shift(if signed { 7 } else { 5 }, out, bits);
            } else {
                self.group(4, Rm::Reg(out), n - 1);
            }
            return self.give(v, out);
        }
        // One division leaves both results in the scratch registers.
        let other = match op {
            Bin::Div => Bin::Rem,
            Bin::Rem => Bin::Div,
            Bin::UDiv => Bin::URem,
            _ => Bin::UDiv,
        };
        let shared = prior.is_some_and(|(u, inst)| {
            matches!(inst, Inst::Binary(p, x, y)
                if (p, x) == (other, a) && self.loc(y) == self.loc(b))
                && self.life(u).uses != 0
        });
        if !shared {
            self.transfer(Loc::Reg(RAX), self.loc(a));
            self.transfer(Loc::Reg(R14), self.loc(b));
            self.external(
                0xe8,
                if signed {
                    host::SIGNED_DIV
                } else {
                    host::UNSIGNED_DIV
                },
            );
        }
        self.give(v, if quotient { RAX } else { R14 });
    }

    // An XMM register holding the value.
    fn double(&mut self, v: u32, scratch: u8) -> u8 {
        match self.loc(v) {
            Loc::Xmm(x) => x,
            loc => {
                self.transfer(Loc::Xmm(scratch), loc);
                scratch
            }
        }
    }

    // Apply an operation to an XMM register and a value in any location.
    fn apply(&mut self, prefix: u8, op: u8, x: u8, v: u32) {
        match self.loc(v) {
            Loc::Const(n) => self.constant(prefix, op, x, n),
            loc @ Loc::Slot(_) => self.sse(prefix, op, x, loc.rm()),
            _ => {
                let y = self.double(v, 1);
                self.sse(prefix, op, x, Rm::Reg(y));
            }
        }
    }

    fn float(&mut self, op: Bin, a: u32, b: u32, v: u32) {
        let home = self.loc(v);
        let out = if let Loc::Xmm(x) = home { x } else { 0 };
        let opcode = match op {
            Bin::FAdd => 0x58,
            Bin::FMul => 0x59,
            Bin::FSub => 0x5c,
            Bin::FDiv => 0x5e,
            Bin::Sqrt => {
                self.apply(0xf2, 0x51, out, a);
                return self.transfer(home, Loc::Xmm(out));
            }
            Bin::Float => {
                let rm = match self.loc(a) {
                    loc @ Loc::Slot(_) => loc.rm(),
                    _ => Rm::Reg(self.input(a, RAX)),
                };
                self.sse_zero(out);
                self.cvt(out, rm);
                return self.transfer(home, Loc::Xmm(out));
            }
            Bin::FCompare(code) => {
                let (a, b, code) = if code > 4 {
                    (b, a, code - 4)
                } else {
                    (a, b, code)
                };
                self.transfer(Loc::Xmm(0), self.loc(a));
                self.apply(0xf2, 0xc2, 0, b);
                return self.mask(code, v);
            }
            _ => unreachable!("integer operation"),
        };
        let (mut a, mut b) = (a, b);
        if matches!(op, Bin::FAdd | Bin::FMul) && self.loc(b) == home {
            (a, b) = (b, a);
        }
        let x = if self.loc(b) == home && self.loc(a) != home {
            0
        } else {
            out
        };
        self.transfer(Loc::Xmm(x), self.loc(a));
        self.apply(0xf2, opcode, x, b);
        self.transfer(home, Loc::Xmm(x));
    }

    // `cmpsd` ends with its predicate and sets every bit of xmm0 or none.
    fn mask(&mut self, code: u8, v: u32) {
        self.out.push(code);
        self.movq(0x7e, 0, Rm::Reg(RAX));
        self.group(4, Rm::Reg(RAX), 1);
        self.give(v, RAX);
    }

    fn test(&mut self, f: &Ssa, block: usize) -> u8 {
        let v = f.blocks[block].end.operand();
        if self.loc(v) == Loc::None {
            let at = self.last[block] - f.range(block).start;
            return match f.code(block)[at].1 {
                Inst::Binary(Bin::FCompare(code), a, b) => {
                    let (x, y) = if code > 4 { (a, b) } else { (b, a) };
                    let left = self.double(x, 0);
                    self.apply(0x66, 0x2e, left, y); // ucomisd
                    if code & 1 != 0 { 7 } else { 3 } // above, or at least
                }
                Inst::Binary(op, a, b) => self.compare(op, a, b),
                _ => unreachable!("the branch computes a comparison"),
            };
        }
        let r = self.input(v, RAX);
        self.op(0x85, r, Rm::Reg(r));
        5
    }

    fn end(&mut self, body: Body<'_>, index: usize) {
        let f = body.f;
        let end = f.blocks[index].end;
        if self.returns[index] {
            if let End::ReturnPair(_, b) | End::Pair(_, _, b) = end {
                self.moves.push((Loc::Reg(R14), self.loc(b)));
                // The first result cannot need r14, and rax never holds `b`.
                self.shuffle();
            }
            self.transfer(Loc::Reg(RAX), self.loc(end.operand()));
            if body.depth > 0 {
                if self.next(index) != NONE {
                    self.link(&[0xe9], body.restart - 1);
                }
            } else {
                if self.frame {
                    self.out.push(0xc9); // leave
                }
                self.out.push(0xc3);
            }
            return;
        }
        match end {
            End::Branch(_, yes, no) => {
                let cc = self.test(f, index);
                self.choose(body, index, cc, yes, no);
            }
            End::Jump(to, _) | End::Pair(to, ..) | End::Triple(to, ..) => {
                self.edge(f, index);
                self.shuffle();
                if ix(to) <= index {
                    // Test the loop's condition at its end as well.
                    let End::Branch(_, yes, no) = f.blocks[ix(to)].end else {
                        unreachable!("a loop header ends with a branch")
                    };
                    let cc = self.test(f, ix(to));
                    self.choose(body, index, cc, yes, no);
                } else {
                    self.jump(body, index, to);
                }
            }
            End::Return(_) | End::ReturnPair(..) => unreachable!("handled above"),
        }
    }

    // Queue the moves into the parameters of the next block.
    fn edge(&mut self, f: &Ssa, index: usize) {
        let (to, values) = match f.blocks[index].end {
            End::Jump(to, a) => (to, [a, NONE, NONE]),
            End::Pair(to, a, b) => (to, [a, b, NONE]),
            End::Triple(to, a, b, c) => (to, [a, b, c]),
            _ => return,
        };
        for (p, v) in f.blocks[ix(to)].params().zip(values) {
            self.moves.push((self.loc(p), self.loc(v)));
        }
    }

    /// Find blocks without code that pass on what they were given. A jump to
    /// one goes to its target.
    pub(super) fn thread(&mut self, f: &Ssa) {
        self.alias.clear();
        self.alias.extend((0..).take(f.blocks.len()));
        for i in (1..f.blocks.len()).rev() {
            // Each arm that ends here returns by itself.
            if self.returns[i] && f.passes_on(i) {
                self.alias[i] = NONE;
                continue;
            }
            let (End::Jump(to, _) | End::Pair(to, ..) | End::Triple(to, ..)) = f.blocks[i].end
            else {
                continue;
            };
            if self.returns[i] || ix(to) <= i || self.last[i] != usize::MAX {
                continue;
            }
            self.edge(f, i);
            if self
                .moves
                .drain(..)
                .all(|(to, from)| to == from || to == Loc::None)
            {
                self.alias[i] = self.alias[ix(to)];
            }
        }
    }
}

fn number(n: usize) -> i32 {
    i32::try_from(n).unwrap()
}

// A move whose destination no other move still reads.
fn ready(moves: &[Move]) -> Option<usize> {
    moves
        .iter()
        .position(|&(to, _)| moves.iter().all(|&(_, from)| from != to))
}

impl Bin {
    pub(super) const fn floating(self) -> bool {
        matches!(
            self,
            Self::FCompare(_)
                | Self::FAdd
                | Self::FSub
                | Self::FMul
                | Self::FDiv
                | Self::Float
                | Self::Sqrt
        )
    }

    pub(super) const fn compares(self) -> bool {
        self.condition() != u8::MAX
    }

    const fn condition(self) -> u8 {
        match self {
            Self::Ult => 2,
            Self::Uge => 3,
            Self::Eq => 4,
            Self::Ne => 5,
            Self::Ule => 6,
            Self::Ugt => 7,
            Self::Lt => 12,
            Self::Ge => 13,
            Self::Le => 14,
            Self::Gt => 15,
            _ => u8::MAX,
        }
    }

    // The same comparison with its operands exchanged.
    const fn mirror(self) -> Self {
        match self {
            Self::Ult => Self::Ugt,
            Self::Ugt => Self::Ult,
            Self::Ule => Self::Uge,
            Self::Uge => Self::Ule,
            Self::Lt => Self::Gt,
            Self::Gt => Self::Lt,
            Self::Le => Self::Ge,
            Self::Ge => Self::Le,
            other => other,
        }
    }
}
