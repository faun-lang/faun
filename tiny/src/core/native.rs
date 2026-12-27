//! Private calling convention: first five arguments in registers, results in rax and r14, argc at [r15].
//! Each value gets its own register or frame slot. The caller saves live registers.

mod arith;
mod carry;
mod homes;
mod x86;

use crate::elf::{BASE, HEADERS, headers};
use crate::{Bin, End, Inst, Ssa, wide};
use homes::{Homes, Loc, argument};
use x86::{LEA, LOAD, R14, R15, RAX, Rm, STORE};

const REGS: [u8; 11] = [7, 6, 2, 1, 3, 8, 9, 10, 11, 12, 13];
const ARGS: usize = 5;

// Call targets reserved for the entries in host.s, in table order.
pub(crate) const ARG_NAT: usize = usize::MAX - 32;
pub(crate) const PRINT_NAT: usize = ARG_NAT + 1;
pub(crate) const PRINT_INT: usize = ARG_NAT + 2;
pub(crate) const PRINT_TEXT: usize = ARG_NAT + 3;
pub(crate) const REPEAT: usize = ARG_NAT + 4;
pub(crate) const SET: usize = ARG_NAT + 5;
pub(crate) const GET: usize = ARG_NAT + 6;
pub(crate) const COUNT: usize = ARG_NAT + 7;

const FILL: usize = ARG_NAT + 8;
pub(crate) const WRITE_BYTES: usize = ARG_NAT + 16;
pub(crate) const PRINT_FIXED: usize = ARG_NAT + 9;

#[derive(Default)]
pub(crate) struct Code {
    out: Vec<u8>,
    starts: Vec<usize>,
    calls: Vec<(usize, usize)>,
    heap: Vec<(usize, usize)>,
    labels: Vec<usize>,
    links: Vec<(usize, usize)>,
    returns: Vec<bool>,
    homes: Homes,
    moves: Vec<(Loc, Loc)>,
    data: Vec<(usize, Vec<i64>)>,
    doubles: Vec<(usize, i64)>,
    frame: bool,
}

fn patch(out: &mut [u8], at: usize, target: usize) {
    let delta = target.wrapping_sub(at + 4);
    out[at..at + 4].copy_from_slice(&delta.to_le_bytes()[..4]);
}

fn offset(table: &[u8], index: usize) -> usize {
    let start = 4 * index;
    usize::try_from(u32::from_le_bytes(
        table[start..start + 4].try_into().unwrap(),
    ))
    .unwrap()
}

fn field(index: usize) -> i32 {
    8 + 8 * i32::try_from(index).unwrap()
}

impl Code {
    pub(crate) fn new(entry: usize) -> Self {
        let mut code = Self {
            out: vec![0; HEADERS],
            ..Self::default()
        };
        code.out.extend([0x49, 0x89, 0xe7]); // mov r15,rsp
        for _ in 0..6 {
            code.out.extend([0x6a, 0]); // heap state below argc
        }
        code.external(0xe8, entry);
        // A nonzero live node count at exit is a compiler bug.
        code.out
            .extend([0x49, 0x83, 0x7f, 0xe0, 0, 0x74, 2, 0x0f, 0x0b]);
        code.out.extend([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
        code
    }

    // Resolve local branches now. Calls can refer to functions whose
    // signatures are known but whose bodies are still being checked.
    pub(crate) fn push(&mut self, id: usize, f: &Ssa) {
        if self.starts.len() <= id {
            self.starts.resize(id + 1, 0);
        }
        self.starts[id] = self.out.len();
        if matches!(f.arity, 1 | 3) && self.carry(id, f).is_some() {
            return;
        }
        let limit = self.analyze(id, f);
        self.function(id, f, 0, limit);
        for (at, target) in self.links.drain(..) {
            patch(&mut self.out, at, self.labels[target]);
        }
        self.labels.clear();
    }

    pub(crate) const fn count(&self) -> usize {
        self.starts.len()
    }

    pub(crate) fn finish(mut self) -> Vec<u8> {
        let mut host = None;
        for (at, target) in self.calls {
            let address = if target < ARG_NAT {
                self.starts[target]
            } else {
                let helpers = include_bytes!(concat!(env!("OUT_DIR"), "/host.bin"));
                let base = host.get_or_insert_with(|| {
                    let start = self.out.len();
                    self.out.extend(helpers);
                    start
                });
                *base + offset(helpers, target - ARG_NAT)
            };
            patch(&mut self.out, at, address);
        }
        if !self.heap.is_empty() {
            let helpers = include_bytes!(concat!(env!("OUT_DIR"), "/heap.bin"));
            let base = self.out.len();
            for (at, op) in self.heap {
                patch(&mut self.out, at, base + offset(helpers, op) - 16);
            }
            self.out.extend_from_slice(&helpers[16..]);
        }
        // Keep literal lists in the read-only image. Each LEA points to the
        // length word, so passing a list takes one register.
        for (at, items) in self.data {
            let offset = self.out.len() - at - 4;
            self.out[at..at + 4].copy_from_slice(&offset.to_le_bytes()[..4]);
            self.out.extend(items.len().to_le_bytes());
            for item in items {
                self.out.extend(item.to_le_bytes());
            }
        }
        self.out.resize(self.out.len().next_multiple_of(8), 0);
        for (at, n) in self.doubles {
            let end = self.out.len();
            patch(&mut self.out, at, end);
            self.out.extend(n.to_le_bytes());
        }
        headers(&mut self.out, BASE + HEADERS);
        self.out
    }

    fn helper(&mut self, op: usize) {
        self.heap.push((self.out.len() + 1, op));
        self.out.extend([0xe8, 0, 0, 0, 0]);
    }

    fn alloc(&mut self, fields: &[usize], mask: u8, v: usize) {
        self.helper(0);
        self.op(0xc7, 0, Rm::Mem(RAX, 0)); // one reference
        self.out.extend([1, 0, 0, 0, 0xc6, 0x40, 4, mask]);
        for (i, &x) in fields.iter().enumerate() {
            let r = self.input(x, R14);
            self.op(STORE, r, Rm::Mem(RAX, field(i)));
        }
        self.give(v, RAX);
    }

    fn external(&mut self, opcode: u8, target: usize) {
        // Callees have usually been emitted already. Keep only forward references.
        let at = self.out.len() + 1;
        let target = match self.starts.get(target) {
            Some(&start) if start != 0 => start,
            _ => {
                self.calls.push((at, target));
                0
            }
        };
        let [a, b, c, d, ..] = target.wrapping_sub(at + 4).to_le_bytes();
        self.out.extend([opcode, a, b, c, d]);
    }

    fn link(&mut self, opcode: u8, target: usize) {
        self.links.push((self.out.len() + 1, target));
        self.out.extend([opcode, 0, 0, 0, 0]);
    }

    // Read memory into a value's home.
    fn load(&mut self, v: usize, from: Rm) {
        if let Loc::Xmm(x) = self.homes.loc(v) {
            return self.sse(0xf2, 0x10, x, from);
        }
        let r = self.output(v);
        self.op(LOAD, r, from);
        self.give(v, r);
    }

    // The address of an item. Items follow the length word.
    fn item(&mut self, list: usize, index: usize) -> Rm {
        let list = self.input(list, RAX);
        if let Loc::Num(n @ 0..1024) = self.homes.loc(index) {
            return Rm::Mem(list, field(n as usize));
        }
        Rm::Index(list, self.input(index, R14), 3, 8)
    }

    fn store(&mut self, list: usize, index: usize, item: usize) {
        let mut to = self.item(list, index);
        let r = match self.homes.loc(item) {
            Loc::Xmm(x) => return self.sse(0xf2, 0x11, x, to),
            Loc::Reg(r) => r,
            _ => {
                self.op(LEA, R14, to);
                to = Rm::Mem(R14, 0);
                self.input(item, RAX)
            }
        };
        self.op(STORE, r, to);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Instruction selection and lookahead share one pass over the block."
    )]
    // Expand small recursive functions up to four levels before making a call.
    fn function(&mut self, id: usize, f: &Ssa, depth: usize, limit: usize) {
        self.frame = f.arity > ARGS || self.homes.frame != 0;
        if self.frame {
            self.out.extend([0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp,rsp
            if self.homes.frame != 0 {
                self.group(5, Rm::Reg(4), self.homes.frame);
            }
        }
        if depth == 0 {
            for i in 0..f.arity {
                self.moves.push((self.homes.loc(i), argument(i)));
            }
            self.shuffle();
        }
        let start = self.labels.len();
        let finish = start + f.blocks.len();
        self.labels.resize(finish + 1, 0);

        'blocks: for (index, block) in f.blocks.iter().enumerate() {
            let returns = self.returns[index];
            let code = &f.code[block.range()];
            self.labels[start + index] = self.out.len();
            // An empty join forwarding its input was bypassed by destination().
            // An empty filter rejection already holds the right accumulator.
            if matches!(block.end, End::Jump(..) | End::Return(_))
                && block.code.is_empty()
                && block.param == Some(block.end.operand())
            {
                continue;
            }
            let operand = block.end.operand();
            let second = match block.end {
                End::ReturnPair(_, b) | End::Pair(_, _, b) if returns => Some(b),
                _ => None,
            };
            // A branch can use the flags directly when nothing else needs them.
            let mut branch = None;
            for (i, &(value, inst)) in code.iter().enumerate() {
                match inst {
                    Inst::Num(_) => {} // each use has the constant
                    Inst::Retain(v) | Inst::Release(v) | Inst::Recycle(v) => {
                        self.copy(Loc::Reg(RAX), self.homes.loc(v));
                        self.helper(inst.operation());
                    }
                    Inst::Store(list, index, item) => {
                        self.store(wide(list), wide(index), wide(item));
                    }
                    Inst::Call(target, args) => {
                        let args = args.get(&f.operands);
                        let mut rest = code[i + 1..]
                            .iter()
                            .filter(|c| !matches!(c.1, Inst::Num(_)));
                        let tail = returns
                            && value == operand
                            && args.len() <= f.arity
                            && (depth == 0 || target == id)
                            && match (second, rest.next()) {
                                (None, None) => true,
                                (Some(b), Some((v, Inst::Second))) => b == *v,
                                _ => false,
                            }
                            && rest.next().is_none();
                        let inline = !tail
                            && !self.frame
                            && f.values <= REGS.len()
                            && target == id
                            && depth < limit;
                        self.call(
                            target,
                            args,
                            tail,
                            (target == id).then_some(start),
                            if tail { 0 } else { self.homes.live(value) },
                            inline.then_some((f, depth + 1, limit)),
                        );
                        if tail {
                            continue 'blocks;
                        }
                        self.give(value, RAX);
                    }
                    // Every other instruction only computes its value.
                    _ if self.homes.uses(value) == 0 => {}
                    Inst::Second => self.give(value, R14),
                    Inst::Argc => self.load(value, Rm::Mem(R15, 0)),
                    Inst::Field(base, index) => {
                        let base = self.input(base, RAX);
                        self.load(value, Rm::Mem(base, field(wide(index))));
                    }
                    Inst::Alloc(fields, mask) => self.alloc(fields.get(&f.operands), mask, value),
                    Inst::Literal(first, end) => {
                        let r = self.output(value);
                        self.op(LEA, r, Rm::Image);
                        let words = &f.literals[wide(first)..wide(end)];
                        self.data.push((self.out.len() - 4, words.to_vec()));
                        self.give(value, r);
                    }
                    Inst::Length(list) => {
                        let list = self.input(list, RAX);
                        self.load(value, Rm::Mem(list, 0));
                    }
                    Inst::Read(list, index) => {
                        let from = self.item(wide(list), wide(index));
                        self.load(value, from);
                    }
                    Inst::Binary(op, a, b) => {
                        let (a, b) = (wide(a), wide(b));
                        if i + 1 == code.len()
                            && matches!(block.end, End::Branch(v, ..) if v == value)
                            && self.homes.uses(value) == 1
                            && (op.condition().is_some()
                                || matches!(op, Bin::FCompare(1 | 2 | 5 | 6)))
                        {
                            branch = Some(self.compare(op, a, b));
                            break;
                        }
                        match op {
                            _ if op.floating() => self.float(op, a, b, value),
                            Bin::Shl | Bin::Shr => self.shift(op, a, b, value),
                            Bin::Div | Bin::Rem | Bin::UDiv | Bin::URem => {
                                // Adjacent / and % need only one divide.
                                let ready = i > 0
                                    && self.homes.uses(code[i - 1].0) != 0
                                    && matches!(code[i - 1].1, Inst::Binary(prev, x, y)
                                        if (wide(x), wide(y)) == (a, b) && matches!((prev, op),
                                            (Bin::Div, Bin::Rem) | (Bin::Rem, Bin::Div)
                                            | (Bin::UDiv, Bin::URem) | (Bin::URem, Bin::UDiv)));
                                self.divide(op, a, b, value, ready);
                            }
                            _ => self.binary(op, a, b, value),
                        }
                    }
                }
            }
            if returns {
                if let Some(v) = second {
                    self.moves.push((Loc::Reg(R14), self.homes.loc(v)));
                }
                self.moves.push((Loc::Reg(RAX), self.homes.loc(operand)));
                self.shuffle();
            }
            if depth > 0 && returns {
                self.link(0xe9, finish);
            } else {
                self.end(f, index, start, returns, branch);
            }
        }
        if self
            .links
            .last()
            .is_some_and(|&(at, target)| target == finish && at + 4 == self.out.len())
        {
            self.links.pop();
            self.out.truncate(self.out.len() - 5);
        }
        self.labels[finish] = self.out.len();
    }

    fn end(&mut self, f: &Ssa, index: usize, start: usize, returns: bool, branch: Option<u8>) {
        match f.blocks[index].end {
            End::Branch(test, yes, no) => {
                let cc = branch.unwrap_or_else(|| {
                    let r = self.input(test, RAX);
                    self.op(0x85, r, Rm::Reg(r));
                    5
                });
                self.out.push(0x0f);
                self.link(0x80 | cc ^ 1, start + no);
                if yes != index + 1 {
                    self.link(0xe9, start + yes);
                }
            }
            End::Jump(to, a) if !returns => {
                self.edge(
                    f,
                    index,
                    start,
                    destination(f, to),
                    [a, usize::MAX, usize::MAX],
                );
            }
            End::Pair(to, a, b) if !returns => self.edge(f, index, start, to, [a, b, usize::MAX]),
            End::Triple(to, a, b, c) => self.edge(f, index, start, to, [a, b, c]),
            _ => {
                if self.frame {
                    self.out.push(0xc9);
                }
                self.out.push(0xc3);
            }
        }
    }

    fn edge(&mut self, f: &Ssa, index: usize, start: usize, to: usize, values: [usize; 3]) {
        let first = f.blocks[to].param.expect("join parameter");
        for (p, v) in (first..).zip(values).take_while(|x| x.1 != usize::MAX) {
            self.moves.push((self.homes.loc(p), self.homes.loc(v)));
        }
        self.shuffle();
        if to < index {
            // Rotate the loop. The exit follows the latch.
            let [(_, Inst::Binary(Bin::Lt, _, bound))] = f.code[f.blocks[to].range()] else {
                unreachable!("expected a counted loop");
            };
            let cc = self.compare(Bin::Lt, first, wide(bound));
            self.out.push(0x0f);
            self.link(0x80 | cc, start + to + 1);
        } else if !falls_through(f, index, to) {
            self.link(0xe9, start + to);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Argument placement and register restoration follow the calling convention together."
    )]
    fn call(
        &mut self,
        fun: usize,
        args: &[usize],
        tail: bool,
        restart: Option<usize>,
        saved: u32,
        inline: Option<(&Ssa, usize, usize)>,
    ) {
        if !tail {
            self.save(saved);
        }
        if !tail {
            for &arg in args.iter().skip(ARGS).rev() {
                self.push_value(arg);
            }
        }
        for (i, &arg) in args.iter().enumerate() {
            // A copy of this function starts with its parameters in place.
            let to = if inline.is_some() || (tail && restart.is_some()) {
                self.homes.loc(i)
            } else if tail || i < ARGS {
                argument(i)
            } else {
                break;
            };
            self.moves.push((to, self.homes.loc(arg)));
        }
        self.shuffle();
        if tail {
            if restart.is_none() && self.frame {
                self.out.push(0xc9);
            }
            if let Some(start) = restart {
                self.link(0xe9, start);
            } else {
                self.external(0xe9, fun);
            }
        } else {
            if let Some((body, depth, limit)) = inline {
                self.function(fun, body, depth, limit);
            } else {
                self.external(0xe8, fun);
            }
            if args.len() > ARGS {
                self.out.extend([0x48, 0x81, 0xc4]);
                self.out
                    .extend(&(8 * (args.len() - ARGS)).to_le_bytes()[..4]);
            }
            self.restore(saved);
        }
    }

    fn push_value(&mut self, v: usize) {
        match self.homes.loc(v) {
            loc @ Loc::Slot(_) => self.encode(0x40, 0xff, 6, self.rm(loc)),
            _ => {
                let r = self.input(v, R14);
                self.stack(0x50, r);
            }
        }
    }
}

impl End {
    const fn operand(&self) -> usize {
        match *self {
            Self::Return(v)
            | Self::ReturnPair(v, _)
            | Self::Jump(_, v)
            | Self::Pair(_, v, _)
            | Self::Triple(_, v, ..)
            | Self::Branch(v, ..) => v,
        }
    }
}

impl Inst {
    const fn operation(&self) -> usize {
        match self {
            Self::Retain(_) => 1,
            Self::Release(_) => 2,
            Self::Recycle(_) => 3,
            _ => unreachable!(),
        }
    }

    #[inline]
    pub(crate) fn inputs(&self, operands: &[usize], mut mark: impl FnMut(usize)) {
        match self {
            Self::Store(a, b, c) => [*a, *b, *c].into_iter().for_each(|x| mark(wide(x))),
            Self::Read(a, b) | Self::Binary(_, a, b) => {
                mark(wide(*a));
                mark(wide(*b));
            }
            Self::Call(_, args) | Self::Alloc(args, _) => {
                args.get(operands).iter().copied().for_each(mark)
            }
            Self::Length(v)
            | Self::Retain(v)
            | Self::Release(v)
            | Self::Recycle(v)
            | Self::Field(v, _) => mark(*v),
            _ => {}
        }
    }
}

impl Code {
    // Find the blocks in tail position, then assign homes.
    fn analyze(&mut self, id: usize, f: &Ssa) -> usize {
        self.returns.resize(f.blocks.len(), false);
        for (i, b) in f.blocks.iter().enumerate().rev() {
            self.returns[i] = match b.end {
                End::Return(_) | End::ReturnPair(..) => true,
                End::Branch(..) | End::Triple(..) => false,
                End::Pair(to, ..) => {
                    let join = &f.blocks[to];
                    to > i
                        && self.returns[to]
                        && join.code.is_empty()
                        && matches!(join.end, End::ReturnPair(a, b) | End::Pair(_, a, b)
                            if join.param == Some(a) && b == a + 1)
                }
                End::Jump(to, _) => {
                    let join = &f.blocks[to];
                    self.returns[to]
                        && matches!(join.end, End::Return(_) | End::Jump(..))
                        && join.code.is_empty()
                        && join.param == Some(join.end.operand())
                }
            };
        }
        self.homes.assign(id, f, &self.returns)
    }
}

// Follow joins that only forward a value.
fn destination(f: &Ssa, mut target: usize) -> usize {
    loop {
        let block = &f.blocks[target];
        match block.end {
            End::Jump(next, v) if block.code.is_empty() && block.param == Some(v) => target = next,
            _ => return target,
        }
    }
}

// No jump is needed when the blocks in between have no code.
fn falls_through(f: &Ssa, index: usize, target: usize) -> bool {
    f.blocks[index + 1..target]
        .iter()
        .all(|b| matches!(b.end, End::Jump(_, v) if b.code.is_empty() && b.param == Some(v)))
}
