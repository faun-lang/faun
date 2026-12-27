//! One function in SSA form. Instructions, operands and literals each fill
//! one array, in block order, and every id is four bytes. A builder keeps
//! these arrays between functions, so building another body allocates nothing.
use super::Bin;

/// The value number of an instruction without a result.
pub(crate) const NONE: u32 = u32::MAX;

/// Parameters are the first values, and block 0 is the entry. Other blocks take
/// one parameter from `Jump`, or consecutive ones from `Pair` or `Triple`.
#[derive(Debug, Default)]
pub(crate) struct Ssa {
    pub(crate) arity: u32,
    pub(crate) values: u32,
    pub(crate) blocks: Vec<Block>,
    pub(crate) copies: bool,
    code: Vec<Op>,
    operands: Vec<u32>,
    words: Vec<i64>,
    edits: Vec<Edit>,
    old: Vec<Op>,
}

pub(crate) type Op = (u32, Inst);

#[derive(Clone, Copy, Debug)]
pub(crate) struct Block {
    pub(crate) param: u32,
    pub(crate) width: u32, // number of parameters
    start: u32,
    /// The block that jumps back here, or zero.
    pub(crate) latch: u32,
    pub(crate) end: End,
}

/// A run of the operand or literal array.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Run {
    start: u32,
    len: u32,
}

/// A constant with four-byte alignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Word([u8; 8], [u32; 0]);

impl Word {
    pub(crate) const fn new(n: i64) -> Self {
        Self(n.to_le_bytes(), [])
    }
    pub(crate) const fn get(self) -> i64 {
        i64::from_le_bytes(self.0)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Inst {
    Alloc(Run, u8),
    Field(u32, u32),
    Retain(u32),
    Release(u32),
    Recycle(u32),
    Literal(Run),
    Length(u32),
    Read(u32, u32),
    Store(u32, u32, u32),
    Num(Word),
    Argc,
    Binary(Bin, u32, u32),
    Call(u32, Run),
    Second, // second result of the preceding call
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum End {
    Return(u32),
    ReturnPair(u32, u32),
    Branch(u32, u32, u32),
    Jump(u32, u32), // target, value
    Triple(u32, u32, u32, u32),
    Pair(u32, u32, u32), // target, two values
}

const _: () = assert!(size_of::<Op>() == 20 && size_of::<Block>() == 36);

/// Insert an instruction in a block before a position in the code array.
#[derive(Clone, Copy, Debug)]
struct Edit {
    block: u32,
    at: u32,
    inst: Inst,
}

#[inline]
pub(crate) fn id(n: usize) -> u32 {
    u32::try_from(n).expect("a function has fewer than 2^32 values")
}

#[inline]
pub(crate) fn ix(n: u32) -> usize {
    usize::try_from(n).unwrap()
}

impl Run {
    fn range(self) -> std::ops::Range<usize> {
        ix(self.start)..ix(self.start + self.len)
    }
    pub(crate) const fn len(self) -> u32 {
        self.len
    }
}

impl Block {
    pub(crate) fn params(&self) -> std::ops::Range<u32> {
        self.param..self.param + self.width
    }
}

impl Inst {
    /// Nothing observes the instruction except through its value.
    pub(crate) const fn pure(self) -> bool {
        !matches!(
            self,
            Self::Alloc(..)
                | Self::Retain(_)
                | Self::Release(_)
                | Self::Recycle(_)
                | Self::Store(..)
                | Self::Call(..)
        )
    }
}

impl End {
    pub(crate) const fn operand(&self) -> u32 {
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

impl Ssa {
    pub(crate) fn begin(&mut self, arity: usize) {
        self.arity = id(arity);
        self.values = self.arity;
        self.copies = false;
        self.blocks.clear();
        self.code.clear();
        self.operands.clear();
        self.words.clear();
        self.start();
    }

    pub(crate) fn code(&self, block: usize) -> &[Op] {
        &self.code[self.range(block)]
    }

    /// Positions of a block's instructions in the code array.
    pub(crate) fn range(&self, block: usize) -> std::ops::Range<usize> {
        let end = self
            .blocks
            .get(block + 1)
            .map_or(self.code.len(), |b| ix(b.start));
        ix(self.blocks[block].start)..end
    }

    /// Whether a join only returns its parameters or hands them on.
    pub(crate) fn passes_on(&self, block: usize) -> bool {
        let b = &self.blocks[block];
        self.code(block).is_empty()
            && match b.end {
                End::Return(v) | End::Jump(_, v) => b.width == 1 && v == b.param,
                End::ReturnPair(x, y) | End::Pair(_, x, y) => {
                    b.width == 2 && x == b.param && y == x + 1
                }
                _ => false,
            }
    }

    pub(crate) fn all(&self) -> &[Op] {
        &self.code
    }

    pub(crate) fn operands(&self, run: Run) -> &[u32] {
        &self.operands[run.range()]
    }

    pub(crate) fn words(&self, run: Run) -> &[i64] {
        &self.words[run.range()]
    }

    pub(crate) fn inputs(&self, inst: Inst, mut mark: impl FnMut(u32)) {
        match inst {
            Inst::Store(a, b, c) => [a, b, c].into_iter().for_each(mark),
            Inst::Read(a, b) | Inst::Binary(_, a, b) => {
                mark(a);
                mark(b);
            }
            Inst::Call(_, run) | Inst::Alloc(run, _) => {
                self.operands(run).iter().copied().for_each(mark);
            }
            Inst::Length(v)
            | Inst::Retain(v)
            | Inst::Release(v)
            | Inst::Recycle(v)
            | Inst::Field(v, _) => mark(v),
            Inst::Literal(_) | Inst::Num(_) | Inst::Argc | Inst::Second => {}
        }
    }

    pub(crate) fn current(&mut self) -> &mut Block {
        self.blocks.last_mut().unwrap()
    }

    pub(crate) fn start(&mut self) -> usize {
        self.with_params(0)
    }

    // Parameters take the next value numbers.
    fn with_params(&mut self, width: u32) -> usize {
        self.blocks.push(Block {
            param: self.values,
            width,
            start: id(self.code.len()),
            latch: 0,
            end: End::Return(0),
        });
        self.values += width;
        self.blocks.len() - 1
    }

    fn run(&mut self, operands: &[usize]) -> Run {
        let start = id(self.operands.len());
        self.operands.extend(operands.iter().map(|&v| id(v)));
        Run {
            start,
            len: id(operands.len()),
        }
    }

    pub(crate) fn bind(&mut self, inst: Inst) -> usize {
        let value = self.values;
        self.values += 1;
        self.code.push((value, inst));
        ix(value)
    }

    pub(crate) fn num(&mut self, n: i64) -> usize {
        self.bind(Inst::Num(Word::new(n)))
    }

    pub(crate) fn binary(&mut self, op: Bin, a: usize, b: usize) -> usize {
        self.bind(Inst::Binary(op, id(a), id(b)))
    }

    pub(crate) fn call(&mut self, target: usize, operands: &[usize]) -> usize {
        let run = self.run(operands);
        self.bind(Inst::Call(id(target), run))
    }

    pub(crate) fn alloc(&mut self, fields: &[usize], mask: u8) -> usize {
        let run = self.run(fields);
        self.bind(Inst::Alloc(run, mask))
    }

    pub(crate) fn literal(&mut self, words: impl IntoIterator<Item = i64>) -> usize {
        let start = id(self.words.len());
        self.words.extend(words);
        let len = id(self.words.len()) - start;
        self.bind(Inst::Literal(Run { start, len }))
    }

    pub(crate) fn field(&mut self, base: usize, index: usize) -> usize {
        self.bind(Inst::Field(id(base), id(index)))
    }

    pub(crate) fn length(&mut self, list: usize) -> usize {
        self.bind(Inst::Length(id(list)))
    }

    pub(crate) fn read(&mut self, list: usize, index: usize) -> usize {
        self.bind(Inst::Read(id(list), id(index)))
    }

    pub(crate) fn store(&mut self, list: usize, index: usize, item: usize) {
        self.bind(Inst::Store(id(list), id(index), id(item)));
    }

    pub(crate) fn retain(&mut self, v: usize) {
        self.bind(Inst::Retain(id(v)));
    }

    pub(crate) fn loop_start(
        &mut self,
        bound: usize,
        zero: usize,
        a: usize,
        b: Option<usize>,
    ) -> (usize, usize) {
        let header = self.blocks.len();
        self.current().end = edge(header, zero, a, b);
        let index = ix(self.values);
        self.with_params(2 + u32::from(b.is_some()));
        let test = self.binary(Bin::Lt, index, bound);
        let body = self.start();
        self.blocks[header].end = End::Branch(id(test), id(body), 0);
        (header, index)
    }

    /// A branch to block 0 stands for a loop exit that has no block yet.
    pub(crate) fn in_loop(&self) -> bool {
        self.blocks
            .iter()
            .rev()
            .any(|b| matches!(b.end, End::Branch(_, _, 0)))
    }

    pub(crate) fn loop_end(&mut self, header: usize, index: usize, a: usize, b: Option<usize>) {
        let one = self.num(1);
        let next = self.binary(Bin::Add, index, one);
        self.loop_jump(header, next, a, b);
    }

    pub(crate) fn loop_jump(&mut self, header: usize, next: usize, a: usize, b: Option<usize>) {
        self.current().end = edge(header, next, a, b);
        self.blocks[header].latch = id(self.blocks.len() - 1);
        let done = id(self.start());
        let End::Branch(_, _, exit) = &mut self.blocks[header].end else {
            unreachable!()
        };
        *exit = done;
    }

    pub(crate) fn branch(
        &mut self,
        test: usize,
        mut arm: impl FnMut(&mut Self, bool) -> usize,
    ) -> usize {
        let yes = self.start();
        let a = arm(self, true);
        let no = self.start();
        let b = arm(self, false);
        self.join(test, yes, a, no, b)
    }

    // Both arms are complete, and the current block ends the second one.
    fn merge(&mut self, test: usize, yes: usize, no: usize, width: u32) -> (usize, usize, u32) {
        let right = self.blocks.len() - 1;
        let result = ix(self.values);
        let join = self.with_params(width);
        self.blocks[yes - 1].end = End::Branch(id(test), id(yes), id(no));
        (right, result, id(join))
    }

    pub(crate) fn join_pair(
        &mut self,
        test: usize,
        yes: usize,
        a: (usize, usize),
        no: usize,
        b: (usize, usize),
    ) -> usize {
        let (right, result, join) = self.merge(test, yes, no, 2);
        self.blocks[no - 1].end = End::Pair(join, id(a.0), id(a.1));
        self.blocks[right].end = End::Pair(join, id(b.0), id(b.1));
        result
    }

    pub(crate) fn join(&mut self, test: usize, yes: usize, a: usize, no: usize, b: usize) -> usize {
        let (right, result, join) = self.merge(test, yes, no, 1);
        self.blocks[no - 1].end = End::Jump(join, id(a));
        self.blocks[right].end = End::Jump(join, id(b));
        result
    }

    /// Queue an insertion. At one position, the last one queued comes first.
    pub(crate) fn insert(&mut self, block: usize, at: usize, inst: Inst) {
        self.edits.push(Edit {
            block: id(block),
            at: id(at),
            inst,
        });
    }

    /// Apply the queued insertions in one pass over the code.
    pub(crate) fn apply(&mut self) {
        if self.edits.is_empty() {
            return;
        }
        self.edits.reverse();
        self.edits.sort_by_key(|e| (e.block, e.at));
        std::mem::swap(&mut self.code, &mut self.old);
        self.code.clear();
        let mut edits = self.edits.drain(..).peekable();
        for i in 0..self.blocks.len() {
            let start = ix(self.blocks[i].start);
            let end = self
                .blocks
                .get(i + 1)
                .map_or(self.old.len(), |b| ix(b.start));
            self.blocks[i].start = id(self.code.len());
            let mut from = start;
            while let Some(edit) = edits.next_if(|e| ix(e.block) == i) {
                self.code.extend(&self.old[from..ix(edit.at)]);
                self.code.push((NONE, edit.inst));
                from = ix(edit.at);
            }
            self.code.extend(&self.old[from..end]);
        }
    }

    /// Give the next call its first operand directly and drop the copy at `at`.
    pub(crate) fn elide_copy(&mut self, at: usize, source: u32) {
        let Inst::Call(_, run) = self.code[at + 1].1 else {
            unreachable!("a copy precedes the call that takes it")
        };
        self.operands[ix(run.start)] = source;
        self.code[at].0 = NONE;
    }

    /// Remove the copies that `elide_copy` dropped.
    pub(crate) fn compact(&mut self) {
        let mut to = 0;
        for i in 0..self.blocks.len() {
            let range = self.range(i);
            self.blocks[i].start = id(to);
            for from in range {
                if !matches!(self.code[from], (NONE, Inst::Call(..))) {
                    self.code[to] = self.code[from];
                    to += 1;
                }
            }
        }
        self.code.truncate(to);
    }
}

fn edge(header: usize, index: usize, a: usize, b: Option<usize>) -> End {
    match b {
        Some(b) => End::Triple(id(header), id(index), id(a), id(b)),
        None => End::Pair(id(header), id(index), id(a)),
    }
}
