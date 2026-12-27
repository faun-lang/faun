//! One function in SSA form. Instructions, operands and constants each fill
//! one array, in block order, and every id has four bytes. The blocks form a
//! tree of joins: control only moves forward, except for `Again`, which starts
//! the function over with new arguments.

/// The value number of an instruction without a result.
pub(crate) const NONE: u32 = u32::MAX;

#[inline]
pub(crate) fn id(n: usize) -> u32 {
    u32::try_from(n).expect("a function has fewer than 2^32 values")
}

#[inline]
pub(crate) const fn ix(n: u32) -> usize {
    n as usize
}

/// What a word means to the reference counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Raw,
    /// Points to an object.
    Ptr,
    /// A natural below 2^63, or a pointer to a larger one with the top bit set.
    Nat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bin {
    Add,
    Sub,
    /// Zero instead of a result below zero.
    Monus,
    Mul,
    /// The high half of the product.
    High,
    /// Division by zero gives zero, and the remainder is then the dividend.
    Div,
    Rem,
    And,
    Or,
    Xor,
    /// Shifts by 64 or more give zero.
    Shl,
    Shr,
    /// The view without its first `b` elements, and with only those.
    Drop,
    Take,
    Popcnt,
    FAdd,
    FSub,
    FMul,
    FDiv,
    Sqrt,
    /// Convert an integer below 2^63 to a double.
    Float,
    /// Replace any NaN with the one that programs see.
    Canon,
}

impl Bin {
    pub(crate) const fn floats(self) -> bool {
        matches!(
            self,
            Self::FAdd | Self::FSub | Self::FMul | Self::FDiv | Self::Sqrt | Self::Canon
        )
    }
}

/// A comparison of two words. The numbers are x86 conditions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Test {
    Below = 2,
    AtLeast = 3,
    Equal = 4,
    Not = 5,
    AtMost = 6,
    Above = 7,
}

impl Test {
    pub(crate) const fn negate(self) -> Self {
        match self {
            Self::Below => Self::AtLeast,
            Self::AtLeast => Self::Below,
            Self::Equal => Self::Not,
            Self::Not => Self::Equal,
            Self::AtMost => Self::Above,
            Self::Above => Self::AtMost,
        }
    }

    pub(crate) const fn swap(self) -> Self {
        match self {
            Self::Below => Self::Above,
            Self::AtLeast => Self::AtMost,
            Self::AtMost => Self::AtLeast,
            Self::Above => Self::Below,
            Self::Equal | Self::Not => self,
        }
    }

    pub(crate) const fn holds(self, a: u64, b: u64) -> bool {
        match self {
            Self::Below => a < b,
            Self::AtLeast => a >= b,
            Self::Equal => a == b,
            Self::Not => a != b,
            Self::AtMost => a <= b,
            Self::Above => a > b,
        }
    }
}

/// How the operands of a test are read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Class {
    Word,
    /// Only the low halves, which hold the length in a view.
    Half,
    /// Two naturals that may both be large.
    Nat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Cond {
    pub(crate) test: Test,
    pub(crate) class: Class,
    pub(crate) a: u32,
    pub(crate) b: u32,
}

/// Arithmetic on naturals of any size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NatOp {
    Add,
    Monus,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    Pow,
}

/// Changes to a list. Each takes a buffer, a view, then an index for
/// `Replace`, and an element, and returns a buffer and a view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ListOp {
    Push,
    Append,
    Replace,
}

/// A run of the operand array.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Run {
    pub(crate) start: u32,
    pub(crate) len: u32,
}

impl Run {
    pub(crate) const EMPTY: Self = Self { start: 0, len: 0 };

    pub(crate) const fn range(self) -> std::ops::Range<usize> {
        ix(self.start)..ix(self.start + self.len)
    }
}

/// How a list stores its elements: two bits for the kind of each word, the
/// number of words, and the bytes of a word. The runtime reads this too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Elem(pub(crate) u64);

impl Elem {
    pub(crate) const fn words(self) -> u32 {
        (self.0 >> 32 & 255) as u32
    }
    pub(crate) const fn width(self) -> u32 {
        (self.0 >> 40 & 255) as u32
    }
    pub(crate) const fn stride(self) -> u32 {
        self.words() * self.width()
    }
}

/// One word of a list's element.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Part {
    pub(crate) stride: u8,
    pub(crate) width: u8,
    pub(crate) word: u8,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Inst {
    /// An index into the constants.
    Num(u32),
    Bin(Bin, u32, u32),
    Set(Cond),
    /// A word of a cell, by its offset in bytes.
    Load(u32, u32),
    /// The tag of a cell.
    Tag(u32),
    /// A buffer, a view, an index or `NONE`, and the part of the element.
    Item(u32, u32, u32, Part),
    /// Fields and a tag.
    Cell(Run, u32),
    /// The element type is an index into the constants.
    List(ListOp, Run, u32),
    Nat(NatOp, u32, u32),
    /// The natural of a 64-bit word, and the low 64 bits of a natural.
    ToNat(u32),
    Low(u32),
    /// A function, its arguments and the number of results.
    Call(u32, Run, u32),
    /// The same for a routine of the runtime, by its address.
    Host(Routine, Run, u32),
    Retain(u32),
    Release(u32),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Routine {
    pub(crate) address: u32,
    /// Bits for the arguments that the routine takes over.
    pub(crate) takes: u16,
    pub(crate) pure: bool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum End {
    Open,
    Return(Run),
    Jump(u32, Run),
    Branch(Cond, u32, u32),
    /// Start the function over.
    Again(Run),
    Tail(u32, Run),
    /// Control never gets here.
    Stop,
}

pub(crate) type Op = (u32, Inst);

#[derive(Clone, Copy, Debug)]
pub(crate) struct Block {
    /// Parameters are consecutive values.
    pub(crate) param: u32,
    pub(crate) width: u32,
    pub(crate) start: u32,
    pub(crate) end: End,
}

impl Block {
    pub(crate) fn params(&self) -> std::ops::Range<u32> {
        self.param..self.param + self.width
    }
}

#[derive(Debug, Default)]
pub(crate) struct Ssa {
    pub(crate) arity: u32,
    pub(crate) kinds: Vec<Kind>,
    pub(crate) blocks: Vec<Block>,
    pub(crate) code: Vec<Op>,
    pub(crate) operands: Vec<u32>,
    pub(crate) words: Vec<u64>,
    /// For each value, its index in `words` if it is a constant.
    pub(crate) known: Vec<u32>,
}

impl Ssa {
    pub(crate) fn begin(&mut self, params: &[Kind]) {
        self.arity = id(params.len());
        self.kinds.clear();
        self.known.clear();
        self.blocks.clear();
        self.code.clear();
        self.operands.clear();
        self.words.clear();
        self.kinds.extend(params);
        self.known.resize(params.len(), NONE);
        self.start(&[]);
    }

    pub(crate) fn range(&self, block: usize) -> std::ops::Range<usize> {
        let end = self.blocks.get(block + 1);
        ix(self.blocks[block].start)..end.map_or(self.code.len(), |b| ix(b.start))
    }

    /// Start a block with parameters, and return its number.
    pub(crate) fn start(&mut self, params: &[Kind]) -> u32 {
        self.blocks.push(Block {
            param: id(self.kinds.len()),
            width: id(params.len()),
            start: id(self.code.len()),
            end: End::Open,
        });
        for &kind in params {
            self.value(kind);
        }
        id(self.blocks.len() - 1)
    }

    pub(crate) fn current(&self) -> u32 {
        id(self.blocks.len() - 1)
    }

    pub(crate) fn end(&mut self, end: End) {
        self.blocks.last_mut().unwrap().end = end;
    }

    pub(crate) fn value(&mut self, kind: Kind) -> u32 {
        self.kinds.push(kind);
        self.known.push(NONE);
        id(self.kinds.len() - 1)
    }

    pub(crate) fn run(&mut self, operands: &[u32]) -> Run {
        let start = id(self.operands.len());
        self.operands.extend(operands);
        Run {
            start,
            len: id(operands.len()),
        }
    }

    pub(crate) fn push(&mut self, kind: Kind, inst: Inst) -> u32 {
        let v = self.value(kind);
        self.code.push((v, inst));
        v
    }

    /// Append an instruction with several results, which are consecutive.
    pub(crate) fn push_many(&mut self, kinds: &[Kind], inst: Inst) -> u32 {
        let first = id(self.kinds.len());
        for &kind in kinds {
            self.value(kind);
        }
        self.code.push((first, inst));
        first
    }

    pub(crate) fn word(&mut self, n: u64) -> u32 {
        self.words.push(n);
        id(self.words.len() - 1)
    }

    pub(crate) fn num(&mut self, n: u64) -> u32 {
        let at = self.word(n);
        let v = self.push(Kind::Raw, Inst::Num(at));
        self.known[ix(v)] = at;
        v
    }

    pub(crate) fn constant(&self, v: u32) -> Option<u64> {
        self.words.get(ix(self.known[ix(v)])).copied()
    }

    pub(crate) fn args(&self, run: Run) -> &[u32] {
        &self.operands[run.range()]
    }

    /// The number of consecutive values that an instruction defines.
    pub(crate) const fn results(v: u32, inst: Inst) -> u32 {
        match inst {
            Inst::Call(_, _, n) | Inst::Host(_, _, n) => n,
            Inst::List(..) => 2,
            _ if v == NONE => 0,
            _ => 1,
        }
    }

    /// Visit the operands, and whether the instruction takes each one over.
    pub(crate) fn inputs(&self, inst: Inst, mut visit: impl FnMut(u32, bool)) {
        match inst {
            Inst::Num(_) => {}
            Inst::Set(Cond { a, b, .. }) | Inst::Bin(_, a, b) | Inst::Nat(_, a, b) => {
                visit(a, false);
                visit(b, false);
            }
            Inst::Load(v, _)
            | Inst::Tag(v)
            | Inst::ToNat(v)
            | Inst::Low(v)
            | Inst::Retain(v)
            | Inst::Release(v) => visit(v, false),
            Inst::Item(a, b, c, _) => {
                visit(a, false);
                visit(b, false);
                if c != NONE {
                    visit(c, false);
                }
            }
            Inst::Cell(run, _) | Inst::Call(_, run, _) => {
                self.args(run).iter().for_each(|&v| visit(v, true));
            }
            Inst::List(op, run, _) => {
                let args = self.args(run).iter().enumerate();
                args.for_each(|(i, &v)| visit(v, op != ListOp::Replace || i != 2));
            }
            Inst::Host(routine, run, _) => {
                let args = self.args(run).iter().enumerate();
                args.for_each(|(i, &v)| visit(v, routine.takes >> i & 1 != 0));
            }
        }
    }

    pub(crate) const fn pure(inst: Inst) -> bool {
        match inst {
            Inst::Call(..) | Inst::Retain(_) | Inst::Release(_) => false,
            Inst::Host(routine, ..) => routine.pure,
            _ => true,
        }
    }
}

impl Ssa {
    /// The function as text, to look at while working on the compiler.
    pub(crate) fn render(&self) -> String {
        use std::fmt::Write;
        let mut out = String::new();
        for (i, block) in self.blocks.iter().enumerate() {
            let params: Vec<_> = block.params().collect();
            writeln!(out, " b{i} {params:?}").unwrap();
            for &(v, inst) in &self.code[self.range(i)] {
                let mut args = Vec::new();
                self.inputs(inst, |v, _| {
                    args.push(
                        self.constant(v)
                            .map_or(format!("v{v}"), |n| format!("#{n}")),
                    );
                });
                if !matches!(inst, Inst::Num(_)) {
                    writeln!(out, "  {} = {inst:?} {args:?}", v.cast_signed()).unwrap();
                }
            }
            let end = match block.end {
                End::Return(r) | End::Jump(_, r) | End::Again(r) | End::Tail(_, r) => self.args(r),
                _ => &[],
            };
            writeln!(out, "  {:?} {end:?}", block.end).unwrap();
        }
        out
    }
}
