//! One finished function. Every block takes parameters, and the entry
//! block's are the function's. Each instruction defines one value.
//!
//! A value is one 64-bit word. [`Repr`] says how to read it.
use crate::check::{
    BOOL, BYTES, DATA, F64, FLAGS, HALVES, INT, LAST, NAT, NUM, SHORTS, TEXT, Ty, U8, U16, U32,
    U64, payload,
};
use std::ops::{Add, Range};

pub use crate::share::Owned;

macro_rules! index {
    ($(#[$doc:meta] $name:ident)*) => {$(
        #[$doc]
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u32);

        impl $name {
            #[inline]
            pub const fn new(index: usize) -> Self {
                Self(narrow(index))
            }
            #[inline]
            pub fn index(self) -> usize {
                wide(self.0)
            }
        }
    )*};
}
index! {
    /// A machine word.
    Val
    /// A run of instructions with one way out.
    BlockId
    /// One specialization of a definition.
    FunId
}

impl Val {
    // For a conservative set of values. Numbers 64 apart share a bit.
    #[must_use]
    pub const fn bit(self) -> u64 {
        1u64.wrapping_shl(self.0)
    }

    /// Marks an instruction without a result.
    pub const NONE: Self = Self(u32::MAX);
}

/// Parameters have consecutive numbers.
impl Add<usize> for Val {
    type Output = Self;
    #[inline]
    fn add(self, n: usize) -> Self {
        Self::new(self.index() + n)
    }
}

/// Shortens an index. Code that fills an array checks its final length with [`fits`].
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "bounded by fits"
)]
#[inline]
#[must_use]
pub const fn narrow(index: usize) -> u32 {
    debug_assert!(index <= u32::MAX as usize);
    index as u32
}

/// Checks that every index into an array of this length can be narrowed.
///
/// # Panics
/// If the length needs more than 32 bits.
pub fn fits(len: usize) {
    assert!(u32::try_from(len).is_ok(), "the program is too large");
}

/// Undoes [`narrow`].
#[expect(clippy::missing_panics_doc, reason = "usize has at least 32 bits")]
#[inline]
#[must_use]
pub fn wide(index: u32) -> usize {
    usize::try_from(index).unwrap()
}

/// A concrete checker type, or a marker for a forward or diverging call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Repr(u16);

impl Default for Repr {
    fn default() -> Self {
        Self::WORD
    }
}

impl Repr {
    pub const BOOL: Self = Self::of(BOOL);
    pub const U8: Self = Self::of(U8);
    pub const U16: Self = Self::of(U16);
    pub const U32: Self = Self::of(U32);
    pub const INT: Self = Self::of(INT);
    pub const NAT: Self = Self::of(NAT);
    /// A numeral below 2^61, used as any type of integer.
    pub const NUMERAL: Self = Self::of(NUM);
    pub const DOUBLE: Self = Self::of(F64);
    pub(crate) const TREE: Self = Self::of(DATA);
    /// The result of a call that doesn't return.
    pub const NEVER: Self = Self(0xfffe);
    pub(crate) const PENDING: Self = Self(0xffff);
    /// A wrapping machine word, including a length or an index that the
    /// compiler counts itself. A value of a narrower type is one too.
    pub const WORD: Self = Self::of(U64);
    /// Half a word, including the tag of a cell.
    pub const HALF: Self = Self::of(U32);

    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "LAST fits in one byte"
    )]
    pub(crate) const fn of(ty: Ty) -> Self {
        debug_assert!(ty <= LAST);
        Self(ty as u16)
    }

    pub(crate) fn ty(self) -> Ty {
        self.0.into()
    }

    /// A number of any size.
    #[must_use]
    pub fn exact(self) -> bool {
        matches!(self.ty(), INT | NAT)
    }

    /// How many bytes an item takes in this list.
    #[must_use]
    pub fn stride(self) -> u8 {
        let ty = self.ty();
        match payload(ty).unwrap_or(ty) {
            FLAGS | BYTES | TEXT => 1,
            SHORTS => 2,
            HALVES => 4,
            _ => 8,
        }
    }

    /// An integer that wraps at a fixed width.
    #[must_use]
    pub fn wraps(self) -> bool {
        matches!(self.ty(), U8 | U16 | U32 | U64)
    }
}

/// A function. The first block is the entry.
#[derive(Debug, Default, Clone)]
pub struct Ssa {
    /// The representation of each value, by its number.
    pub repr: Vec<Repr>,
    pub blocks: Vec<Block>,
    /// The instructions of every block, each with the value it defines.
    pub code: Vec<(Val, Inst)>,
    /// Calls and instructions that may read a pointer from another owner.
    pub(crate) sources: Vec<u32>,
    /// What each [`Args`] refers to.
    pub operands: Vec<Val>,
    pub literals: Vec<i64>,
    /// Run once at startup and keep the result.
    pub constant: bool,
}

impl Ssa {
    #[must_use]
    pub fn arity(&self) -> usize {
        self.blocks[0].params.len()
    }

    #[inline]
    #[must_use]
    pub fn args(&self, args: Args) -> &[Val] {
        &self.operands[args.range()]
    }

    #[inline]
    pub(crate) fn arguments(&mut self, values: impl IntoIterator<Item = Val>) -> Args {
        let start = self.operands.len();
        self.operands.extend(values);
        Args::new(start..self.operands.len())
    }

    /// The size of an item, which a routine for lists of any type takes after
    /// its arguments.
    #[must_use]
    pub fn stride(&self, (result, inst): (Val, Inst)) -> Option<u8> {
        let Inst::Host(routine, args) = inst else {
            return None;
        };
        let list = match routine {
            Host::EqualWords => self.args(args)[0],
            Host::RepeatWord
            | Host::Flatten
            | Host::Array
            | Host::Cons
            | Host::Concat
            | Host::Suffix
            | Host::Swap
            | Host::Append
            | Host::SetWord
            | Host::Sublist
            | Host::Sort
            | Host::Trim
            | Host::Extend
            | Host::SortNumbers => result,
            _ => return None,
        };
        Some(self.repr[list.index()].stride())
    }

    /// Read the inputs of a function or loop, last block first.
    /// This leaves out the arguments of the jump back.
    pub fn inputs(&self, header: usize, last: usize, mut read: impl FnMut(Val)) {
        for i in (header..=last).rev() {
            let block = &self.blocks[i];
            for (_, inst) in &self.code[block.range()] {
                inst.inputs(&self.operands, &mut read);
            }
            match block.end {
                End::Branch(v, ..) => read(v),
                End::Jump(..) if i == last => (),
                End::Jump(_, args) | End::Return(args) => {
                    self.args(args).iter().copied().for_each(&mut read);
                }
            }
        }
    }

    /// Whether a block does nothing but pass its parameters on.
    #[must_use]
    pub fn forwards(&self, block: &Block) -> bool {
        let empty = block.code.is_empty();
        let (true, End::Jump(_, args) | End::Return(args)) = (empty, block.end) else {
            return false;
        };
        args.len() == block.params.len()
            && block.params().zip(self.args(args)).all(|(p, &v)| p == v)
    }
}

#[derive(Debug, Clone)]
pub struct Block {
    pub params: Range<u32>,
    pub code: Range<u32>,
    pub end: End,
}

impl Block {
    #[must_use]
    pub fn range(&self) -> Range<usize> {
        wide(self.code.start)..wide(self.code.end)
    }
    pub fn params(&self) -> impl DoubleEndedIterator<Item = Val> + use<> {
        self.params.clone().map(Val)
    }
}

/// Add a literal list to the data of a program and return where it starts. The
/// word before it marks it as read-only. Every list starts at a whole word.
pub fn literal(data: &mut Vec<u8>, items: &[i64], stride: u8) -> usize {
    data.extend((-1i64).to_le_bytes());
    let start = data.len();
    data.extend(items.len().to_le_bytes());
    for item in items {
        data.extend(&item.to_le_bytes()[..stride.into()]);
    }
    data.resize(data.len().next_multiple_of(8), 0);
    start
}

/// A run of the function's operands.
#[derive(Debug, Clone, Copy, Default)]
pub struct Args {
    start: u32,
    len: u32,
}

impl Args {
    /// Each nonzero digit in a record's mask describes a pointer.
    pub(crate) fn pointers(self, mask: i64) -> impl Iterator<Item = usize> {
        (0..self.len()).filter(move |i| mask != 0 && mask >> (4 * i) & 15 != 0)
    }

    #[must_use]
    pub const fn new(range: Range<usize>) -> Self {
        Self {
            start: narrow(range.start),
            len: narrow(range.end - range.start),
        }
    }
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }
    #[must_use]
    pub fn len(self) -> usize {
        wide(self.len)
    }
    #[inline]
    #[must_use]
    pub fn range(self) -> Range<usize> {
        let start = wide(self.start);
        start..start + wide(self.len)
    }
}

#[derive(Debug, Clone, Copy)]
pub enum End {
    Return(Args),
    Branch(Val, BlockId, BlockId),
    Jump(BlockId, Args),
}

#[derive(Debug, Clone, Copy)]
pub enum Inst {
    /// A counted node with these fields. Bit `i` of the mask is set if field
    /// `i` is a counted node too.
    Alloc(Args, u8),
    /// A record in declaration order and the index of its bitmap in `literals`.
    Record(Args, u32),
    /// A field of a record or a node.
    Field(Val, u32),
    /// Add a reference to a node.
    Retain(Val),
    /// Drop a reference to a node, and free it after the last.
    Release(Val),
    /// Drop a reference to a node after reading its fields. They keep the
    /// node's references to them, or get new ones if the node has other owners.
    Recycle(Val),
    /// Mark a value as shared, if a second value is marked or missing. The
    /// rest says where they have the bit.
    Share(Val, Val, Owned, Owned),
    /// A read-only list of the words in this range of `literals`: start, length.
    Literal(u32, u32),
    /// The number of items in a list.
    Length(Val),
    /// The item of a list at an index, which is in range.
    Read(Val, Val),
    /// Write to a list or a record in place, at an index, a value. Index -1 is
    /// the length.
    Store(Val, Val, Val),
    /// A small number, or the bits of a double.
    Num(i64),
    /// The digits of a numeral of at least 2^61, in base 2^64 in `literals`.
    Numeral(u32, u32),
    /// The number of arguments of the process, with the program's name.
    Argc,
    /// The result of a constant, counted from 1.
    Global(u16),
    Binary(Bin, Val, Val),
    Call(FunId, Args),
    Host(Host, Args),
    /// Second result of the preceding call.
    Second,
    /// Third result, immediately after the second.
    Third,
}
const _: () = assert!(size_of::<Inst>() == 16 && size_of::<Block>() == 32);

impl Inst {
    #[inline]
    pub fn inputs(self, operands: &[Val], mut mark: impl FnMut(Val)) {
        match self {
            Self::Store(a, b, c) => [a, b, c].into_iter().for_each(mark),
            Self::Read(a, b) | Self::Binary(_, a, b) => {
                mark(a);
                mark(b);
            }
            Self::Share(v, parent, ..) => {
                mark(v);
                if parent != Val::NONE {
                    mark(parent);
                }
            }
            Self::Record(args, _)
            | Self::Call(_, args)
            | Self::Host(_, args)
            | Self::Alloc(args, _) => {
                operands[args.range()].iter().copied().for_each(mark);
            }
            Self::Length(v)
            | Self::Retain(v)
            | Self::Release(v)
            | Self::Recycle(v)
            | Self::Field(v, _) => mark(v),
            Self::Literal(..)
            | Self::Numeral(..)
            | Self::Num(_)
            | Self::Argc
            | Self::Global(_)
            | Self::Second
            | Self::Third => {}
        }
    }

    /// Change the operands that aren't in a run.
    pub(crate) fn rename(&mut self, mut to: impl FnMut(Val) -> Val) {
        match self {
            Self::Store(a, b, c) => [a, b, c].into_iter().for_each(|v| *v = to(*v)),
            Self::Read(a, b) | Self::Binary(_, a, b) => {
                *a = to(*a);
                *b = to(*b);
            }
            Self::Length(v)
            | Self::Retain(v)
            | Self::Release(v)
            | Self::Recycle(v)
            | Self::Field(v, _) => *v = to(*v),
            _ => {}
        }
    }

    pub(crate) const fn args(&mut self) -> Option<&mut Args> {
        match self {
            Self::Record(args, _)
            | Self::Call(_, args)
            | Self::Host(_, args)
            | Self::Alloc(args, _) => Some(args),
            _ => None,
        }
    }
}

/// The type of the result decides whether arithmetic is exact, wraps or
/// rounds. A comparison looks at the types of its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bin {
    Eq,
    Ne,
    Lt,
    Ge,
    Le,
    Gt,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    /// The square root of the first operand, which is also the second.
    Sqrt,
    /// The first operand as a number of the result's type.
    To,
}

impl Bin {
    #[must_use]
    pub const fn compares(self) -> bool {
        matches!(
            self,
            Self::Eq | Self::Ne | Self::Lt | Self::Ge | Self::Le | Self::Gt
        )
    }
}

// The test verifier reads these signatures. A routine without one is only
// called by a target.
macro_rules! routines {
    ($($name:ident $(( $($arg:ident),* ) -> $result:ident)?),* $(,)?) => {
        /// A routine that every target provides. The x86-64 runtime in
        /// `targets/x86-64/runtime` says what each does, as does the one for
        /// arm64 in C.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Host { $($name),* }

        impl Host {
            /// Every routine, in order.
            pub const ALL: &[Self] = &[$(Self::$name),*];
        }

        #[cfg(test)]
        impl Host {
            pub(crate) fn signature(self) -> (&'static [Ty], Ty) {
                use crate::check::{BOOL, BYTES, LONGS, NATS, TEXT, TEXTS};
                use crate::verify::{ANY, INDEX, ITEM, LIST};
                match self {
                    $($(Self::$name => (&[$($arg),*], $result),)?)*
                    _ => unreachable!("only the back end calls {self:?}"),
                }
            }
        }
    };
}

routines! {
    EqualWords(ANY, ANY) -> BOOL,
    Alloc,
    Retain,
    Release,
    Recycle,
    ArgNat(INDEX, NAT) -> NAT,
    PrintWord(U64) -> U64,
    PrintInt(INT) -> U64,
    PrintFixed(F64, INDEX) -> U64,
    UnsignedDiv,
    RepeatWord(ITEM, INDEX) -> LIST,
    Checkpoint() -> U64,
    Restore(U64, ANY, ANY) -> U64,
    Flatten(ANY) -> LIST,
    WriteBytes(BYTES) -> U64,
    Array(INDEX, INDEX) -> LIST,
    Cons(ITEM, LIST) -> LIST,
    Concat(LIST, LIST) -> LIST,
    Suffix(LIST, INDEX) -> LIST,
    Swap(LIST, INDEX, INDEX, INDEX) -> LIST,
    Append(LIST, ITEM, INDEX) -> LIST,
    RoundWord(U64) -> F64,
    IntegerPart(F64, INT, BOOL) -> INT,
    Record(INDEX, INDEX) -> ANY,
    Keep(ANY, INDEX) -> U64,
    SetWord(LIST, INDEX, ITEM, INDEX) -> LIST,
    FromAscii(BYTES, TEXT) -> TEXT,
    NumberText(INT, BOOL) -> TEXT,
    FixedText(F64, INDEX) -> TEXT,
    SplitText(TEXT, TEXT) -> TEXTS,
    ReadLine(LONGS) -> TEXT,
    ReadAll(LONGS, INDEX) -> BYTES,
    HexText(BYTES) -> TEXT,
    RotateRight(U32, INDEX) -> U32,
    Sublist(LIST, INDEX, INDEX) -> LIST,
    Freeze,
    CompareF64,
    Floor(F64) -> F64,
    Sort(LIST, LONGS) -> LIST,
    Trim(LIST, INDEX, INDEX) -> LIST,
    Extend(LIST, LIST) -> LIST,
    EqualNumbers(ANY, ANY) -> BOOL,
    Cell(INDEX) -> ANY,
    Collects() -> U64,
    Mark() -> U64,
    Reclaim(U64, ITEM, ITEM, INDEX, INDEX) -> U64,
    ShareItems(ANY, INDEX) -> U64,
    ShareCopied(ANY, INDEX) -> U64,
    SortNumbers(LIST, NATS) -> LIST,
}
