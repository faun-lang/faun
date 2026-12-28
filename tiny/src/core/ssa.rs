//! One finished function. Every block takes parameters, and the entry
//! block's are the function's. Each instruction defines one value.
use crate::check::{F64, INT, LAST, NAT, Ty, U8, U16, U32, U64};
use std::ops::{Add, Range};

macro_rules! index {
    ($(#[$doc:meta] $name:ident)*) => {$(
        #[$doc]
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub(crate) struct $name(u32);

        impl $name {
            #[inline]
            pub(crate) const fn new(index: usize) -> Self {
                Self(narrow(index))
            }
            #[inline]
            pub(crate) fn index(self) -> usize {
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
    /// Marks an instruction without a result.
    pub(crate) const NONE: Self = Self(u32::MAX);
}

/// Parameters have consecutive numbers.
impl Add<usize> for Val {
    type Output = Self;
    #[inline]
    fn add(self, n: usize) -> Self {
        Self::new(self.index() + n)
    }
}

/// Whoever fills an array checks its final length once with `fits`.
#[inline]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "`fits` checks the range."
)]
pub(crate) const fn narrow(index: usize) -> u32 {
    debug_assert!(index <= u32::MAX as usize);
    index as u32
}

#[expect(
    clippy::as_conversions,
    reason = "`From` can't be called in a const fn."
)]
pub(crate) const fn fits(len: usize) {
    assert!(len <= u32::MAX as usize, "the program is too large");
}

#[inline]
pub(crate) fn wide(index: u32) -> usize {
    usize::try_from(index).unwrap()
}

/// A concrete checker type, or a marker for a forward or diverging call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Repr(u8);

impl Default for Repr {
    fn default() -> Self {
        Self::WORD
    }
}

impl Repr {
    pub(crate) const DOUBLE: Self = Self::of(F64);
    pub(crate) const NEVER: Self = Self(254);
    pub(crate) const PENDING: Self = Self(255);
    /// A wrapping machine word, including a length or an index that the
    /// compiler counts itself. A value of a narrower type is one too.
    pub(crate) const WORD: Self = Self::of(U64);

    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "`LAST` fits a byte."
    )]
    pub(crate) const fn of(ty: Ty) -> Self {
        debug_assert!(ty <= LAST);
        Self(ty as u8)
    }

    pub(crate) fn ty(self) -> Ty {
        self.0.into()
    }

    /// A number of any size.
    pub(crate) fn exact(self) -> bool {
        matches!(self.ty(), INT | NAT)
    }

    /// An integer that wraps at a fixed width.
    pub(crate) fn wraps(self) -> bool {
        matches!(self.ty(), U8 | U16 | U32 | U64)
    }
}

#[derive(Debug, Default, Clone)]
pub(crate) struct Ssa {
    pub(crate) repr: Vec<Repr>,
    pub(crate) blocks: Vec<Block>,
    pub(crate) code: Vec<(Val, Inst)>,
    pub(crate) operands: Vec<Val>,
    pub(crate) literals: Vec<i64>,
    /// Run once at startup and keep the result.
    pub(crate) constant: bool,
}

impl Ssa {
    pub(crate) fn arity(&self) -> usize {
        self.blocks[0].params.len()
    }

    #[inline]
    pub(crate) fn args(&self, args: Args) -> &[Val] {
        &self.operands[args.range()]
    }

    /// Whether a block does nothing but pass its parameters on.
    pub(crate) fn forwards(&self, block: &Block) -> bool {
        let (true, End::Jump(_, args) | End::Return(args)) = (block.code.is_empty(), block.end)
        else {
            return false;
        };
        args.len() == block.params.len()
            && block.params().zip(self.args(args)).all(|(p, &v)| p == v)
    }
}

#[derive(Debug, Clone)]
pub(crate) struct Block {
    pub(crate) params: Range<u32>,
    pub(crate) code: Range<u32>,
    pub(crate) end: End,
}

impl Block {
    pub(crate) fn range(&self) -> Range<usize> {
        wide(self.code.start)..wide(self.code.end)
    }
    pub(crate) fn params(&self) -> impl DoubleEndedIterator<Item = Val> + use<> {
        self.params.clone().map(Val)
    }
}

/// A run of the function's operands.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Args {
    start: u32,
    len: u32,
}

impl Args {
    pub(crate) const fn new(range: Range<usize>) -> Self {
        Self {
            start: narrow(range.start),
            len: narrow(range.end - range.start),
        }
    }
    pub(crate) fn len(self) -> usize {
        wide(self.len)
    }
    #[inline]
    pub(crate) fn range(self) -> Range<usize> {
        let start = wide(self.start);
        start..start + wide(self.len)
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum End {
    Return(Args),
    Branch(Val, BlockId, BlockId),
    Jump(BlockId, Args),
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum Inst {
    Alloc(Args, u8),
    Field(Val, u32),
    Retain(Val),
    Release(Val),
    Recycle(Val),
    Literal(u32, u32),
    Length(Val),
    Read(Val, Val),
    Store(Val, Val, Val),
    Num(i64),
    /// The digits of a numeral of at least 2^61, in base 2^64 in `literals`.
    Numeral(u32, u32),
    Argc,
    Global(u16),
    Binary(Bin, Val, Val),
    Call(FunId, Args),
    Host(Host, Args),
    /// Second result of the preceding call.
    Second,
}
const _: () = assert!(size_of::<Inst>() == 16 && size_of::<Block>() == 32);

impl Inst {
    #[inline]
    pub(crate) fn inputs(self, operands: &[Val], mut mark: impl FnMut(Val)) {
        match self {
            Self::Store(a, b, c) => [a, b, c].into_iter().for_each(mark),
            Self::Read(a, b) | Self::Binary(_, a, b) => {
                mark(a);
                mark(b);
            }
            Self::Call(_, args) | Self::Host(_, args) | Self::Alloc(args, _) => {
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
            | Self::Second => {}
        }
    }
}

/// The type of the result decides whether arithmetic is exact, wraps or
/// rounds. A comparison looks at the types of its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bin {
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
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Bin {
    pub(crate) const fn compares(self) -> bool {
        matches!(
            self,
            Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge
        )
    }
}

/// Routines in host.s, in the order of its table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Host {
    ArgNat,
    PrintWord,
    PrintInt,
    PrintText,
    Copy,
    PrintFixed,
    UDivide,
    RepeatWord,
    Checkpoint,
    Restore,
    Flatten,
    WriteBytes,
    Array,
    Cons,
    Concat,
    Slice,
    Swap,
    Append,
    RoundWord,
    IntegerPart,
    RecordAlloc,
    Keep,
    SetWord,
    FromAscii,
    NumberText,
    SplitText,
    ReadLine,
    ReadAll,
    HexText,
    RotateRight,
    Sublist,
    Freeze,
    CompareF64,
    Floor,
    Sort,
    Trim,
    CopyState,
    KeepState,
    SortNumbers,
}

/// Operations on numbers of any size, in the order of the table in big.s.
/// That follows the one in host.s. They change only rax and r14.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Exact {
    Add,
    Sub,
    NatSub,
    Mul,
    /// The quotient, and the remainder in r14.
    Div,
    NatDiv,
    Rem,
    NatRem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Compare,
    /// The low 64 bits.
    Word,
    /// A machine word as a natural.
    Nat,
    Double,
}
