//! One finished function. Every block takes parameters, and the entry
//! block's are the function's. Each instruction defines one value.
#![expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Indices are bounded by fits and type tags by LAST, including in const functions."
)]
use crate::check::{F64, LAST, Ty};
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
pub(crate) const fn narrow(index: usize) -> u32 {
    debug_assert!(index <= u32::MAX as usize);
    index as u32
}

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

impl Repr {
    pub(crate) const DOUBLE: Self = Self::of(F64);
    pub(crate) const NEVER: Self = Self(254);
    pub(crate) const PENDING: Self = Self(255);

    pub(crate) const fn of(ty: Ty) -> Self {
        debug_assert!(ty <= LAST);
        Self(ty as u8)
    }

    #[cfg(test)]
    pub(crate) fn ty(self) -> Ty {
        self.0.into()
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
            Self::Literal(..) | Self::Num(_) | Self::Argc | Self::Global(_) | Self::Second => {}
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Bin {
    // Comparisons have the x86 condition code used for the jump.
    Ult = 2,
    Uge = 3,
    Eq = 4,
    Ne = 5,
    Ule = 6,
    Ugt = 7,
    Lt = 12,
    Ge = 13,
    Le = 14,
    Gt = 15,
    Add,
    Sub,
    NatSub,
    Mul,
    Div,
    Rem,
    UDiv,
    URem,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    FAdd,
    FSub,
    FMul,
    FDiv,
    Sqrt,
    Float,
}

impl Bin {
    pub(crate) fn condition(self) -> Option<u8> {
        let code = self as u8;
        (code < 16).then_some(code)
    }

    pub(crate) const fn unsigned(self) -> Self {
        match self {
            Self::Div => Self::UDiv,
            Self::Rem => Self::URem,
            Self::Lt => Self::Ult,
            Self::Le => Self::Ule,
            Self::Gt => Self::Ugt,
            Self::Ge => Self::Uge,
            _ => self,
        }
    }

    pub(crate) const fn floating(self) -> bool {
        matches!(
            self,
            Self::FAdd | Self::FSub | Self::FMul | Self::FDiv | Self::Float | Self::Sqrt
        )
    }
}

// Keep the test verifier's signatures in the order of the table in host.s.
// Routines without a signature can only be called by the back end.
macro_rules! routines {
    ($($name:ident $(( $($arg:ident),* ) -> $result:ident)?),* $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum Host { $($name),* }
        #[cfg(test)]
        impl Host {
            pub(crate) fn signature(self) -> (&'static [Ty], Ty) {
                use crate::check::{BOOL, INT, TEXT, TEXTS, U32, WORDS};
                use crate::verify::{ANY, ITEM, LIST};
                match self {
                    $($(Self::$name => (&[$($arg),*], $result),)?)*
                    _ => unreachable!("only the back end calls {self:?}"),
                }
            }
        }
    };
}

routines! {
    ArgNat(INT, INT) -> INT,
    PrintNat(INT) -> INT,
    PrintInt(INT) -> INT,
    PrintText(WORDS, INT) -> INT,
    Copy(LIST) -> LIST,
    PrintFixed(F64, INT) -> INT,
    Divide,
    UDivide,
    RepeatWord(ITEM, INT) -> LIST,
    Checkpoint() -> INT,
    Restore(INT, ANY, ANY) -> INT,
    Flatten(ANY) -> LIST,
    WriteBytes(WORDS) -> INT,
    Array(INT, INT) -> LIST,
    Cons(ITEM, LIST) -> LIST,
    Concat(LIST, LIST) -> LIST,
    Slice(LIST) -> LIST,
    Swap(LIST, INT, INT) -> LIST,
    Append(LIST, ITEM) -> LIST,
    RoundWord(INT) -> F64,
    IntegerPart(F64, INT, BOOL) -> INT,
    RecordAlloc(INT, INT) -> ANY,
    Keep(ANY, INT) -> INT,
    SetWord(LIST, INT, ITEM) -> LIST,
    FromAscii(WORDS, TEXT) -> TEXT,
    NumberText(INT, BOOL) -> TEXT,
    SplitText(TEXT, TEXT) -> TEXTS,
    ReadLine(WORDS) -> TEXT,
    ReadAll(WORDS) -> WORDS,
    HexText(WORDS) -> TEXT,
    RotateRight(U32, INT) -> U32,
    Sublist(LIST, INT, INT) -> LIST,
    Freeze,
    CompareF64,
    Floor(F64) -> F64,
    Sort(LIST, WORDS) -> LIST,
    Trim(LIST, INT, INT) -> LIST,
    CopyState(ANY) -> ANY,
    KeepState(ANY, INT) -> INT,
    EqualWords(ANY, ANY) -> BOOL,
    Extend(LIST, LIST) -> LIST,
}
