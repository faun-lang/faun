// Lowering operations shared by the build script and the SSA checker.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(
    dead_code,
    reason = "A changed library can omit any recognized operation"
)]
pub(crate) enum Op {
    Size,
    IsEmpty,
    Map,
    Map2,
    Sort,
    SortOn,
    KeepIf,
    KeepWhile,
    Keep,
    Drop,
    Slice,
    StepBy,
    Concat,
    Blocks,
    Zip,
    FoldRight,
    Fold,
    RunningFold,
    Add,
    Sub,
    Mul,
    ToNat,
    Times,
    Range,
    Repeat,
    Get,
    First,
    Last,
    WithIndex,
    FlatMap,
    Flatten,
    Sum,
    TryEach,
    Count,
    MapWithState,
    Any,
    All,
    Floor,
    Sqrt,
    Select,
    Min,
    Max,
    Zero,
    Not,
    OfU32,
    Wrap,
    RotateRight,
    LittleBytes,
    BigBytes,
    Hex,
    OfNat,
    Round,
    RoundWord,
    IntegerPart,
    FromInt,
    Abs,
    Update,
    Set,
    Replace,
    Each,
    Println,
    Append,
    Swap,
    TryMap,
    OkOr,
    FromUtf8,
    Fixed,
    Run,
    RunStdin,
    Print,
    PrintLines,
    Exit,
    Args,
    Write,
    ToUtf8,
    FromAscii,
    Split,
    MapLines,
    IsOk,
    OrElse,
    FindIndex,
    Contains,
}

// The list component of a traversal result. A filter may shorten a
// fused chain. Flattening has an input-sized temporary, then a new list.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Length {
    Input,
    Minimum,
    AtMostInput,
    SumOfLengths,
}

impl Op {
    pub(crate) const fn length(self) -> Option<Length> {
        match self {
            Self::Map | Self::Sort | Self::SortOn | Self::RunningFold | Self::MapWithState => {
                Some(Length::Input)
            }
            Self::Map2 => Some(Length::Minimum),
            Self::KeepIf | Self::KeepWhile => Some(Length::AtMostInput),
            Self::FlatMap => Some(Length::SumOfLengths),
            _ => None,
        }
    }
}

/// The hash of `owner.name` in the table of library definitions.
pub(crate) fn hash(owner: &str, name: &str) -> u32 {
    let key = owner.bytes().chain(*b".").chain(name.bytes());
    key.fold(0, |h: u32, byte| {
        (h.rotate_left(5) ^ u32::from(byte)).wrapping_mul(0x9e37_79b1)
    })
}
