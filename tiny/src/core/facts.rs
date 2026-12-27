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
    KeepIf,
    Fold,
    RunningFold,
    Add,
    Sub,
    Mul,
    ToNat,
    FromNat,
    Times,
    Range,
    Repeat,
    Get,
    First,
    Last,
    WithIndex,
    FlatMap,
    Sum,
    TryEach,
    Count,
    MapWithState,
    Any,
    All,
    Sqrt,
    Select,
    Min,
    Max,
    Wrap,
    OfNat,
    Round,
    Set,
    Append,
    Swap,
    TryMap,
    OkOr,
    FromUtf8,
    Fixed,
    Run,
    Print,
    Exit,
    Args,
    Write,
}

pub(crate) const MAX_STEPS: usize = 16;

// A pure, straight-line scalar expression in evaluation order.
#[derive(Clone, Copy, Debug)]
#[allow(
    dead_code,
    reason = "Generated recipes use only the operations in this library build"
)]
pub(crate) enum Step {
    Param(u8),
    Num(i64),
    Add,
    Subtract,
    NaturalSubtract,
    Multiply,
    Equal,
    Less,
    LessEqual,
    Choose,
    AsNat,
    AsBool,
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
            Self::Map | Self::RunningFold | Self::MapWithState => Some(Length::Input),
            Self::Map2 => Some(Length::Minimum),
            Self::KeepIf => Some(Length::AtMostInput),
            Self::FlatMap => Some(Length::SumOfLengths),
            _ => None,
        }
    }
}
