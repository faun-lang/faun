// Lowering operations shared by the build script and the SSA checker.
use faun_syntax::ast::BinaryOp;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    BoolToNat,
}

// A pure, straight-line scalar expression in evaluation order.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Step {
    Param(u8),
    Binary(BinaryOp),
    Choose,
}
